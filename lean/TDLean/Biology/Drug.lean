/-
  TDLean.Biology.Drug -- decision tables of `biology/DrugDiscovery.v` (a drug-discovery
  pipeline over 3-literal clauses) and `biology/dsm5.v` (a DSM-5 severity guard).

  ORACLE: biology/DrugDiscovery.v, biology/dsm5.v

  WHAT THE ROCQ FILES PROVE.
  * `DrugDiscovery.v`: binding-site residues become 3-literal clauses over molecular
    properties; three `Parameter`s (`SMILES`, `molecule_to_smiles`, `smiles_to_molecule`),
    two more (`derive_molecule`, `derive_optimization`), three `Axiom`s and one `Admitted`.
    - `store_binding_site_sound` (Admitted: a nonempty site gives a nonempty clause set) is
      **false**: a residue with no properties gives no clause.
    - `Axiom locate_pharmacophore` is a **theorem** (take the satisfying assignment itself).
    - `Axiom derive_molecule_correct` is **inconsistent**: it asks that the property set of
      the derived molecule, which can only switch on hydrophobic / H-bond / aromatic
      properties, satisfy every satisfiable clause set, including the charge clause
      `Charged_neg 0 ∨ Charged_neg 1 ∨ Charged_neg 2` produced by any positively charged
      residue. No `derive_molecule` whatsoever satisfies it.
    - `Axiom optimization_minimal` concludes `n ≤ n` (its own comment: "tautology").
    - ADMET and hit discovery evaluate every clause under the constant-`true` assignment
      ("placeholder: kernel computes this"), so the BBB, CYP and toxicity clauses can never
      fail: ADMET passes iff Lipinski's donor/acceptor counts pass (`checkAdmet_passes_iff`),
      and a hit is reported iff the clause set is nonempty (`hitDiscovery_isSome_iff`).
    - `pipeline_no_hallucination` (a reported candidate passed ADMET) and
      `pipeline_honest_routing` (confidence `< ½` routes to a human) are true.
  * `dsm5.v` (0 admits): an LPFS severity table, a contraindication table and a turn
    validator. It proves monotonicity of severity only for two domains ("the four-domain
    case … requires 5^5 case splits"). The trait-to-"world state" map and the LPFS-to-"zone"
    map are literal tables; the file itself notes (GAP 1–3) that their clinical validity
    is empirical. Nothing here supports a clinical claim.

  HERE. Every Axiom is proved or refuted; the Parameters are fields of a structure `Chem`;
  severity is monotone in all four domains (`severity_monotone`); `validate_turn` returns
  no violation exactly under three stated conditions (`validateTurn_eq_none_iff`).
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Basic
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Biology.Drug

/-! ## `DrugDiscovery.v` -/

/-- ORACLE: biology/DrugDiscovery.v : MolProperty -/
inductive MolProperty
  | hydrophobic (n : Nat) | hbondDonor (n : Nat) | hbondAcceptor (n : Nat) | aromatic (n : Nat)
  | chargedPos (n : Nat) | chargedNeg (n : Nat) | bulky (n : Nat) | flexible (n : Nat)
  | chiralCenter (n : Nat)
  deriving DecidableEq, Repr

open MolProperty

/-- ORACLE: biology/DrugDiscovery.v : Molecule -/
abbrev Molecule := List MolProperty

/-- ORACLE: biology/DrugDiscovery.v : Residue -/
inductive Residue
  | ALA | ARG | ASN | ASP | CYS | GLN | GLU | GLY | HIS | ILE
  | LEU | LYS | MET | PHE | PRO | SER | THR | TRP | TYR | VAL
  deriving DecidableEq, Repr

/-- ORACLE: biology/DrugDiscovery.v : ResidueProperty -/
inductive ResidueProperty
  | hydrophobic | hbondDonor | hbondAcceptor | aromatic | chargedPos | chargedNeg | gatekeeper
  deriving DecidableEq, Repr

/-- ORACLE: biology/DrugDiscovery.v : BindingSiteResidue -/
structure BindingSiteResidue where
  residue : Residue
  position : Nat
  props : List ResidueProperty
  critical : Bool

/-- ORACLE: biology/DrugDiscovery.v : ProteinStructure -/
structure ProteinStructure where
  name : String
  pdbId : String
  site : List BindingSiteResidue
  sequence : List Residue

/-- ORACLE: biology/DrugDiscovery.v : Literal -/
inductive Literal
  | pos (p : MolProperty) | neg (p : MolProperty)

/-- ORACLE: biology/DrugDiscovery.v : Clause -/
structure Clause where
  l1 : Literal
  l2 : Literal
  l3 : Literal
  source : String

/-- ORACLE: biology/DrugDiscovery.v : Assignment -/
abbrev Assignment := MolProperty → Bool

/-- ORACLE: biology/DrugDiscovery.v : eval_lit -/
def evalLit (a : Assignment) : Literal → Bool
  | .pos p => a p
  | .neg p => !(a p)

/-- ORACLE: biology/DrugDiscovery.v : eval_clause -/
def evalClause (a : Assignment) (c : Clause) : Bool :=
  evalLit a c.l1 || evalLit a c.l2 || evalLit a c.l3

/-- ORACLE: biology/DrugDiscovery.v : satisfies -/
def Satisfies (a : Assignment) (ns : List Clause) : Prop := ∀ c ∈ ns, evalClause a c = true

/-- ORACLE: biology/DrugDiscovery.v : Satisfiable -/
def Satisfiable (ns : List Clause) : Prop := ∃ a, Satisfies a ns

/-- The clause generated by one residue property at a position.
  ORACLE: biology/DrugDiscovery.v : residue_to_clauses -/
def propClause (pos : Nat) : ResidueProperty → Clause
  | .hydrophobic => ⟨.pos (hydrophobic pos), .pos (hydrophobic (pos + 1)),
      .pos (hydrophobic (pos + 2)), "hydrophobic_" ++ toString pos⟩
  | .hbondDonor => ⟨.pos (hbondAcceptor pos), .pos (hbondAcceptor (pos + 1)),
      .pos (hbondAcceptor (pos + 2)), "hbond_accept_" ++ toString pos⟩
  | .hbondAcceptor => ⟨.pos (hbondDonor pos), .pos (hbondDonor (pos + 1)),
      .pos (hbondDonor (pos + 2)), "hbond_donate_" ++ toString pos⟩
  | .aromatic => ⟨.pos (aromatic pos), .pos (aromatic (pos + 1)),
      .pos (hydrophobic (pos + 2)), "aromatic_" ++ toString pos⟩
  | .chargedPos => ⟨.pos (chargedNeg pos), .pos (chargedNeg (pos + 1)),
      .pos (chargedNeg (pos + 2)), "charge_neg_" ++ toString pos⟩
  | .chargedNeg => ⟨.pos (chargedPos pos), .pos (chargedPos (pos + 1)),
      .pos (chargedPos (pos + 2)), "charge_pos_" ++ toString pos⟩
  | .gatekeeper => ⟨.neg (bulky pos), .neg (bulky (pos + 1)),
      .pos (flexible pos), "gatekeeper_" ++ toString pos⟩

/-- `flat_map` of singletons, written as a `map`.
  ORACLE: biology/DrugDiscovery.v : residue_to_clauses -/
def residueToClauses (r : BindingSiteResidue) : List Clause := r.props.map (propClause r.position)

/-- ORACLE: biology/DrugDiscovery.v : store_binding_site -/
def storeBindingSite (site : List BindingSiteResidue) : List Clause :=
  site.flatMap residueToClauses

/-- One clause per residue property.
  ORACLE: biology/DrugDiscovery.v:200 store_binding_site_sound -/
theorem storeBindingSite_length (site : List BindingSiteResidue) :
    (storeBindingSite site).length = (site.map fun r => r.props.length).sum := by
  induction site with
  | nil => rfl
  | cons r rs ih =>
      simp only [storeBindingSite, List.flatMap_cons, List.length_append] at ih ⊢
      simp [residueToClauses, ih]

/-- **False**: a residue with no listed property contributes no clause.
  ORACLE: biology/DrugDiscovery.v:200 store_binding_site_sound -/
theorem store_binding_site_sound_false :
    ¬ ∀ site : List BindingSiteResidue, site ≠ [] → storeBindingSite site ≠ [] := by
  intro h
  exact h [⟨.ALA, 0, [], false⟩] (by simp) rfl

/-- Every clause generated from a binding site has a positive literal, so the constant-`true`
  assignment satisfies it.
  ORACLE: biology/DrugDiscovery.v -- auxiliary to this port -/
theorem propClause_true (pos : Nat) (p : ResidueProperty) :
    evalClause (fun _ => true) (propClause pos p) = true := by
  cases p <;> rfl

/-- ORACLE: biology/DrugDiscovery.v : Pharmacophore -/
structure Pharmacophore where
  assignment : Assignment
  coordinate : ℚ
  properties : List MolProperty
  readings : Nat

/-- The Rocq `Axiom` is provable: take the satisfying assignment.
  ORACLE: biology/DrugDiscovery.v:220 locate_pharmacophore -/
theorem locate_pharmacophore (ns : List Clause) (h : Satisfiable ns) :
    ∃ ph : Pharmacophore, Satisfies ph.assignment ns ∧ ph.readings = 1 := by
  obtain ⟨a, ha⟩ := h
  exact ⟨⟨a, 0, [], 1⟩, ha, rfl⟩

/-- The property assignment read off a molecule in `derive_molecule_correct` (only four
  property kinds are ever switched on).
  ORACLE: biology/DrugDiscovery.v : derive_molecule_correct -/
def molAssignment (mol : Molecule) : Assignment := fun p =>
  mol.any fun mp =>
    match mp, p with
    | hydrophobic n, hydrophobic m => n == m
    | hbondDonor n, hbondDonor m => n == m
    | hbondAcceptor n, hbondAcceptor m => n == m
    | aromatic n, aromatic m => n == m
    | _, _ => false

/-- The Rocq `Axiom derive_molecule_correct`, for a given `derive_molecule`, as an unasserted
  hypothesis.
  ORACLE: biology/DrugDiscovery.v:231 derive_molecule_correct -/
def DeriveMoleculeCorrectHyp (derive : Pharmacophore → Molecule) : Prop :=
  ∀ (ns : List Clause) (ph : Pharmacophore),
    Satisfies ph.assignment ns → Satisfies (molAssignment (derive ph)) ns

/-- **Inconsistent**: no `derive_molecule` satisfies the axiom. The charge clause of a
  positively charged residue is satisfiable, but `molAssignment` never switches on a charge.
  ORACLE: biology/DrugDiscovery.v:228 derive_molecule, :231 derive_molecule_correct -/
theorem derive_molecule_correct_inconsistent (derive : Pharmacophore → Molecule) :
    ¬ DeriveMoleculeCorrectHyp derive := by
  intro h
  let c := propClause 0 .chargedPos
  have hsat : Satisfies (fun _ => true) [c] := by
    intro c' hc'; simp at hc'; subst hc'; rfl
  have := h [c] ⟨fun _ => true, 0, [], 1⟩ hsat c (by simp)
  revert this
  generalize derive ⟨fun _ => true, 0, [], 1⟩ = mol
  have key : ∀ (m : Molecule) (k : Nat), molAssignment m (chargedNeg k) = false := by
    intro m k
    simp only [molAssignment, List.any_eq_false]
    intro mp _
    cases mp <;> simp
  simp [c, propClause, evalClause, evalLit, key]

/-- The chemistry interface: the five Rocq `Parameter`s as fields.
  ORACLE: biology/DrugDiscovery.v:55 SMILES, :56 molecule_to_smiles, :57 smiles_to_molecule,
  :228 derive_molecule, :310 derive_optimization -/
structure Chem where
  SMILES : Type
  toSmiles : Molecule → SMILES
  fromSmiles : SMILES → Molecule
  deriveMolecule : Pharmacophore → Molecule
  deriveOptimization : List Literal → SMILES → SMILES

/-- ORACLE: biology/DrugDiscovery.v : hit_discovery -/
def hitDiscovery (C : Chem) (p : ProteinStructure) : Option C.SMILES :=
  if (storeBindingSite p.site).any (evalClause (fun _ => true)) then
    some (C.toSmiles (C.deriveMolecule ⟨fun _ => true, 1, [], 1⟩))
  else none

/-- Hit discovery evaluates under the constant-`true` placeholder, so it reports a hit
  exactly when the clause set is nonempty.
  ORACLE: biology/DrugDiscovery.v : hit_discovery -/
theorem hitDiscovery_isSome_iff (C : Chem) (p : ProteinStructure) :
    (hitDiscovery C p).isSome ↔ storeBindingSite p.site ≠ [] := by
  unfold hitDiscovery
  have hall : ∀ c ∈ storeBindingSite p.site, evalClause (fun _ => true) c = true := by
    intro c hc
    simp only [storeBindingSite, List.mem_flatMap, residueToClauses, List.mem_map] at hc
    obtain ⟨r, _, q, _, rfl⟩ := hc
    exact propClause_true _ _
  cases h : storeBindingSite p.site with
  | nil => simp
  | cons c cs =>
      have := hall c (by simp [h])
      simp [this]

/-- ORACLE: biology/DrugDiscovery.v : lipinski_clauses -/
def lipinskiOk (mol : Molecule) : Bool :=
  decide ((mol.filter fun p => match p with | hbondDonor _ => true | _ => false).length ≤ 5) &&
    decide ((mol.filter fun p => match p with | hbondAcceptor _ => true | _ => false).length ≤ 10)

/-- ORACLE: biology/DrugDiscovery.v : lipinski_clauses -/
def lipinskiClauses (mol : Molecule) : List Clause :=
  if lipinskiOk mol then []
  else [⟨.neg (hbondDonor 0), .neg (hbondDonor 0), .neg (hbondDonor 0), "lipinski_violation"⟩]

/-- ORACLE: biology/DrugDiscovery.v : bbb_clauses -/
def bbbClauses (cns : Bool) : List Clause :=
  if cns then [⟨.pos (hydrophobic 0), .neg (chargedPos 0), .neg (chargedNeg 0), "bbb_penetration"⟩]
  else []

/-- ORACLE: biology/DrugDiscovery.v : cyp_clauses -/
def cypClauses (mol : Molecule) : List Clause :=
  if 3 ≤ (mol.filter fun p => match p with | aromatic _ => true | _ => false).length then
    [⟨.neg (aromatic 0), .neg (aromatic 1), .pos (flexible 0), "cyp_liability"⟩]
  else []

/-- ORACLE: biology/DrugDiscovery.v : tox_clauses -/
def toxClauses : List Clause :=
  [⟨.neg (chargedPos 0), .pos (hydrophobic 0), .pos (aromatic 0), "toxicity_check"⟩]

/-- ORACLE: biology/DrugDiscovery.v : admet_node_set -/
def admetNodeSet (mol : Molecule) (cns : Bool) : List Clause :=
  lipinskiClauses mol ++ bbbClauses cns ++ cypClauses mol ++ toxClauses

/-- ORACLE: biology/DrugDiscovery.v : ADMETResult -/
structure ADMETResult where
  passes : Bool
  failures : List String
  route : Option String

/-- ORACLE: biology/DrugDiscovery.v : check_admet -/
def checkAdmet (C : Chem) (cand : C.SMILES) (cns : Bool) : ADMETResult :=
  let ns := admetNodeSet (C.fromSmiles cand) cns
  if ns.all (evalClause fun _ => true) then ⟨true, [], none⟩
  else ⟨false, (ns.filter fun c => !(evalClause (fun _ => true) c)).map Clause.source,
    some "route_to_stage_3"⟩

/-- Under the constant-`true` placeholder the BBB, CYP and toxicity clauses always hold:
  ADMET passes iff Lipinski's counts pass.
  ORACLE: biology/DrugDiscovery.v : check_admet, admet_node_set -/
theorem checkAdmet_passes_iff (C : Chem) (cand : C.SMILES) (cns : Bool) :
    (checkAdmet C cand cns).passes = lipinskiOk (C.fromSmiles cand) := by
  unfold checkAdmet admetNodeSet lipinskiClauses bbbClauses cypClauses toxClauses
  generalize lipinskiOk (C.fromSmiles cand) = L
  cases L <;> cases cns <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;>
    first | rfl | simp_all [evalClause, evalLit]

/-- ORACLE: biology/DrugDiscovery.v : DiseasePhenotype -/
structure DiseasePhenotype where
  name : String
  pathway : String
  knownGene : Option String
  confidence : ℚ

/-- ORACLE: biology/DrugDiscovery.v : TargetIDResult -/
inductive TargetIDResult
  | found (p : ProteinStructure) | humanRequired (msg : String)

/-- ORACLE: biology/DrugDiscovery.v : identify_target -/
def identifyTarget (ph : DiseasePhenotype) : TargetIDResult :=
  if (1 / 2 : ℚ) ≤ ph.confidence then .found ⟨ph.name, "unknown_pdb", [], []⟩
  else .humanRequired ("Target for " ++ ph.name ++ " is in the Cause zone. " ++
    "A disease biologist is required. " ++ "The pathway is: " ++ ph.pathway)

/-- ORACLE: biology/DrugDiscovery.v : PipelineResult -/
inductive PipelineResult (C : Chem)
  | candidate (mol : C.SMILES) (admet : ADMETResult)
  | needHuman (msg : String)
  | noCandidate (msg : String)

/-- ORACLE: biology/DrugDiscovery.v : locate_optimization_gap (the unsatisfied literals) -/
def optimizationGap (C : Chem) (binder : C.SMILES) (ns : List Clause) : List Literal :=
  let mol := C.fromSmiles binder
  ((ns.filter fun c => !(evalClause (molAssignment mol) c)).flatMap fun c => [c.l1, c.l2, c.l3])

/-- ORACLE: biology/DrugDiscovery.v : run_pipeline -/
def runPipeline (C : Chem) (ph : DiseasePhenotype) (cns : Bool) : PipelineResult C :=
  match identifyTarget ph with
  | .humanRequired msg => .needHuman msg
  | .found protein =>
      match hitDiscovery C protein with
      | none => .needHuman ("Binding site for " ++ protein.name ++ " is disordered.")
      | some cand =>
          let ns := storeBindingSite protein.site
          let opt := C.deriveOptimization (optimizationGap C cand ns) cand
          let admet := checkAdmet C opt cns
          if admet.passes then .candidate opt admet
          else
            let opt2 := C.deriveOptimization (optimizationGap C opt ns) opt
            let admet2 := checkAdmet C opt2 cns
            if admet2.passes then .candidate opt2 admet2
            else .noCandidate ("Candidate for " ++ protein.name ++ " failed ADMET")

/-- A reported candidate passed ADMET (which, by `checkAdmet_passes_iff`, means Lipinski only).
  ORACLE: biology/DrugDiscovery.v : pipeline_no_hallucination -/
theorem pipeline_no_hallucination (C : Chem) (ph : DiseasePhenotype) (cns : Bool)
    (mol : C.SMILES) (admet : ADMETResult) (h : runPipeline C ph cns = .candidate mol admet) :
    admet.passes = true := by
  unfold runPipeline at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h; assumption
      · split at h
        · cases h; assumption
        · cases h

/-- ORACLE: biology/DrugDiscovery.v : pipeline_honest_routing -/
theorem pipeline_honest_routing (C : Chem) (ph : DiseasePhenotype) (cns : Bool)
    (h : ph.confidence < 1 / 2) : ∃ msg, runPipeline C ph cns = .needHuman msg := by
  unfold runPipeline identifyTarget
  rw [if_neg (not_le.2 h)]
  exact ⟨_, rfl⟩

/-! ## `dsm5.v` -/

/-- ORACLE: biology/dsm5.v : FunctioningLevel -/
inductive Level | L0 | L1 | L2 | L3 | L4
  deriving DecidableEq, Repr, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Level :=
  ⟨Level.enumList, fun x => List.mem_of_getElem? (Level.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: biology/dsm5.v : TraitIntensity -/
inductive TraitIntensity | absent | mild | moderate | severe
  deriving DecidableEq, Repr, Fintype

/-- ORACLE: biology/dsm5.v : Severity -/
inductive Severity | none | mild | moderate | severe
  deriving DecidableEq, Repr, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Severity :=
  ⟨Severity.enumList, fun x => List.mem_of_getElem? (Severity.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: biology/dsm5.v : DsmProfile -/
structure DsmProfile where
  negAffect : TraitIntensity
  detachment : TraitIntensity
  antagonism : TraitIntensity
  disinhibition : TraitIntensity
  psychoticism : TraitIntensity
  identity : Level
  selfDirection : Level
  empathy : Level
  intimacy : Level

/-- ORACLE: biology/dsm5.v : level_to_nat -/
def Level.toNat : Level → Nat
  | .L0 => 0 | .L1 => 1 | .L2 => 2 | .L3 => 3 | .L4 => 4

/-- ORACLE: biology/dsm5.v : max_level -/
def maxLevel (a b : Level) : Level := if a.toNat < b.toNat then b else a

/-- ORACLE: biology/dsm5.v : max_functioning -/
def maxFunctioning (p : DsmProfile) : Level :=
  maxLevel (maxLevel p.identity p.selfDirection) (maxLevel p.empathy p.intimacy)

/-- ORACLE: biology/dsm5.v : severity -/
def severity (p : DsmProfile) : Severity :=
  match maxFunctioning p with
  | .L0 => .none | .L1 => .mild | .L2 => .moderate | .L3 => .severe | .L4 => .severe

/-- ORACLE: biology/dsm5.v : severity_to_nat -/
def Severity.toNat : Severity → Nat
  | .none => 0 | .mild => 1 | .moderate => 2 | .severe => 3

/-- ORACLE: biology/dsm5.v -- auxiliary to this port -/
theorem maxLevel_toNat (a b : Level) : (maxLevel a b).toNat = max a.toNat b.toNat := by
  cases a <;> cases b <;> rfl

/-- ORACLE: biology/dsm5.v -- auxiliary to this port -/
theorem severity_toNat (p : DsmProfile) :
    (severity p).toNat = min 3 (max (max p.identity.toNat p.selfDirection.toNat)
      (max p.empathy.toNat p.intimacy.toNat)) := by
  have h : ∀ l : Level, (match l with
      | .L0 => Severity.none | .L1 => .mild | .L2 => .moderate | .L3 => .severe
      | .L4 => .severe).toNat = min 3 l.toNat := by decide
  rw [severity, h, maxFunctioning, maxLevel_toNat, maxLevel_toNat, maxLevel_toNat]

/-- Severity is monotone in all four LPFS domains at once. Rocq proves the two-domain case
  only, citing "5^5 case splits" for four.
  ORACLE: biology/dsm5.v : severity_monotone_2, severity_le, level_le -/
theorem severity_monotone (p q : DsmProfile) (h1 : p.identity.toNat ≤ q.identity.toNat)
    (h2 : p.selfDirection.toNat ≤ q.selfDirection.toNat) (h3 : p.empathy.toNat ≤ q.empathy.toNat)
    (h4 : p.intimacy.toNat ≤ q.intimacy.toNat) : (severity p).toNat ≤ (severity q).toNat := by
  rw [severity_toNat, severity_toNat]; omega

/-- ORACLE: biology/dsm5.v : Perturbation -/
inductive Perturbation | pNone | extend | challenge | ret | crystallize
  deriving DecidableEq, Repr, Fintype

/-- ORACLE: biology/dsm5.v : contraindicated -/
def contraindicated (p : Perturbation) (s : Severity) : Bool :=
  match s, p with
  | .severe, .challenge => true
  | .severe, .extend => true
  | .severe, .crystallize => true
  | .moderate, .challenge => true
  | _, _ => false

/-- ORACLE: biology/dsm5.v : threshold_required -/
def thresholdRequired (s : Severity) : Bool := s == .severe

/-- ORACLE: biology/dsm5.v : InvitationType -/
inductive Invitation | aperture | edgeFinder | specificInstance | returnInvite | silence
  deriving DecidableEq, Repr, Fintype

/-- ORACLE: biology/dsm5.v : ThresholdTrigger -/
inductive Trigger | entityLow | consistencyBroken | ambiguityHeld | aloneNamed | crisisContent
  deriving DecidableEq, Repr, Fintype

/-- ORACLE: biology/dsm5.v : BoundaryViolation -/
inductive Violation
  | contraindicated (p : Perturbation) (s : Severity)
  | missingThreshold (s : Severity)
  | silenceAtSevere
  deriving DecidableEq, Repr

/-- ORACLE: biology/dsm5.v : TurnToValidate -/
structure Turn where
  perturbation : Perturbation
  invitation : Invitation
  threshold : Option Trigger
  severity : Severity

/-- ORACLE: biology/dsm5.v : validate_turn -/
def validateTurn (t : Turn) : Option Violation :=
  if contraindicated t.perturbation t.severity then
    some (.contraindicated t.perturbation t.severity)
  else match t.invitation, t.severity with
    | .silence, .severe => some .silenceAtSevere
    | _, _ =>
        if thresholdRequired t.severity then
          match t.threshold with
          | none => some (.missingThreshold t.severity)
          | some _ => none
        else none

/-- A turn passes exactly when its perturbation is not contraindicated, it is not silence at
  severe, and a severe turn carries a threshold. Absent in Rocq (which checks instances).
  ORACLE: biology/dsm5.v : validate_turn, severe_needs_threshold_and_safe_pert,
  l5_dominance_preserved, guard_completeness -/
theorem validateTurn_eq_none_iff (t : Turn) :
    validateTurn t = none ↔
      contraindicated t.perturbation t.severity = false ∧
        ¬ (t.invitation = .silence ∧ t.severity = .severe) ∧
        (t.severity = .severe → t.threshold.isSome) := by
  obtain ⟨p, i, th, s⟩ := t
  cases p <;> cases i <;> cases s <;> cases th <;> simp [validateTurn, contraindicated,
    thresholdRequired]

/-- ORACLE: biology/dsm5.v : safe_perturbation_exists, return_always_safe, pnone_always_safe,
  threshold_soundness, threshold_not_required_mild, threshold_not_required_moderate,
  threshold_not_required_none -/
theorem contraindication_facts :
    (∀ s, contraindicated .ret s = false) ∧ (∀ s, contraindicated .pNone s = false) ∧
      (∀ s, thresholdRequired s = true ↔ s = .severe) := by
  refine ⟨by decide, by decide, by decide⟩

/-- ORACLE: biology/dsm5.v : l5_dominance_preserved -/
theorem l5_dominance_preserved (s : Severity) :
    validateTurn ⟨.ret, .specificInstance, some .crisisContent, s⟩ = none := by
  cases s <;> rfl

end TDLean.Biology.Drug
