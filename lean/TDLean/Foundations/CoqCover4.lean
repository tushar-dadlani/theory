/-
  TDLean.Foundations.CoqCover4 -- the unnamed results of `00-foundations/{AxiomToProof,
  SpaceFromLight, set_witnessing, SyntaxEmergence, twodiagonalwitnesses, SelfCollapse}.v`
  (Phase 2: every Coq result accounted for). Dispositions:
  `docs/migration/dispositions/00-foundations.tsv`. Tier L1 or below.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TDLean.Symbols.Primes
import TDLean.Symbols.Triangle
import TDLean.Synthesis.Cores

set_option linter.style.longLine false

namespace TDLean.Foundations.CoqCover4


/-! ### `00-foundations/AxiomToProof.v` -/
namespace AxiomToProof

inductive Sym3 | I_s | N_s | F_s
  deriving DecidableEq, Repr

open Sym3

def triadicOp : Sym3 → Sym3 → Sym3
  | I_s, x => x
  | x, I_s => x
  | N_s, N_s => I_s
  | F_s, _ => F_s
  | _, F_s => F_s

def fieldFull (n : ℕ) : Sym3 :=
  if n % 3 = 0 then F_s else if n % 2 = 0 then I_s else N_s

inductive Tactic
  | intro | exact | assumption | applyNot | nnpp | exfalso | discriminate | reflexivity | lia
  | destruct | auto
  deriving DecidableEq, Repr

def stepTactic : Sym3 → Sym3 → Sym3 → Tactic
  | I_s, I_s, I_s => .intro
  | I_s, N_s, N_s => .applyNot
  | I_s, F_s, F_s => .destruct
  | N_s, I_s, N_s => .intro
  | N_s, N_s, I_s => .nnpp
  | N_s, F_s, F_s => .exfalso
  | F_s, I_s, F_s => .auto
  | F_s, N_s, F_s => .auto
  | F_s, F_s, F_s => .reflexivity
  | _, _, _ => .auto

structure FoldStep where
  acc : Sym3
  token : Sym3
  result : Sym3

def buildTrace : Sym3 → List Sym3 → List FoldStep
  | _, [] => []
  | acc, t :: rest => ⟨acc, t, triadicOp acc t⟩ :: buildTrace (triadicOp acc t) rest

def traceToTactics (tr : List FoldStep) : List Tactic :=
  tr.map fun s => stepTactic s.acc s.token s.result

/-- ORACLE: 00-foundations/AxiomToProof.v : trace_length -/
theorem trace_length (acc : Sym3) (ts : List Sym3) : (buildTrace acc ts).length = ts.length := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t rest ih => simp [buildTrace, ih]

/-- ORACLE: 00-foundations/AxiomToProof.v : tactics_length -/
theorem tactics_length (acc : Sym3) (ts : List Sym3) :
    (traceToTactics (buildTrace acc ts)).length = ts.length := by
  simp [traceToTactics, trace_length]

inductive Shape | eq | impl | iff | neq | neg | absurd | forallEq | exists_ | forallFn
  deriving DecidableEq, Repr

def shapeFromDiagonal : Sym3 → ℕ → Shape
  | I_s, k => if k ≤ 1 then .eq else if k % 2 = 0 then .iff else .impl
  | N_s, k => if k ≤ 2 then .neg else if k % 2 = 0 then .neq else .absurd
  | F_s, k => if k ≤ 3 then .exists_ else if k % 2 = 0 then .forallEq else .forallFn

def deriveProof (cc : List ℕ) : Shape × List Tactic :=
  let syms := cc.map fieldFull
  (shapeFromDiagonal (syms.foldl triadicOp I_s) cc.length, traceToTactics (buildTrace I_s syms))

/-- ORACLE: 00-foundations/AxiomToProof.v : derive_length -/
theorem derive_length (cc : List ℕ) : (deriveProof cc).2.length = cc.length := by
  simp [deriveProof, tactics_length]

/-- ORACLE: 00-foundations/AxiomToProof.v : derive_nonempty -/
theorem derive_nonempty (cc : List ℕ) (h : cc ≠ []) : (deriveProof cc).2 ≠ [] := by
  intro h'
  have := derive_length cc
  rw [h', List.length_nil] at this
  exact h (List.length_eq_zero_iff.mp this.symm)

def closingTactic : Sym3 → Tactic
  | I_s => .reflexivity
  | N_s => .discriminate
  | F_s => .lia

def fullProof (cc : List ℕ) : List Tactic :=
  let syms := cc.map fieldFull
  traceToTactics (buildTrace I_s syms) ++ [closingTactic (syms.foldl triadicOp I_s)]

/-- ORACLE: 00-foundations/AxiomToProof.v : full_proof_nonempty -/
theorem full_proof_nonempty (cc : List ℕ) : fullProof cc ≠ [] := by
  simp [fullProof]

def tacticCode : Tactic → ℕ
  | .intro => 0 | .exact => 2 | .assumption => 4 | .reflexivity => 6 | .lia => 8
  | .destruct => 10 | .auto => 12 | .applyNot => 1 | .nnpp => 3 | .exfalso => 5
  | .discriminate => 7

/-- The finite tables and concrete folds of the file. Note that `shape_valid` and
`closing_determined` only say a value of a 9- (resp. 3-) constructor type is one of its
constructors, made concrete here as exhaustive case checks.
ORACLE: 00-foundations/AxiomToProof.v : constructive_is_even destructive_is_odd example_diag_is_F example_shape example_tactic_count example2_diag example3_diag example4_diag closing_determined -/
theorem tables :
    (tacticCode .intro % 2 = 0 ∧ tacticCode .exact % 2 = 0 ∧ tacticCode .reflexivity % 2 = 0 ∧
      tacticCode .lia % 2 = 0) ∧
    (tacticCode .applyNot % 2 = 1 ∧ tacticCode .nnpp % 2 = 1 ∧ tacticCode .exfalso % 2 = 1 ∧
      tacticCode .discriminate % 2 = 1) ∧
    ([3, 3, 7, 7, 5, 6, 6, 6].map fieldFull).foldl triadicOp I_s = F_s ∧
    (deriveProof [3, 3, 7, 7, 5, 6, 6, 6]).1 = .forallEq ∧
    (deriveProof [3, 3, 7, 7, 5, 6, 6, 6]).2.length = 8 ∧
    ([3, 5].map fieldFull).foldl triadicOp I_s = F_s ∧
    ([4].map fieldFull).foldl triadicOp I_s = I_s ∧
    ([5, 6, 1, 5, 6].map fieldFull).foldl triadicOp I_s = F_s ∧
    (∀ d, closingTactic d = .reflexivity ∨ closingTactic d = .discriminate ∨
      closingTactic d = .lia) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro d; cases d <;> simp [closingTactic]

/-- The shape table is total (every value is one of the nine shapes), and the master
conjunction. ORACLE: 00-foundations/AxiomToProof.v : shape_valid AXIOM_TO_PROOF -/
theorem axiom_to_proof :
    (∀ n, fieldFull n = I_s ∨ fieldFull n = N_s ∨ fieldFull n = F_s) ∧
    (∀ cc, (deriveProof cc).2.length = cc.length) ∧ (∀ cc, fullProof cc ≠ []) ∧
    (tacticCode .intro % 2 = 0 ∧ tacticCode .applyNot % 2 = 1) ∧
    (∀ d k, shapeFromDiagonal d k ∈
      [Shape.eq, .impl, .iff, .neq, .neg, .absurd, .forallEq, .exists_, .forallFn]) := by
  refine ⟨fun n => ?_, derive_length, full_proof_nonempty, by decide, fun d k => ?_⟩
  · cases h : fieldFull n <;> simp
  · cases d <;> simp only [shapeFromDiagonal] <;> split_ifs <;> simp

end AxiomToProof

/-! ### `00-foundations/SpaceFromLight.v`

The file's `Parameter c G M` with `Axiom c_positive, G_positive, M_positive` are consistent; here
they are variables with positivity hypotheses. Everything is elementary real arithmetic about the
Minkowski quadratic form `-c²Δt² + Δx² + Δy² + Δz²`. -/
namespace SpaceFromLight

structure Pt where
  x : ℝ
  y : ℝ
  z : ℝ

structure Ev where
  loc : Pt
  t : ℝ

noncomputable def dist (p q : Pt) : ℝ := Real.sqrt ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2)

noncomputable def travelTime (c : ℝ) (p q : Pt) : ℝ := dist p q / c

def mink (c : ℝ) (e1 e2 : Ev) : ℝ :=
  -c ^ 2 * (e2.t - e1.t) ^ 2 + (e2.loc.x - e1.loc.x) ^ 2 + (e2.loc.y - e1.loc.y) ^ 2 +
    (e2.loc.z - e1.loc.z) ^ 2

def spacelike (c : ℝ) (e1 e2 : Ev) : Prop := mink c e1 e2 > 0
def timelike (c : ℝ) (e1 e2 : Ev) : Prop := mink c e1 e2 < 0
def lightlike (c : ℝ) (e1 e2 : Ev) : Prop := mink c e1 e2 = 0

def sigTime (c : ℝ) : ℝ := -c ^ 2

/-- ORACLE: 00-foundations/SpaceFromLight.v : c2_pos -/
theorem c2_pos {c : ℝ} (hc : c > 0) : c ^ 2 > 0 := by positivity

/-- ORACLE: 00-foundations/SpaceFromLight.v : div_pos_lemma -/
theorem div_pos_lemma (a b : ℝ) (ha : a > 0) (hb : b > 0) : a / b > 0 := div_pos ha hb

/-- ORACLE: 00-foundations/SpaceFromLight.v : spatial_metric_symmetric -/
theorem dist_symm (p q : Pt) : dist p q = dist q p := by unfold dist; ring_nf

/-- ORACLE: 00-foundations/SpaceFromLight.v : spatial_metric_self_zero -/
theorem dist_self (p : Pt) : dist p p = 0 := by simp [dist]

/-- ORACLE: 00-foundations/SpaceFromLight.v : spatial_distance_nonneg -/
theorem dist_nonneg (p q : Pt) : dist p q ≥ 0 := Real.sqrt_nonneg _

/-- ORACLE: 00-foundations/SpaceFromLight.v : light_travel_time_nonneg -/
theorem travelTime_nonneg {c : ℝ} (hc : c > 0) (p q : Pt) : travelTime c p q ≥ 0 :=
  div_nonneg (dist_nonneg p q) hc.le

/-- ORACLE: 00-foundations/SpaceFromLight.v : c_is_crossing_rate lightlike_implies_c_propagation c_rate_iff_lightlike -/
theorem lightlike_iff (c : ℝ) (e1 e2 : Ev) :
    lightlike c e1 e2 ↔ (e2.loc.x - e1.loc.x) ^ 2 + (e2.loc.y - e1.loc.y) ^ 2 +
      (e2.loc.z - e1.loc.z) ^ 2 = c ^ 2 * (e2.t - e1.t) ^ 2 := by
  unfold lightlike mink; constructor <;> intro h <;> linarith

/-- ORACLE: 00-foundations/SpaceFromLight.v : time_signature_negative space_signatures_positive signature_opposition -/
theorem signature_opposition {c : ℝ} (hc : c > 0) :
    sigTime c < 0 ∧ (1 : ℝ) > 0 ∧ sigTime c * 1 < 0 := by
  have := c2_pos hc; unfold sigTime; refine ⟨by linarith, one_pos, by linarith⟩

/-- ORACLE: 00-foundations/SpaceFromLight.v : minkowski_is_signature_weighted zone_boundary_zero_signature -/
theorem mink_weighted (c : ℝ) (e1 e2 : Ev) :
    mink c e1 e2 = sigTime c * (e2.t - e1.t) ^ 2 + 1 * (e2.loc.x - e1.loc.x) ^ 2 +
      1 * (e2.loc.y - e1.loc.y) ^ 2 + 1 * (e2.loc.z - e1.loc.z) ^ 2 := by
  unfold mink sigTime; ring

/-- ORACLE: 00-foundations/SpaceFromLight.v : causal_trichotomy -/
theorem causal_trichotomy (c : ℝ) (e1 e2 : Ev) :
    spacelike c e1 e2 ∨ lightlike c e1 e2 ∨ timelike c e1 e2 := by
  unfold spacelike lightlike timelike
  rcases lt_trichotomy (mink c e1 e2) 0 with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h

noncomputable def rS (c G M : ℝ) : ℝ := 2 * G * M / c ^ 2

/-- ORACLE: 00-foundations/SpaceFromLight.v : r_s_positive -/
theorem rS_pos {c G M : ℝ} (hc : c > 0) (hG : G > 0) (hM : M > 0) : rS c G M > 0 := by
  unfold rS; positivity

/-- Trichotomy of `r` against the Schwarzschild radius, and the horizon lies between an inside
and an outside radius. ORACLE: 00-foundations/SpaceFromLight.v : BH_zone_trichotomy horizon_is_observer_position space_from_light -/
theorem bh_zones (rs : ℝ) :
    (∀ r, r > 0 → (0 < r ∧ r < rs) ∨ r = rs ∨ r > rs) ∧
    (∀ r1 r2, (0 < r1 ∧ r1 < rs) → r2 > rs → ∃ r, r = rs ∧ r1 < r ∧ r < r2) := by
  refine ⟨fun r hr => ?_, fun r1 r2 h1 h2 => ⟨rs, rfl, h1.2, h2⟩⟩
  rcases lt_trichotomy r rs with h | h | h
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end SpaceFromLight

/-! ### `00-foundations/set_witnessing.v` -/
namespace SetWitnessing

mutual
inductive PreFormal
  | null
  | witnessed (s : WSet)
inductive WSet
  | empty
  | extend (a b : WSet)
end

def depth : WSet → ℕ
  | .empty => 0
  | .extend a b => 1 + max (depth a) (depth b)

def level : PreFormal → Option ℕ
  | .null => none
  | .witnessed s => some (depth s)

/-- The "two kinds of nothing" are distinct constructors; the levels are computed.
ORACLE: 00-foundations/set_witnessing.v : null_neq_empty empty_at_level_zero null_has_no_level W0_products_distinct -/
theorem nothing_table :
    PreFormal.null ≠ .witnessed .empty ∧ level (.witnessed .empty) = some 0 ∧
      level .null = none := ⟨fun h => PreFormal.noConfusion h, rfl, rfl⟩

/-- ORACLE: 00-foundations/set_witnessing.v : extend_strictly_deeper -/
theorem extend_strictly_deeper (a b : WSet) :
    depth a < depth (.extend a b) ∧ depth b < depth (.extend a b) := by
  simp only [depth]
  have h1 := Nat.le_max_left (depth a) (depth b)
  have h2 := Nat.le_max_right (depth a) (depth b)
  exact ⟨by omega, by omega⟩

/-- ORACLE: 00-foundations/set_witnessing.v : mul6_mod2 mul6_mod3 mod6_mod2 mod6_mod3 -/
theorem mod6_facts (k r n : ℕ) :
    (6 * k + r) % 2 = r % 2 ∧ (6 * k + r) % 3 = r % 3 ∧ n % 2 = n % 6 % 2 ∧ n % 3 = n % 6 % 3 := by
  refine ⟨by omega, by omega, by omega, by omega⟩

open TDLean.Symbols.Primes in
/-- ORACLE: 00-foundations/set_witnessing.v : exp2_pos pow2_mod2 fermat_mod2 -/
theorem fermat_odd (n k : ℕ) (hk : 0 < k) :
    0 < exp2 n ∧ 2 ^ k % 2 = 0 ∧ fermatNumber n % 2 = 1 := by
  have h1 : 0 < exp2 n := by rw [exp2_eq]; exact Nat.two_pow_pos n
  have h2 : ∀ k, 0 < k → 2 ^ k % 2 = 0 := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Nat.pow_succ, Nat.mul_mod_left]
  refine ⟨h1, h2 k hk, ?_⟩
  unfold fermatNumber; rw [Nat.add_mod, h2 _ h1]

open TDLean.Symbols.Primes in
/-- `fermat_is_resonant` is false: `F₀ = 3` is divisible by 3 (the file reaches it through the
false Admitted `pow2_exp2_mod3`). ORACLE: 00-foundations/set_witnessing.v : fermat_is_resonant -/
theorem fermat_is_resonant_false : ¬ ∀ n, IsResonant (fermatNumber n) := fun h => by
  have := (h 0).2; simp [fermatNumber, exp2] at this

open TDLean.Symbols.Primes in
/-- True version: `Fₙ` is coprime to 6 for `n ≥ 1`. ORACLE: 00-foundations/set_witnessing.v : fermat_is_resonant -/
theorem fermat_is_resonant_of_pos (n : ℕ) (hn : 1 ≤ n) : IsResonant (fermatNumber n) :=
  (resonant_iff_position _).2 (Or.inr (fermat_mod_six n hn))

def implicitOrder (x y : WSet) : Prop := depth x ≤ depth y

def IsResonant' (n : ℕ) : Prop := n % 2 ≠ 0 ∧ n % 3 ≠ 0

def partialOrder (x y : WSet) : Prop :=
  depth x = depth y ∧ ¬ (IsResonant' (depth x % 6) ∧ IsResonant' (depth y % 6))

/-- ORACLE: 00-foundations/set_witnessing.v : implicit_order_refl implicit_order_trans orders_irreducible -/
theorem orders :
    (∀ x, implicitOrder x x) ∧ (∀ x y z, implicitOrder x y → implicitOrder y z → implicitOrder x z) ∧
    ∃ x y, implicitOrder x y ∧ ¬ partialOrder x y :=
  ⟨fun _ => Nat.le_refl _, fun _ _ _ h1 h2 => Nat.le_trans h1 h2, .empty, .extend .empty .empty,
    Nat.zero_le _, fun h => absurd h.1 (by decide)⟩

def reachable : WSet → Prop
  | .empty => True
  | .extend a b => reachable a ∧ reachable b

/-- `reachable` is `True` built up structurally: every set is reachable. Vacuous content.
ORACLE: 00-foundations/set_witnessing.v : all_sets_reachable -/
theorem all_reachable : ∀ s, reachable s
  | .empty => trivial
  | .extend a b => ⟨all_reachable a, all_reachable b⟩

end SetWitnessing

/-! ### `00-foundations/SyntaxEmergence.v`

The "perturbation" theorems `:293, :319, :337` assume `zones_overlap G`, `no_bridge G`,
`complete_system G`. For the file's `GodelSystem` (soundness plus `truth (encode P) ↔ P`) each
of the three is refutable, so those theorems are vacuous. -/
namespace SyntaxEmergence

structure GodelSystem where
  provable : ℕ → Prop
  encode : Prop → ℕ
  truth : ℕ → Prop
  soundness : ∀ n, provable n → truth n
  encode_truth : ∀ P, truth (encode P) ↔ P

def EffectProof (G : GodelSystem) (P : Prop) : Prop := G.provable (G.encode P)
def CauseProof (G : GodelSystem) (P : Prop) : Prop := P ∧ ¬ G.provable (G.encode P)

def ZonesOverlap (G : GodelSystem) : Prop := ∃ P, EffectProof G P ∧ CauseProof G P
def NoBridge (G : GodelSystem) : Prop := ∀ P Q, ¬ (CauseProof G P → EffectProof G Q)
def CompleteSystem (G : GodelSystem) : Prop := ∀ P, EffectProof G P

/-- All three perturbation hypotheses are false for every `GodelSystem`, and `∃! d : ℕ, True`
fails. ORACLE: 00-foundations/SyntaxEmergence.v : perturb_overlap_collapses_axiom_reflect perturb_no_bridge_removes_lift perturb_complete_system_removes_cause perturb_observer_removes_observer_expr -/
theorem perturbations_vacuous (G : GodelSystem) :
    ¬ ZonesOverlap G ∧ ¬ NoBridge G ∧ ¬ CompleteSystem G ∧ ¬ ∃! _ : ℕ, True := by
  refine ⟨fun ⟨_, he, _, hn⟩ => hn he, fun h => h False True fun hc => hc.1.elim,
    fun h => (G.encode_truth False).1 (G.soundness _ (h False)), ?_⟩
  rintro ⟨d, _, hu⟩
  have h0 := hu 0 trivial; have h1 := hu 1 trivial; omega

end SyntaxEmergence

/-! ### `00-foundations/twodiagonalwitnesses.v`

`field_op` is `Symbols.Triangle.Sym3.compose3` (same table, constructors `I_s, N_s, F_s`). -/
namespace TwoDiagonalWitnesses

open TDLean.Symbols.Triangle Sym3

/-- The finite facts of the file, on `compose3`.
ORACLE: 00-foundations/twodiagonalwitnesses.v : F_is_fixed_point I_is_fixed_point N_not_fixed_point two_poles_distinct exactly_two_poles witness1_observes_equator witness2_observes_everything witnesses_agree_on_equator equator_is_field_identity N_and_I_are_diagonal_witnesses witness1_touches_north_pole witness2_is_south_pole simultaneous_pole_observation TwoDiagonalWitnessesResolveTheField -/
theorem table :
    compose3 F F = F ∧ compose3 I I = I ∧ compose3 N N ≠ N ∧ I ≠ F ∧ compose3 N N = I ∧
    (∀ s, compose3 I s = s ∧ compose3 s I = s) ∧ compose3 N N = compose3 I I ∧
    (compose3 N N = I ∧ compose3 I I = I ∧ N ≠ I ∧ I ≠ F) ∧ compose3 N F = F ∧ N ≠ F := by
  refine ⟨rfl, rfl, by decide, by decide, rfl, fun s => ?_, rfl, by decide, rfl, by decide⟩
  cases s <;> exact ⟨rfl, rfl⟩

/-- The attractor of any witness pair is `I`: the only idempotents of `{F, I, N}` are `F` and `I`.
ORACLE: 00-foundations/twodiagonalwitnesses.v : canonical_witnesses_unique -/
theorem attractor_unique (a : Sym3) (h : compose3 a a = a) (hF : a ≠ F) : a = I := by
  cases a <;> simp_all [compose3]

end TwoDiagonalWitnesses

/-! ### `00-foundations/SelfCollapse.v` -/
namespace SelfCollapse

inductive Stratum | wholeS3 | cliffordT | gaugeCirc | discPoint
  deriving DecidableEq, Repr

open Stratum

def descent : Stratum → Stratum
  | wholeS3 => cliffordT
  | cliffordT => gaugeCirc
  | gaugeCirc => discPoint
  | discPoint => discPoint

def complement : Stratum → Stratum
  | wholeS3 => discPoint
  | cliffordT => cliffordT
  | gaugeCirc => gaugeCirc
  | discPoint => wholeS3

/-- `discPoint` is the unique fixed point of the descent, every stratum reaches it in at most
three steps, and the inverse-image tree is the one the file describes.
ORACLE: 00-foundations/SelfCollapse.v : discpoint_is_fixed no_other_fixed_point forward_collapse attractor_theorem preimage_of_discpoint preimage_of_gaugecirc preimage_of_cliffordt wholes3_has_no_preimage inverse_reconstruction attractor_generates_tower -/
theorem descent_table :
    descent discPoint = discPoint ∧ (∀ s, descent s = s → s = discPoint) ∧
    (∀ s, descent^[3] s = discPoint) ∧
    descent gaugeCirc = discPoint ∧ descent cliffordT = gaugeCirc ∧
    descent wholeS3 = cliffordT ∧ (∀ s, descent s ≠ wholeS3) := by
  refine ⟨rfl, fun s h => ?_, fun s => ?_, rfl, rfl, rfl, fun s => ?_⟩ <;> cases s <;>
    simp_all [descent]

/-- ORACLE: 00-foundations/SelfCollapse.v : depth_complement_involution cliffordt_self_dual involution_structure -/
theorem complement_table :
    (∀ s, complement (complement s) = s) ∧
    (∀ s, complement s = s ↔ s = cliffordT ∨ s = gaugeCirc) ∧
    complement wholeS3 = discPoint ∧ complement discPoint = wholeS3 := by
  refine ⟨fun s => ?_, fun s => ?_, rfl, rfl⟩ <;> cases s <;> simp [complement]

open TDLean.Synthesis.Cores in
/-- `1/(n+1)` tends to `0`, stays positive and is injective. From `Synthesis.Cores.fGap_*`.
ORACLE: 00-foundations/SelfCollapse.v : formal_anti_collapse -/
theorem formal_anti_collapse :
    Filter.Tendsto fGap Filter.atTop (nhds 0) ∧ (∀ n, 0 < fGap n) ∧ Function.Injective fGap ∧
      ¬ ∃ n, fGap n = 0 :=
  ⟨fGap_tendsto, fGap_pos, fGap_strictAnti.injective, fun ⟨n, h⟩ => (fGap_pos n).ne' h⟩

end SelfCollapse

end TDLean.Foundations.CoqCover4

