/-
  TDLean.Complexity.CoqCover1 -- the unnamed results of the clause-model files of
  `complexity-sat/` (phase 2 of the Coq migration: every Coq result gets a checked or recorded
  outcome).

  * `FanoBinary3SAT.v`: finite facts about `GF(2)³` and one 3-clause, one `decide` table.
    "The 3SAT truth table is a binary Fano plane" amounts to: a clause on three distinct variables
    is falsified by exactly one of the 8 rows. Nothing about NP-completeness follows.
  * `ThreeSAT_Instances.v`: five hand-picked satisfiable formulas and the unsatisfiable `inst6`,
    over the shared model of `Complexity.ThreeSAT`; one table. `inst6_N_kernel_nonempty` is
    strengthened (no length hypothesis).
  * `ThreeSAT_InverseConstruction.v`: the true bookkeeping lemmas ported; the consequences of the
    false Admitted `construct_satisfies_first_lit` refuted (`construct_satisfies_clause_false`,
    `kernel_in_domain_false`, `PvsNP_3SAT_construct_closed_false`).
  * `ThreeSAT_Polynomial.v`: the true lemmas. `sat_3SAT_polynomial_on_0deg` ("3SAT is polynomial")
    is a conjunction of `decode ∘ encode = id`, additivity of a clause count, and `count ≤ length`.
  * `ThreeSAT_ClauseResolution.v`: a three-valued `OR` table.
  * `PvsNP_3SAT.v`: its own literal model (`Pos | Neg | DC`); everything ported. Its
    "P ≠ NP" (`gap_implies_P_neq_NP`) is about two arbitrary predicates: if some element is in
    the second and not the first, they differ. No machine, no time bound, no 3-SAT.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as the rest of `Complexity`.
-/
import TDLean.Complexity.ThreeSAT
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Prod
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Complexity.CoqCover1

open TDLean.Complexity.ThreeSAT

/-! ### `FanoBinary3SAT.v` -/

/-- `FanoBinary3SAT.v : BVec3`. -/
abbrev BVec3 := Bool × Bool × Bool

/-- `FanoBinary3SAT.v : all_assignments`. -/
def allAssignments : List BVec3 :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- `FanoBinary3SAT.v : sat_pos_clause`. -/
def satPosClause : BVec3 → Bool
  | (x, y, z) => x || y || z

/-- `FanoBinary3SAT.v : FanoPoint3`. -/
inductive FanoPoint3 | FP1 | FP2 | FP3 | FP4 | FP5 | FP6 | FP7
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum FanoPoint3 :=
  ⟨FanoPoint3.enumList, fun x => List.mem_of_getElem? (FanoPoint3.enumList_getElem?_ctorIdx_eq x)⟩

open FanoPoint3

/-- `FanoBinary3SAT.v : fano_to_bvec`. -/
def fanoToBvec : FanoPoint3 → BVec3
  | FP1 => (false, false, true)
  | FP2 => (false, true, false)
  | FP3 => (false, true, true)
  | FP4 => (true, false, false)
  | FP5 => (true, false, true)
  | FP6 => (true, true, false)
  | FP7 => (true, true, true)

/-- `FanoBinary3SAT.v : bvec_xor`. -/
def bvecXor : BVec3 → BVec3 → BVec3
  | (a1, a2, a3), (b1, b2, b3) => (a1 ^^ b1, a2 ^^ b2, a3 ^^ b3)

/-- `FanoBinary3SAT.v : zero_vec`. -/
def zeroVec : BVec3 := (false, false, false)

/-- `FanoBinary3SAT.v : clause_sat3`. -/
def clauseSat3 : BVec3 → Bool → Bool → Bool → Bool
  | (x, y, z), p1, p2, p3 => (x == p1) || (y == p2) || (z == p3)

/-- The finite facts of `FanoBinary3SAT.v`, checked by `decide`. "Poincaré", "BSD" etc. are names
  of rows; `poincare_on_diagonal` says the row `(1,1,0)` has equal first two entries.
  ORACLE: complexity-sat/FanoBinary3SAT.v : eight_assignments all_false_unsatisfied all_nonzero_satisfied seven_satisfying_rows fano_point_satisfies_clause fano_points_distinct_bvec poincare_on_diagonal poincare_xor_self every_point_xor_self zero_not_fano zero_iff_unsatisfied clause_removes_exactly_one clause_satisfies_all_others -/
theorem fano_table :
    allAssignments.length = 8 ∧
    satPosClause (false, false, false) = false ∧
    (∀ v : BVec3, v ≠ (false, false, false) → satPosClause v = true) ∧
    (allAssignments.filter satPosClause).length = 7 ∧
    (∀ p, satPosClause (fanoToBvec p) = true) ∧
    (fanoToBvec FP1 ≠ fanoToBvec FP2 ∧ fanoToBvec FP1 ≠ fanoToBvec FP3 ∧
      fanoToBvec FP1 ≠ fanoToBvec FP4 ∧ fanoToBvec FP2 ≠ fanoToBvec FP3 ∧
      fanoToBvec FP4 ≠ fanoToBvec FP5 ∧ fanoToBvec FP6 ≠ fanoToBvec FP7) ∧
    (fanoToBvec FP6).1 = (fanoToBvec FP6).2.1 ∧
    bvecXor (fanoToBvec FP6) (fanoToBvec FP6) = (false, false, false) ∧
    (∀ p, bvecXor (fanoToBvec p) (fanoToBvec p) = (false, false, false)) ∧
    (∀ p, fanoToBvec p ≠ zeroVec) ∧
    (∀ v, satPosClause v = false ↔ v = zeroVec) ∧
    (∀ p1 p2 p3 : Bool, clauseSat3 (!p1, !p2, !p3) p1 p2 p3 = false) ∧
    (∀ (v : BVec3) (p1 p2 p3 : Bool), v ≠ (!p1, !p2, !p3) → clauseSat3 v p1 p2 p3 = true) := by
  refine ⟨rfl, rfl, by decide, rfl, by decide, by decide, rfl, rfl, by decide, by decide,
    by decide, by decide, by decide⟩

/-! ### `ThreeSAT_Instances.v` (model: `Complexity.ThreeSAT`) -/

/-- `ThreeSAT_Instances.v : encode_var`. -/
def encodeVar (i : ℕ) (b : Bool) : ℕ := 2 * i + (if b then 0 else 1)

def inst1 : List Clause := [⟨pos 0, pos 1, pos 2⟩, ⟨pos 1, pos 2, pos 3⟩, ⟨pos 0, pos 2, pos 3⟩]
def inst2 : List Clause := [⟨neg 0, neg 1, neg 2⟩, ⟨neg 1, neg 2, neg 3⟩]
def inst3 : List Clause := [⟨pos 0, neg 1, pos 2⟩, ⟨neg 0, pos 1, neg 2⟩, ⟨pos 0, pos 1, neg 3⟩]
def inst4 : List Clause := [⟨pos 0, neg 0, pos 1⟩, ⟨pos 1, pos 2, pos 3⟩]
def inst5 : List Clause :=
  [⟨pos 0, pos 1, pos 2⟩, ⟨neg 0, pos 1, pos 2⟩, ⟨neg 1, pos 2, pos 3⟩, ⟨neg 2, neg 3, pos 0⟩]

/-- The instance table of `ThreeSAT_Instances.v` (five satisfying assignments checked, the
  "phase positions" `2i + [b = false]`, the tautological clause of `inst4`).
  ORACLE: complexity-sat/ThreeSAT_Instances.v : inst1_SAT inst1_all_I_phase inst2_SAT inst2_all_N_phase inst3_SAT inst3_axis_positions inst4_SAT inst4_tautology_any_x0_true inst4_tautology_any_x0_false inst5_SAT inst5_clause1 inst5_clause2 inst5_clause3 inst5_clause4 all_instances_correct -/
theorem instances_table :
    satFormula [true, true, true, true] inst1 = true ∧
    (encodeVar 0 true = 0 ∧ encodeVar 1 true = 2 ∧ encodeVar 2 true = 4 ∧ encodeVar 3 true = 6) ∧
    satFormula [false, false, false, false] inst2 = true ∧
    (encodeVar 0 false = 1 ∧ encodeVar 1 false = 3 ∧ encodeVar 2 false = 5 ∧
      encodeVar 3 false = 7) ∧
    satFormula [true, true, true, false] inst3 = true ∧
    encodeVar 3 false = 7 ∧
    satFormula [true, true, true, true] inst4 = true ∧
    (∀ v0 : Bool, satClause [v0, true, true, true] ⟨pos 0, neg 0, pos 1⟩ = true) ∧
    (∀ v0 : Bool, satClause [v0, false, true, true] ⟨pos 0, neg 0, pos 1⟩ = true) ∧
    satFormula [true, true, true, true] inst5 = true ∧
    (∀ c ∈ inst5, satClause [true, true, true, true] c = true) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, by decide,
    by decide, rfl, by decide⟩

/-- **Strengthened** (no `length asgn ≥ 1`): every assignment falsifies a clause of `inst6`.
  ORACLE: complexity-sat/ThreeSAT_Instances.v : inst6_N_kernel_nonempty -/
theorem inst6_N_kernel_nonempty (a : Assignment) : ∃ c ∈ inst6, satClause a c = false := by
  match a with
  | [] => exact ⟨⟨pos 0, pos 0, pos 0⟩, by decide, rfl⟩
  | true :: _ => exact ⟨⟨neg 0, neg 0, neg 0⟩, by decide, rfl⟩
  | false :: _ => exact ⟨⟨pos 0, pos 0, pos 0⟩, by decide, rfl⟩

/-! ### `ThreeSAT_InverseConstruction.v` -/

/-- ORACLE: complexity-sat/ThreeSAT_InverseConstruction.v : score_additive
  (= ThreeSAT_Polynomial.v : score_is_linear) -/
theorem score_additive (a : Assignment) (f₁ f₂ : List Clause) :
    formulaScore a (f₁ ++ f₂) = formulaScore a f₁ + formulaScore a f₂ := by
  simp [formulaScore, List.filter_append]

/-- ORACLE: complexity-sat/ThreeSAT_InverseConstruction.v : score_commutative -/
theorem score_commutative (a : Assignment) (f₁ f₂ : List Clause) :
    formulaScore a (f₁ ++ f₂) = formulaScore a (f₂ ++ f₁) := by
  rw [score_additive, score_additive, Nat.add_comm]

/-- ORACLE: complexity-sat/ThreeSAT_InverseConstruction.v : sat_permutation_invariant -/
theorem sat_permutation_invariant (a : Assignment) (f₁ f₂ : List Clause) :
    satFormula a (f₁ ++ f₂) = satFormula a (f₂ ++ f₁) := by
  simp [satFormula, List.all_append, Bool.and_comm]

/-- ORACLE: complexity-sat/ThreeSAT_InverseConstruction.v : clause_add_commutes -/
theorem clause_add_commutes (a : Assignment) (c : Clause) (f : List Clause) :
    satFormula a ([c] ++ f) = satFormula a (f ++ [c]) :=
  sat_permutation_invariant a [c] f

/-- ORACLE: complexity-sat/ThreeSAT_InverseConstruction.v : conflict_free_pos_lit_sat
  (despite its name, no conflict-freeness is involved: a true first literal satisfies) -/
theorem conflict_free_pos_lit_sat (c : Clause) (a : Assignment) (hp : c.l1.pol = true)
    (hn : a[c.l1.var]? = some true) : satClause a c = true := by
  have : evalLit a c.l1 = true := by rw [evalLit, hn, hp]; rfl
  simp [satClause, this]

/-- ORACLE: complexity-sat/ThreeSAT_InverseConstruction.v : construct_asgn_length -/
theorem construct_asgn_length (n : ℕ) (f : List Clause) : (constructAsgn n f).length = n := by
  simp [constructAsgn]

/-- From `ThreeSAT.constructAsgn_getElem?`.
  ORACLE: complexity-sat/ThreeSAT_InverseConstruction.v : construct_asgn_nth -/
theorem construct_asgn_nth (n : ℕ) (f : List Clause) (i : ℕ) (hi : i < n) :
    (constructAsgn n f)[i]? = some (extractPolarity i f) :=
  constructAsgn_getElem? f hi

/-- **False** (it rests on the false Admitted `construct_satisfies_first_lit`): `inst6` at `n = 1`.
  ORACLE: complexity-sat/ThreeSAT_InverseConstruction.v : construct_satisfies_clause -/
theorem construct_satisfies_clause_false :
    ¬ ∀ (n : ℕ) (c : Clause) (f : List Clause), c.l1.var < n → c ∈ f →
      satClause (constructAsgn n f) c = true :=
  fun h => absurd (h 1 ⟨neg 0, neg 0, neg 0⟩ inst6 (by decide) (by decide)) (by decide)

/-- True: same members give the same `sat_formula` (no length hypothesis needed).
  ORACLE: complexity-sat/ThreeSAT_InverseConstruction.v : sat_permutation_same -/
theorem sat_permutation_same (a : Assignment) (f₁ f₂ : List Clause) (h : ∀ c, c ∈ f₁ ↔ c ∈ f₂)
    (_ : f₁.length = f₂.length) : satFormula a f₁ = satFormula a f₂ := by
  apply Bool.eq_iff_iff.2
  simp only [satFormula, List.all_eq_true]
  exact ⟨fun H c hc => H c ((h c).2 hc), fun H c hc => H c ((h c).1 hc)⟩

/-- `ThreeSAT_InverseConstruction.v : sat_kernel`. -/
def SatKernel (f : List Clause) : Prop :=
  ∃ n, (∀ c ∈ f, c.l1.var < n) ∧ formulaConflictFree f = true

/-- `ThreeSAT_InverseConstruction.v : sat_domain`. -/
def SatDomain (f : List Clause) : Prop := ∃ a, satFormula a f = true

/-- **False**: `inst6` is conflict-free with first literals in range `1`, and unsatisfiable. So the
  file's `sat_system : FormalSystem` cannot be built, and `sat_kernel_absorbed` is about it.
  ORACLE: complexity-sat/ThreeSAT_InverseConstruction.v : kernel_in_domain -/
theorem kernel_in_domain_false : ¬ ∀ f, SatKernel f → SatDomain f := fun h => by
  obtain ⟨a, ha⟩ := h inst6 ⟨1, by decide, inst6_conflictFree⟩
  rw [inst6_UNSAT] at ha
  exact Bool.false_ne_true ha

/-- **False**: the "P = NP_construct" master theorem (its first four conjuncts; the fifth is about
  `sat_system`, whose construction needs the false third/fourth). Third conjunct refuted by
  `ThreeSAT.inverse_construction_false`.
  ORACLE: complexity-sat/ThreeSAT_InverseConstruction.v : PvsNP_3SAT_construct_closed -/
theorem PvsNP_3SAT_construct_closed_false :
    ¬ ((∀ a f₁ f₂, formulaScore a (f₁ ++ f₂) = formulaScore a (f₂ ++ f₁)) ∧
       (∀ a f₁ f₂, satFormula a (f₁ ++ f₂) = satFormula a (f₂ ++ f₁)) ∧
       (∀ (f : List Clause) (n : ℕ), (∀ c ∈ f, c.l1.var < n) →
          ∃ a : Assignment, a.length = n ∧ satFormula a f = true) ∧
       (∀ f, SatKernel f → SatDomain f)) :=
  fun h => inverse_construction_false h.2.2.1

/-! ### `ThreeSAT_Polynomial.v` (same model) -/

/-- `ThreeSAT_Polynomial.v : decode_var`. -/
def decodeVar (p : ℕ) : Bool := p % 2 == 0

/-- ORACLE: complexity-sat/ThreeSAT_Polynomial.v : encode_decode_var -/
theorem encode_decode_var (i : ℕ) (b : Bool) : decodeVar (encodeVar i b) = b := by
  cases b
  · have h : (2 * i + 1) % 2 = 1 := by omega
    show ((2 * i + 1) % 2 == 0) = false
    rw [h]; rfl
  · have h : (2 * i + 0) % 2 = 0 := by omega
    show ((2 * i + 0) % 2 == 0) = true
    rw [h]; rfl

/-- ORACLE: complexity-sat/ThreeSAT_Polynomial.v : encode_positions_distinct -/
theorem encode_positions_distinct (i j : ℕ) (b₁ b₂ : Bool) (h : i ≠ j) :
    encodeVar i b₁ ≠ encodeVar j b₂ := by
  cases b₁ <;> cases b₂ <;> simp [encodeVar] <;> omega

/-- The distinctness and range hypotheses are unused.
  ORACLE: complexity-sat/ThreeSAT_Polynomial.v : distinct_vars_clause_satisfiable -/
theorem distinct_vars_clause_satisfiable (c : Clause) (a : Assignment)
    (h : a[c.l1.var]? = some c.l1.pol) : satClause a c = true := by
  have : evalLit a c.l1 = true := by rw [evalLit, h]; exact beq_iff_eq.2 rfl
  rw [satClause, this]; rfl

/-- ORACLE: complexity-sat/ThreeSAT_Polynomial.v : score_lives_on_0deg -/
theorem score_lives_on_0deg (f : List Clause) (a : Assignment) : formulaScore a f ≤ f.length :=
  List.length_filter_le _ _

/-- "3SAT is polynomial on the 0° axis": nothing about an algorithm or its running time.
  ORACLE: complexity-sat/ThreeSAT_Polynomial.v : score_is_linear sat_3SAT_polynomial_on_0deg -/
theorem sat_3SAT_polynomial_on_0deg :
    (∀ i b, decodeVar (encodeVar i b) = b) ∧
    (∀ f₁ f₂ a, formulaScore a (f₁ ++ f₂) = formulaScore a f₁ + formulaScore a f₂) ∧
    (∀ f a, formulaScore a f ≤ f.length) ∧
    (∀ (c : Clause) (a : Assignment), a[c.l1.var]? = some c.l1.pol → satClause a c = true) ∧
    ([] : List Clause).length = 0 ∧ (∀ (c : Clause) f, (c :: f).length = 1 + f.length) :=
  ⟨encode_decode_var, fun f₁ f₂ a => score_additive a f₁ f₂, fun f a => score_lives_on_0deg f a,
    distinct_vars_clause_satisfiable, rfl, fun _ f => Nat.add_comm _ _⟩

/-! ### `ThreeSAT_ClauseResolution.v` -/

/-- `ThreeSAT_ClauseResolution.v : Sym3`. -/
inductive RSym | I | N | F
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum RSym :=
  ⟨RSym.enumList, fun x => List.mem_of_getElem? (RSym.enumList_getElem?_ctorIdx_eq x)⟩

/-- `ThreeSAT_ClauseResolution.v : sym_OR`, verbatim. -/
def symOR : RSym → RSym → RSym
  | .F, x => x
  | x, .F => x
  | .I, _ => .I
  | _, .I => .I
  | .N, .N => .N

/-- `ThreeSAT_ClauseResolution.v : clause_resolves`. -/
def clauseResolves (l1 l2 l3 : RSym) : RSym := symOR l1 (symOR l2 l3)

/-- `ThreeSAT_ClauseResolution.v : assign_to_sym`. -/
def assignToSym (value pol : Bool) : RSym := if value == pol then .I else .N

/-- `ThreeSAT_ClauseResolution.v : eval_clause`. -/
def evalClauseR (a : ℕ → Bool) (v1 v2 v3 : ℕ) (p1 p2 p3 : Bool) : RSym :=
  clauseResolves (assignToSym (a v1) p1) (assignToSym (a v2) p2) (assignToSym (a v3) p3)

/-- `ThreeSAT_ClauseResolution.v : formula_resolves`. -/
def formulaResolves (s : List RSym) : Bool := s.all fun x => x == .I

theorem clauseResolves_I_left (x y : RSym) : clauseResolves .I x y = .I := by
  revert x y; decide

/-- ORACLE: complexity-sat/ThreeSAT_ClauseResolution.v : clause_resolves_iff_one_I all_F_does_not_resolve one_variable_resolves empty_formula_resolves cons_formula_resolves -/
theorem clauseResolution :
    (∀ l1 l2 l3, (∃ l, (l = l1 ∨ l = l2 ∨ l = l3) ∧ l = .I) → clauseResolves l1 l2 l3 = .I) ∧
    clauseResolves .F .F .F = .F ∧
    (∀ (v1 v2 v3 : ℕ) (p1 p2 p3 : Bool), v1 ≠ v2 → v1 ≠ v3 →
      evalClauseR (fun i => if i = v1 then p1 else false) v1 v2 v3 p1 p2 p3 = .I) ∧
    formulaResolves [] = true ∧
    (∀ s rest, formulaResolves (s :: rest) = true → s = .I ∧ formulaResolves rest = true) := by
  refine ⟨?_, rfl, ?_, rfl, ?_⟩
  · have key : ∀ l1 l2 l3 : RSym, (l1 = .I ∨ l2 = .I ∨ l3 = .I) →
        clauseResolves l1 l2 l3 = .I := by decide
    rintro l1 l2 l3 ⟨l, h, rfl⟩
    rcases h with h | h | h
    · exact key _ _ _ (Or.inl h.symm)
    · exact key _ _ _ (Or.inr (Or.inl h.symm))
    · exact key _ _ _ (Or.inr (Or.inr h.symm))
  · intro v1 v2 v3 p1 p2 p3 _ _
    have e : assignToSym (if v1 = v1 then p1 else false) p1 = .I := by
      rw [if_pos rfl]; unfold assignToSym; rw [if_pos (beq_iff_eq.2 rfl)]
    show clauseResolves (assignToSym (if v1 = v1 then p1 else false) p1) _ _ = _
    rw [e]; exact clauseResolves_I_left _ _
  · intro s rest h
    simp only [formulaResolves, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    exact h

/-! ### `PvsNP_3SAT.v` (its own model) -/

/-- `PvsNP_3SAT.v : Literal` (a polarity, or don't-care). -/
inductive PLit | Pos | Neg | DC
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum PLit :=
  ⟨PLit.enumList, fun x => List.mem_of_getElem? (PLit.enumList_getElem?_ctorIdx_eq x)⟩

/-- `PvsNP_3SAT.v : Clause`. -/
structure PClause where
  lit1 : PLit
  lit2 : PLit
  lit3 : PLit

/-- `PvsNP_3SAT.v : eval_lit`. -/
def pEvalLit (a : ℕ → Bool) (v : ℕ) : PLit → Bool
  | .Pos => a v
  | .Neg => !a v
  | .DC => true

/-- `PvsNP_3SAT.v : clause_sat`. -/
def pClauseSat (a : ℕ → Bool) (c : PClause) (v1 v2 v3 : ℕ) : Bool :=
  pEvalLit a v1 c.lit1 || pEvalLit a v2 c.lit2 || pEvalLit a v3 c.lit3

/-- `PvsNP_3SAT.v : Sym3` and `triadic_op`. -/
inductive TSym | I | N | F
  deriving DecidableEq, Fintype

def triadicOp : TSym → TSym → TSym
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

/-- `PvsNP_3SAT.v : lit_sym`, `clause_diagonal`. -/
def litSym : PLit → TSym
  | .Pos => .I
  | .Neg => .N
  | .DC => .F

def clauseDiagonal (c : PClause) : TSym :=
  triadicOp (triadicOp (litSym c.lit1) (litSym c.lit2)) (litSym c.lit3)

/-- `PvsNP_3SAT.v : pow2`. -/
def pow2 : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * pow2 k

/-- `PvsNP_3SAT.v : SAT_Stream`, `sat_verify_cost`, `sat_search_cost`: the "costs" are the two
  record fields. -/
structure SATStream where
  space : ℕ
  clauses : ℕ

def satVerifyCost (s : SATStream) : ℕ := s.clauses
def satSearchCost (s : SATStream) : ℕ := s.space

/-- `PvsNP_3SAT.v : SATOp`, `sat_compose`, verbatim (first match wins). -/
inductive SATOp | Enumerate | Absorb | Verify | Check | Search
  deriving DecidableEq, Fintype

def satCompose : SATOp → SATOp → SATOp
  | .Enumerate, .Enumerate => .Enumerate
  | .Verify, .Verify => .Verify
  | .Absorb, .Absorb => .Absorb
  | .Check, .Check => .Check
  | .Search, .Search => .Search
  | .Absorb, _ => .Absorb
  | _, .Absorb => .Absorb
  | .Enumerate, x => x
  | x, .Enumerate => x
  | .Check, .Verify => .Absorb
  | .Verify, .Check => .Enumerate
  | .Search, .Verify => .Check
  | .Verify, .Search => .Check
  | .Search, .Check => .Absorb
  | .Check, .Search => .Absorb

/-- `PvsNP_3SAT.v : PNP_Sym7`, `pnp_compose`, verbatim (first match wins). -/
inductive PNP7 | Iin | Nin | Fi | Map | Iout | Nout | Fout
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum PNP7 :=
  ⟨PNP7.enumList, fun x => List.mem_of_getElem? (PNP7.enumList_getElem?_ctorIdx_eq x)⟩

def pnpCompose : PNP7 → PNP7 → PNP7
  | .Iin, .Iin => .Iin
  | .Nin, .Nin => .Iin
  | .Fi, .Fi => .Fi
  | .Iout, .Iout => .Iout
  | .Nout, .Nout => .Iout
  | .Fout, .Fout => .Fout
  | .Map, .Map => .Iin
  | .Map, .Iin => .Iout
  | .Map, .Nin => .Nout
  | .Map, .Fi => .Fout
  | .Map, .Iout => .Iin
  | .Map, .Nout => .Nin
  | .Map, .Fout => .Fi
  | .Fi, _ => .Fi
  | _, .Fi => .Fi
  | .Fout, _ => .Fout
  | _, .Fout => .Fout
  | _, _ => .Iin

/-- `PvsNP_3SAT.v : pnp_resolve`. -/
def pnpResolve : PNP7 → PNP7
  | .Nin => .Iin
  | .Nout => .Iout
  | .Map => .Iin
  | x => x

/-- The finite tables of `PvsNP_3SAT.v`.
  ORACLE: complexity-sat/PvsNP_3SAT.v : dc_always_sat dc_lit1_sat dc_clause_is_F pos_clause_is_I mixed_clause sat_nonassoc sat_nonassoc_lhs sat_nonassoc_rhs map_not_fixed_point map_sends_domain_to_codomain map_sends_codomain_to_domain trivial_always_solved pnp_resolution_two_values -/
theorem pvsnp3sat_table :
    (∀ a v1 v2 v3, pClauseSat a ⟨.DC, .DC, .DC⟩ v1 v2 v3 = true) ∧
    (∀ a l2 l3 v1 v2 v3, pClauseSat a ⟨.DC, l2, l3⟩ v1 v2 v3 = true) ∧
    (∀ l2 l3, clauseDiagonal ⟨.DC, l2, l3⟩ = .F) ∧
    clauseDiagonal ⟨.Pos, .Pos, .Pos⟩ = .I ∧
    clauseDiagonal ⟨.Pos, .Neg, .Pos⟩ = .N ∧
    satCompose (satCompose .Verify .Check) .Search ≠ satCompose .Verify (satCompose .Check .Search) ∧
    satCompose (satCompose .Verify .Check) .Search = .Search ∧
    satCompose .Verify (satCompose .Check .Search) = .Absorb ∧
    pnpCompose .Map .Map ≠ .Map ∧
    (pnpCompose .Map .Iin = .Iout ∧ pnpCompose .Map .Nin = .Nout ∧ pnpCompose .Map .Fi = .Fout) ∧
    (pnpCompose .Map .Iout = .Iin ∧ pnpCompose .Map .Nout = .Nin ∧ pnpCompose .Map .Fout = .Fi) ∧
    (∀ s, pnpCompose .Fi s = .Fi) ∧
    (∀ s, pnpResolve s = .Iin ∨ pnpResolve s = .Fi ∨ pnpResolve s = .Iout ∨
      pnpResolve s = .Fout) := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, by decide, rfl, rfl, by decide, rfl, rfl,
    by decide, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide, by decide⟩

/-- ORACLE: complexity-sat/PvsNP_3SAT.v : verify_cheaper_than_search -/
theorem verify_cheaper_than_search (n m : ℕ) (hm : m > 0) (_ : n ≥ 1) (h : pow2 n ≥ 2 * m) :
    satVerifyCost ⟨pow2 n, m⟩ < satSearchCost ⟨pow2 n, m⟩ := by
  simp only [satVerifyCost, satSearchCost]; omega

/-- ORACLE: complexity-sat/PvsNP_3SAT.v : sat_reconstruction -/
theorem sat_reconstruction (space clauses : ℕ) (_ : clauses > 0) :
    space / clauses * clauses + space % clauses = space := Nat.div_add_mod' space clauses

/-- ORACLE: complexity-sat/PvsNP_3SAT.v : verify_bounded -/
theorem verify_bounded (space clauses : ℕ) (h : clauses > 0) : space % clauses < clauses :=
  Nat.mod_lt _ h

section PvsNP

variable {Inst : Type} (chiP chiNP : Inst → Prop)

/-- `PvsNP_3SAT.v : lawvere_diag`, `verified`. -/
def lawvereDiag (φ : Inst → Inst → Prop) : Inst → Prop := fun i => ¬ φ i i
def Verified (φ : Inst → Inst → Prop) : Prop := ∀ i, φ i i

/-- Named "gap implies P ≠ NP", but `chi_P`, `chi_NP` are two arbitrary predicates on an arbitrary
  type: if some element satisfies the second and not the first, the predicates differ. No Turing
  machine, no time bound, no 3-SAT; the hypothesis `P ⊆ NP` is not needed.
  ORACLE: complexity-sat/PvsNP_3SAT.v : gap_implies_P_neq_NP -/
theorem gap_implies_P_neq_NP (h : ∃ g, chiNP g ∧ ¬ chiP g) : chiP ≠ chiNP := by
  obtain ⟨g, h1, h2⟩ := h
  intro e; exact h2 (e ▸ h1)

/-- ORACLE: complexity-sat/PvsNP_3SAT.v : verified_iff_no_obstruction -/
theorem verified_iff_no_obstruction (φ : Inst → Inst → Prop) :
    Verified φ ↔ ∀ i, ¬ lawvereDiag φ i :=
  ⟨fun h i hc => hc (h i), fun h i => Classical.byContradiction (h i)⟩

/-- ORACLE: complexity-sat/PvsNP_3SAT.v : gap_is_lawvere_obstruction -/
theorem gap_is_lawvere_obstruction (h : ∃ g, chiNP g ∧ ¬ chiP g) :
    ∃ i, lawvereDiag (fun x (_ : Inst) => chiP x) i :=
  let ⟨g, _, hg⟩ := h; ⟨g, hg⟩

/-- ORACLE: complexity-sat/PvsNP_3SAT.v : obstruction_prevents_completeness -/
theorem obstruction_prevents_completeness (h : ∃ g, chiNP g ∧ ¬ chiP g) :
    ¬ Verified (fun x (_ : Inst) => chiP x) :=
  fun hv => let ⟨g, _, hg⟩ := h; hg (hv g)

/-- The "master theorem": the three predicate facts above and the tables.
  ORACLE: complexity-sat/PvsNP_3SAT.v : PvsNP_3SAT_MASTER -/
theorem PvsNP_3SAT_MASTER :
    ((∃ g, chiNP g ∧ ¬ chiP g) → chiP ≠ chiNP) ∧
    ((∃ g, chiNP g ∧ ¬ chiP g) → ∃ i, lawvereDiag (fun x (_ : Inst) => chiP x) i) ∧
    ((∃ g, chiNP g ∧ ¬ chiP g) → ¬ Verified (fun x (_ : Inst) => chiP x)) ∧
    satCompose (satCompose .Verify .Check) .Search ≠ satCompose .Verify (satCompose .Check .Search) ∧
    pnpCompose .Map .Map ≠ .Map ∧ pnpCompose .Map .Map = .Iin ∧
    (∀ s, pnpCompose .Fi s = .Fi) ∧
    (∀ a v1 v2 v3, pClauseSat a ⟨.DC, .DC, .DC⟩ v1 v2 v3 = true) ∧
    (∀ n m, m > 0 → n ≥ 1 → pow2 n ≥ 2 * m →
      satVerifyCost ⟨pow2 n, m⟩ < satSearchCost ⟨pow2 n, m⟩) :=
  ⟨gap_implies_P_neq_NP chiP chiNP, gap_is_lawvere_obstruction chiP chiNP,
    obstruction_prevents_completeness chiP chiNP, pvsnp3sat_table.2.2.2.2.2.1,
    pvsnp3sat_table.2.2.2.2.2.2.2.2.1, rfl, pvsnp3sat_table.2.2.2.2.2.2.2.2.2.2.2.1,
    pvsnp3sat_table.1, verify_cheaper_than_search⟩

end PvsNP

end TDLean.Complexity.CoqCover1
