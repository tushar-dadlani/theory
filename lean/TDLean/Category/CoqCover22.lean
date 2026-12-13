/-
  TDLean.Category.CoqCover22 -- the unnamed results of `category-topos/CylindricAlgebra.v`
  and `PredicateAlgebra.v` (phase 2 of the Coq migration).

  * `CylindricAlgebra.v`: grid predicates `ℕ → ℕ → Bool` with bounded quantifiers
    `bexists`/`bforall` (`Cylindric.bexists`) and the bounded cylindrifications. All of its
    unnamed lemmas are true and are ported here verbatim: the Boolean-algebra identities,
    the specifications of `bexists`/`bforall`, their De Morgan duality, `C1`, `C3`, `C4`,
    `C7` and the duals `a_i = ¬ c_i ¬` in the bounded form. (The bounded `C2` holds only
    inside the bounds: `Cylindric.bounded_C2_false`; the unbounded algebra `Set (U × U)` is
    `Cylindric.cylindric_axioms`.)
  * `PredicateAlgebra.v`: the Boolean-algebra laws of `ℝ → Prop` (`Set ℝ`), from mathlib's
    `Set` lemmas, and their instances at `(0,1]` (two equal definitions). `union_complement`
    uses the file's own `Axiom classic`; in Lean it is `Set.union_compl_self`.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `CategoryWave1`.
-/
import Mathlib.Data.Real.Basic
import TDLean.Category.Cylindric

namespace TDLean.Category.CoqCover22

open TDLean.Category.Cylindric (bexists bexists_iff bc1)

/-! ### `CylindricAlgebra.v` -/

/-- `CylindricAlgebra.v : Pred`. -/
abbrev Pred := ℕ → ℕ → Bool

/-- `CylindricAlgebra.v : pred_eq` (`≡`). -/
def PredEq (P Q : Pred) : Prop := ∀ r c, P r c = Q r c

def pNot (P : Pred) : Pred := fun r c => !P r c
def pAnd (P Q : Pred) : Pred := fun r c => P r c && Q r c
def pOr (P Q : Pred) : Pred := fun r c => P r c || Q r c
def pBot : Pred := fun _ _ => false
def pTop : Pred := fun _ _ => true

/-- `CylindricAlgebra.v : bforall`. -/
def bforall : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && bforall k f

/-- `CylindricAlgebra.v : c0`. -/
def bc0 (R : ℕ) (P : Pred) : Pred := fun _ c => bexists R (fun r' => P r' c)
/-- `CylindricAlgebra.v : a1`. -/
def ba1 (C : ℕ) (P : Pred) : Pred := fun r _ => bforall C (P r)
/-- `CylindricAlgebra.v : a0`. -/
def ba0 (R : ℕ) (P : Pred) : Pred := fun _ c => bforall R (fun r' => P r' c)
/-- `CylindricAlgebra.v : d01`. -/
def bd01 : Pred := fun r c => r == c

/-- `≡` is an equivalence; the Boolean-algebra identities of `Pred`; and the two derived
  connectives (`ifthen_derivable`, `iff_derivable`).
  ORACLE: category-topos/CylindricAlgebra.v : pred_eq_refl pred_eq_sym pred_eq_trans pred_or_as_not_and_not pred_and_as_not_or_not pred_not_involutive pred_or_not pred_and_not or_eq_not_and_not ifthen_derivable iff_derivable -/
theorem pred_boolean_laws :
    (∀ P, PredEq P P) ∧ (∀ P Q, PredEq P Q → PredEq Q P) ∧
    (∀ P Q R, PredEq P Q → PredEq Q R → PredEq P R) ∧
    (∀ P Q, PredEq (pOr P Q) (pNot (pAnd (pNot P) (pNot Q)))) ∧
    (∀ P Q, PredEq (pAnd P Q) (pNot (pOr (pNot P) (pNot Q)))) ∧
    (∀ P, PredEq (pNot (pNot P)) P) ∧
    (∀ P, PredEq (pOr P (pNot P)) pTop) ∧
    (∀ P, PredEq (pAnd P (pNot P)) pBot) ∧
    (∀ P Q, PredEq (pNot (pAnd P (pNot Q))) (pOr (pNot P) Q)) ∧
    (∀ P Q, PredEq (pAnd (pNot (pAnd P (pNot Q))) (pNot (pAnd Q (pNot P))))
      (pAnd (pOr (pNot P) Q) (pOr (pNot Q) P))) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ h r c => (h r c).symm,
    fun _ _ _ h1 h2 r c => (h1 r c).trans (h2 r c), fun P Q r c => ?_, fun P Q r c => ?_,
    fun P r c => ?_, fun P r c => ?_, fun P r c => ?_, fun P Q r c => ?_, fun P Q r c => ?_⟩ <;>
  simp only [pOr, pAnd, pNot, pTop, pBot] <;>
  first | (cases P r c <;> cases Q r c <;> rfl) | (cases P r c <;> rfl)

theorem bforall_iff (n : ℕ) (f : ℕ → Bool) : bforall n f = true ↔ ∀ k < n, f k = true := by
  induction n with
  | zero => simp [bforall]
  | succ k ih =>
    simp only [bforall, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      exacts [h2 j hj, h1]
    · intro h; exact ⟨h k (Nat.lt_succ_self k), fun j hj => h j (by omega)⟩

/-- The specifications of the bounded quantifiers and their algebra.
  ORACLE: category-topos/CylindricAlgebra.v : bexists_spec bexists_false_spec bforall_spec bforall_negb_eq_negb_bexists bexists_negb_eq_negb_bforall bexists_and_const bexists_comm bforall_eq_negb_bexists_negb -/
theorem bounded_quantifiers :
    (∀ n f, bexists n f = true ↔ ∃ k, k < n ∧ f k = true) ∧
    (∀ n f, bexists n f = false ↔ ∀ k, k < n → f k = false) ∧
    (∀ n f, bforall n f = true ↔ ∀ k, k < n → f k = true) ∧
    (∀ n f, bforall n (fun k => !f k) = !bexists n f) ∧
    (∀ n f, bexists n (fun k => !f k) = !bforall n f) ∧
    (∀ n f (b : Bool), bexists n (fun k => f k && b) = (bexists n f && b)) ∧
    (∀ n m (f : ℕ → ℕ → Bool), bexists n (fun i => bexists m (fun j => f i j)) =
      bexists m (fun j => bexists n (fun i => f i j))) ∧
    (∀ n f, bforall n f = !bexists n (fun k => !f k)) := by
  have dm1 : ∀ n f, bforall n (fun k => !f k) = !bexists n f := by
    intro n f; induction n with
    | zero => rfl
    | succ k ih => simp only [bforall, bexists, ih, Bool.not_or]
  have dm2 : ∀ n f, bexists n (fun k => !f k) = !bforall n f := by
    intro n f; induction n with
    | zero => rfl
    | succ k ih => simp only [bforall, bexists, ih, Bool.not_and]
  refine ⟨fun n f => by simpa using bexists_iff n f, fun n f => ?_, fun n f => by
    simpa using bforall_iff n f, dm1, dm2, fun n f b => ?_, fun n m f => ?_, fun n f => ?_⟩
  · constructor
    · intro h k hk; cases hf : f k
      · rfl
      · exact absurd ((bexists_iff n f).2 ⟨k, hk, hf⟩) (by rw [h]; decide)
    · intro h; cases hb : bexists n f
      · rfl
      · obtain ⟨k, hk, hf⟩ := (bexists_iff n f).1 hb
        rw [h k hk] at hf; exact absurd hf (by decide)
  · induction n with
    | zero => rfl
    | succ k ih => simp only [bexists, ih]; cases f k <;> cases b <;> simp
  · apply Bool.eq_iff_iff.2
    simp only [bexists_iff]
    exact ⟨fun ⟨i, hi, j, hj, h⟩ => ⟨j, hj, i, hi, h⟩, fun ⟨j, hj, i, hi, h⟩ => ⟨i, hi, j, hj, h⟩⟩
  · rw [dm2, Bool.not_not]

/-- The bounded cylindric axioms `C1`, `C3`, `C4`, `C7`, the lemma `c0_d01_and`, and the
  duals `a_i = ¬ c_i ¬`.
  ORACLE: category-topos/CylindricAlgebra.v : C7 c0_d01_and a1_eq_not_c1_not a0_eq_not_c0_not -/
theorem bounded_cylindric :
    (∀ C, PredEq (bc1 C pBot) pBot) ∧ (∀ R, PredEq (bc0 R pBot) pBot) ∧
    (∀ C P Q, PredEq (bc1 C (pAnd P (bc1 C Q))) (pAnd (bc1 C P) (bc1 C Q))) ∧
    (∀ R P Q, PredEq (bc0 R (pAnd P (bc0 R Q))) (pAnd (bc0 R P) (bc0 R Q))) ∧
    (∀ R C P, PredEq (bc1 C (bc0 R P)) (bc0 R (bc1 C P))) ∧
    (∀ R P c, c < R → bc0 R (pAnd bd01 P) 0 c = P c c) ∧
    (∀ R P, PredEq (pAnd (bc0 R (pAnd bd01 P)) (bc0 R (pAnd bd01 (pNot P)))) pBot) ∧
    (∀ C P, PredEq (ba1 C P) (pNot (bc1 C (pNot P)))) ∧
    (∀ R P, PredEq (ba0 R P) (pNot (bc0 R (pNot P)))) := by
  obtain ⟨-, hfalse, -, -, -, hconst, hcomm, hdual⟩ := bounded_quantifiers
  refine ⟨fun C r c => (hfalse C _).2 fun _ _ => rfl, fun R r c => (hfalse R _).2 fun _ _ => rfl,
    fun C P Q r c => hconst C (P r) _, fun R P Q r c => hconst R (fun r' => P r' c) _,
    fun R C P r c => hcomm C R fun j i => P i j, fun R P c hc => ?_, fun R P r c => ?_,
    fun C P r c => hdual C (P r), fun R P r c => hdual R (fun r' => P r' c)⟩
  · apply Bool.eq_iff_iff.2
    simp only [bc0, pAnd, bd01, bexists_iff, Bool.and_eq_true, beq_iff_eq]
    exact ⟨fun ⟨_, _, rfl, h⟩ => h, fun h => ⟨c, hc, rfl, h⟩⟩
  · simp only [pAnd, bc0, pBot, pNot, bd01]
    cases h1 : bexists R (fun r' => (r' == c) && P r' c) <;>
      cases h2 : bexists R (fun r' => (r' == c) && !P r' c) <;> try rfl
    obtain ⟨a, -, ha⟩ := (bexists_iff _ _).1 h1
    obtain ⟨b, -, hb⟩ := (bexists_iff _ _).1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
    obtain ⟨rfl, ha⟩ := ha
    obtain ⟨rfl, hb⟩ := hb
    rw [ha] at hb; exact absurd hb (by decide)

/-! ### `PredicateAlgebra.v` -/

/-- `IntervalEquiv.v : in_interval_conj` `(0,1]`. -/
def inIntervalConj : Set ℝ := fun x => 0 < x ∧ x ≤ 1
/-- `IntervalEquiv.v : in_interval_alt` `(0,1]` as `¬ (x ≤ 0) ∧ x ≤ 1`. -/
def inIntervalAlt : Set ℝ := fun x => ¬ x ≤ 0 ∧ x ≤ 1

/-- The Boolean-algebra laws of `ℝ → Prop` (mathlib's `Set` lemmas).
  ORACLE: category-topos/PredicateAlgebra.v : inter_idempotent union_idempotent inter_full_r union_empty_r inter_empty_r union_full_r union_complement inter_complement inter_comm union_comm -/
theorem predicate_algebra (P Q : Set ℝ) :
    P ∩ P = P ∧ P ∪ P = P ∧ P ∩ Set.univ = P ∧ P ∪ ∅ = P ∧ P ∩ ∅ = ∅ ∧
    P ∪ Set.univ = Set.univ ∧ P ∪ Pᶜ = Set.univ ∧ P ∩ Pᶜ = ∅ ∧ P ∩ Q = Q ∩ P ∧
    P ∪ Q = Q ∪ P :=
  ⟨Set.inter_self P, Set.union_self P, Set.inter_univ P, Set.union_empty P, Set.inter_empty P,
    Set.union_univ P, Set.union_compl_self P, Set.inter_compl_self P, Set.inter_comm P Q,
    Set.union_comm P Q⟩

/-- The same laws at `(0,1]`, and the two definitions of `(0,1]` agree.
  ORACLE: category-topos/PredicateAlgebra.v : interval_inter_self interval_union_self interval_inter_full interval_union_complement interval_inter_complement interval_alt_inter_self interval_cross_inter -/
theorem interval_algebra :
    inIntervalConj ∩ inIntervalConj = inIntervalConj ∧
    inIntervalConj ∪ inIntervalConj = inIntervalConj ∧
    inIntervalConj ∩ Set.univ = inIntervalConj ∧
    inIntervalConj ∪ inIntervalConjᶜ = Set.univ ∧ inIntervalConj ∩ inIntervalConjᶜ = ∅ ∧
    inIntervalAlt ∩ inIntervalAlt = inIntervalAlt ∧
    inIntervalConj ∩ inIntervalAlt = inIntervalConj := by
  have heq : inIntervalConj = inIntervalAlt := by
    ext x; exact ⟨fun h => ⟨not_le.2 h.1, h.2⟩, fun h => ⟨not_le.1 h.1, h.2⟩⟩
  obtain ⟨h1, h2, h3, -, -, -, h7, h8, -⟩ := predicate_algebra inIntervalConj inIntervalConj
  refine ⟨h1, h2, h3, h7, h8, Set.inter_self _, ?_⟩
  rw [← heq, h1]

end TDLean.Category.CoqCover22
