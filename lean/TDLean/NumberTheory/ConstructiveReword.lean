/-
  TDLean.NumberTheory.ConstructiveReword -- constructive counterparts (step 2 of
  `docs/constructive/README.md`) of `NumberTheory.CoqCover2.QInt.q_union_complement` and
  `NumberTheory.CoqCover3.NatInterval.nat_pred_algebra`, whose statements contain
  `P ∪ Pᶜ = univ` (excluded middle on an arbitrary set or predicate).

  Both hold for decidable `P` (`..._dec`), and both universal statements imply excluded middle
  (`..._implies_em`).
-/
import TDLean.NumberTheory.CoqCover2
import TDLean.NumberTheory.CoqCover3

set_option linter.unusedDecidableInType false

namespace TDLean.NumberTheory.ConstructiveReword

/-- Counterpart of `QInt.q_union_complement` (dec-hyp). -/
theorem q_union_complement_dec (P : Set ℚ) [DecidablePred (· ∈ P)] : P ∪ Pᶜ = Set.univ :=
  Set.ext fun q => ⟨fun _ => trivial, fun _ => if h : q ∈ P then Or.inl h else Or.inr h⟩

/-- **The hypothesis is necessary**: `q_union_complement` for all sets gives excluded middle. -/
theorem q_union_complement_implies_em (H : ∀ P : Set ℚ, P ∪ Pᶜ = Set.univ) (q : ℚ)
    (R : Prop) : R ∨ ¬ R := by
  have h : q ∈ ({_x | R} ∪ {_x | R}ᶜ : Set ℚ) := (H {_x | R}) ▸ trivial
  exact h

open TDLean.NumberTheory.CoqCover3.NatInterval

/-- Counterpart of `NatInterval.nat_pred_algebra` (dec-hyp: `P` decidable). -/
theorem nat_pred_algebra_dec (P Q : ℕ → Prop) [DecidablePred P] :
    predInter P P = P ∧ predUnion P P = P ∧ predInter P predFull = P ∧
    predUnion P predEmpty = P ∧ predInter P predEmpty = predEmpty ∧
    predUnion P predFull = predFull ∧ predUnion P (predCompl P) = predFull ∧
    predInter P (predCompl P) = predEmpty ∧ predInter P Q = predInter Q P ∧
    predUnion P Q = predUnion Q P :=
  ⟨funext fun _ => propext ⟨fun h => And.left h, fun h => And.intro h h⟩,
    funext fun _ => propext ⟨fun h => Or.elim h id id, fun h => Or.inl h⟩,
    funext fun _ => propext ⟨fun h => And.left h, fun h => And.intro h trivial⟩,
    funext fun _ => propext ⟨fun h => Or.elim h id False.elim, fun h => Or.inl h⟩,
    funext fun _ => propext ⟨fun h => And.right h, fun h => False.elim h⟩,
    funext fun _ => propext ⟨fun _ => trivial, fun _ => Or.inr trivial⟩,
    funext fun n => propext ⟨fun _ => trivial, fun _ =>
      if h : P n then Or.inl h else Or.inr h⟩,
    funext fun _ => propext ⟨fun h => (And.right h) (And.left h), fun h => False.elim h⟩,
    funext fun _ => propext ⟨fun h => And.intro (And.right h) (And.left h),
      fun h => And.intro (And.right h) (And.left h)⟩,
    funext fun _ => propext ⟨fun h => Or.symm h, fun h => Or.symm h⟩⟩

/-- **The hypothesis is necessary**: the complement law for all predicates on `ℕ` gives
  excluded middle. -/
theorem nat_pred_algebra_implies_em (H : ∀ P : ℕ → Prop, predUnion P (predCompl P) = predFull)
    (R : Prop) : R ∨ ¬ R := by
  have h : predUnion (fun _ => R) (predCompl fun _ => R) 0 := (H fun _ => R) ▸ trivial
  exact h

end TDLean.NumberTheory.ConstructiveReword
