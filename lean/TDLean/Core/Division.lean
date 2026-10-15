/-
  TDLean.Core.Division -- division with remainder for positive collections: existence,
  uniqueness, and agreement with `Nat`.

  `DivisionCore` defines the certificates (`under`, `exact`, `withRem`) and checks `13 ÷ 5` at L0.
  Here, at tier L1 (through `Fintype.card`, `Bridge`):

  * `Division.spec`: EVERY certificate computes `Nat` division -- its quotient count is
    `A.count / D.count` and its remainder count is `A.count % D.count`. So quotient and remainder
    are unique (`Division.unique`): any two certificates for `A ÷ D` agree in both, whatever
    matchings they use, and they have the same shape (`Division.shape_eq`).
  * `divide A D`: a certificate exists for every `A` and `D`, and it is COMPUTABLE: the matchings
    are built from mathlib's computable `finSumFinEquiv` / `finProdFinEquiv` enumerating the points
    (`pointEquivFin`), so `divide` is a division algorithm returning structure, not a proof of
    existence. The quotient and remainder collections it returns are lines.

  Which shape occurs is decided by the numbers: `under` iff `A.count < D.count`, `exact` iff
  `D.count ∣ A.count` (and `D.count ≤ A.count`), `withRem` otherwise (`Division.shape_eq`).
-/
import TDLean.Core.Bridge
import TDLean.Core.DivisionCore
import Mathlib.Logic.Equiv.Fin.Basic

namespace TDLean.Core.Division

open TDLean.Core.ArithmeticCore TDLean.Core.DivisionCore TDLean.Core.Bridge

/-! ## Enumerating points -/

/-- A computable enumeration of the points of any collection. -/
def pointEquivFin : (A : Collection) → A.Point ≃ Fin A.count
  | .line _ => Equiv.refl _
  | .join A B => (Equiv.sumCongr (pointEquivFin A) (pointEquivFin B)).trans finSumFinEquiv
  | .grid A B => (Equiv.prodCongr (pointEquivFin A) (pointEquivFin B)).trans finProdFinEquiv

/-- A computable matching between collections of equal count. -/
def matchOfCount {A B : Collection} (h : A.count = B.count) : Matching A.Point B.Point :=
  (matchingEquiv _ _).symm ((pointEquivFin A).trans ((finCongr h).trans (pointEquivFin B).symm))

/-- A computable removal of `B` from `A` when `B` is strictly smaller. -/
def removalOfLt {A B : Collection} (h : B.count < A.count) : Removal A B where
  remainder := .line (A.count - B.count - 1)
  split := matchOfCount (B := .join B (.line (A.count - B.count - 1)))
    (by simp only [Collection.count]; omega)

/-! ## Every certificate is `Nat` division -/

theorem _root_.TDLean.Core.DivisionCore.Division.count_eq {A D : Collection} :
    (c : Division A D) → A.count = c.quotCount * D.count + c.remCount ∧ c.remCount < D.count
  | .under lt => by
    have := removal_count_eq lt; have := count_pos lt.remainder
    simp only [Division.quotCount, Division.remCount]; omega
  | .exact Q m => by
    have h := count_eq_of_matching m
    simp only [Collection.count] at h
    simp only [Division.quotCount, Division.remCount]
    exact ⟨by omega, count_pos D⟩
  | .withRem Q R m lt => by
    have h := count_eq_of_matching m
    have := removal_count_eq lt; have := count_pos lt.remainder
    simp only [Collection.count] at h
    simp only [Division.quotCount, Division.remCount]; omega

/-- **Every division certificate computes `Nat`'s quotient and remainder.** -/
theorem _root_.TDLean.Core.DivisionCore.Division.spec {A D : Collection} (c : Division A D) :
    c.quotCount = A.count / D.count ∧ c.remCount = A.count % D.count := by
  obtain ⟨h, hlt⟩ := c.count_eq
  have := (Nat.div_mod_unique (count_pos D)).2
    (⟨by rw [h, Nat.mul_comm, Nat.add_comm], hlt⟩ :
      c.remCount + D.count * c.quotCount = A.count ∧ c.remCount < D.count)
  exact ⟨this.1.symm, this.2.symm⟩

/-- Quotient and remainder do not depend on the certificate. -/
theorem _root_.TDLean.Core.DivisionCore.Division.unique {A D : Collection} (c₁ c₂ : Division A D) :
    c₁.quotCount = c₂.quotCount ∧ c₁.remCount = c₂.remCount := by
  rw [c₁.spec.1, c₂.spec.1, c₁.spec.2, c₂.spec.2]; exact ⟨rfl, rfl⟩

/-- The shape of a certificate, as a tag. -/
def _root_.TDLean.Core.DivisionCore.Division.shape {A D : Collection} : Division A D → Fin 3
  | .under _ => 0
  | .exact _ _ => 1
  | .withRem _ _ _ _ => 2

/-- The shape is determined by the counts, so all certificates for `A ÷ D` share it. -/
theorem _root_.TDLean.Core.DivisionCore.Division.shape_eq {A D : Collection} (c : Division A D) :
    c.shape = if A.count < D.count then 0 else if A.count % D.count = 0 then 1 else 2 := by
  have hs := c.spec
  have hD := count_pos D
  cases c with
  | under lt =>
    have := removal_count_eq lt; have := count_pos lt.remainder
    simp only [Division.shape]; rw [if_pos (by omega)]
  | exact Q m =>
    simp only [Division.quotCount, Division.remCount] at hs
    have hQ := count_pos Q
    have hA : D.count ≤ A.count := by
      have := Nat.div_mul_le_self A.count D.count
      have := (Nat.le_div_iff_mul_le hD).1 (by omega : 1 ≤ A.count / D.count); omega
    simp only [Division.shape]; rw [if_neg (by omega), if_pos hs.2.symm]
  | withRem Q R m lt =>
    simp only [Division.quotCount, Division.remCount] at hs
    have hQ := count_pos Q; have hR := count_pos R
    have hA : D.count ≤ A.count := by
      have := (Nat.le_div_iff_mul_le hD).1 (by omega : 1 ≤ A.count / D.count); omega
    simp only [Division.shape]; rw [if_neg (by omega), if_neg (by omega)]

/-! ## A division algorithm -/

/-- **Division with remainder**, computably, for every `A` and `D`: the quotient and remainder
  are returned as lines, with explicit matchings. -/
def divide (A D : Collection) : Division A D :=
  if hlt : A.count < D.count then
    .under (removalOfLt hlt)
  else if hr : A.count % D.count = 0 then
    .exact (.line (A.count / D.count - 1)) (matchOfCount (by
      have hD := count_pos D
      have := Nat.div_add_mod A.count D.count
      have hq : 1 ≤ A.count / D.count := (Nat.le_div_iff_mul_le hD).2 (by omega)
      simp only [Collection.count]
      rw [Nat.sub_add_cancel hq]; rw [hr] at this; rw [Nat.mul_comm]; omega))
  else
    .withRem (.line (A.count / D.count - 1)) (.line (A.count % D.count - 1)) (matchOfCount (by
      have hD := count_pos D
      have := Nat.div_add_mod A.count D.count
      have hq : 1 ≤ A.count / D.count := (Nat.le_div_iff_mul_le hD).2 (by omega)
      simp only [Collection.count]
      rw [Nat.sub_add_cancel hq, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr), Nat.mul_comm]; omega))
      (removalOfLt (by
        simp only [Collection.count]; have := Nat.mod_lt A.count (count_pos D); omega))

theorem divide_spec (A D : Collection) :
    (divide A D).quotCount = A.count / D.count ∧ (divide A D).remCount = A.count % D.count :=
  (divide A D).spec

/-- The algorithm, run in the kernel: `13 = 2 · 5 + 3`. -/
theorem divide_thirteen_five :
    (divide thirteen five).quotCount = 2 ∧ (divide thirteen five).remCount = 3 := by decide

/-- The L0 certificate for `13 ÷ 5` and the computed one agree, as they must. -/
theorem thirteen_div_five_agrees :
    thirteenDivFive.quotCount = (divide thirteen five).quotCount ∧
      thirteenDivFive.remCount = (divide thirteen five).remCount :=
  Division.unique _ _

end TDLean.Core.Division
