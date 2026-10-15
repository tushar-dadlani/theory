import TDLean.Core.ArithmeticCore

/-!
# Division with remainder for positive collections — certificates

Extends `ArithmeticCore` (whose LIMITS list "division with remainder" as not proved). Imports
no mathlib; every declaration is axiom-free (tier L0), guarded in `TDLean/Audit/CoreWave2.lean`.

DESIGN. Collections are positive (there is no empty collection), so neither a zero quotient nor
a zero remainder can be a `Collection`. A division of `A` by `D` is therefore one of three
certificates, each pure structure:

* `under`: `A` is smaller than `D`, witnessed by a removal of `A` from `D`
  (quotient 0, remainder `A`);
* `exact Q`: a matching `A ≅ Q × D` (remainder 0);
* `withRem Q R`: a matching `A ≅ (Q × D) ⊕ R`, together with a removal of `R` from `D`, which is
  the structural form of `R < D`.

No counting enters the definition: "the remainder is smaller than the divisor" is a removal
certificate, as subtraction is in the core. `quotCount` and `remCount` are bookkeeping. That
every certificate computes `Nat`'s `/` and `%` (so quotient and remainder are unique), and that a
certificate exists for every `A` and `D`, is `TDLean.Core.Division` (mathlib bridge, tier L1).

EXAMPLE. The core's thirteen points, already split as `3 ⊕ (2 × 5)`, give `13 = 2 · 5 + 3`
with `3 < 5` witnessed by `5 ≅ 3 ⊕ 2`.
-/

namespace TDLean.Core.DivisionCore

open TDLean.Core.ArithmeticCore

/-- A division of `A` by `D`: quotient and remainder as structure (see the module header). -/
inductive Division (A D : Collection) : Type where
  /-- `A` is smaller than `D`: quotient 0, remainder `A`. -/
  | under (lt : Removal D A)
  /-- `A ≅ Q × D`: remainder 0. -/
  | exact (Q : Collection) (m : Matching A.Point (Collection.grid Q D).Point)
  /-- `A ≅ (Q × D) ⊕ R` with `R` smaller than `D`. -/
  | withRem (Q R : Collection) (m : Matching A.Point (Collection.join (Collection.grid Q D) R).Point)
      (lt : Removal D R)

variable {A D : Collection}

/-- Numerical bookkeeping: the size of the quotient. -/
def Division.quotCount : Division A D → Nat
  | .under _ => 0
  | .exact Q _ => Q.count
  | .withRem Q _ _ _ => Q.count

/-- Numerical bookkeeping: the size of the remainder. -/
def Division.remCount : Division A D → Nat
  | .under _ => A.count
  | .exact _ _ => 0
  | .withRem _ R _ _ => R.count

/-- `5 ≅ 3 ⊕ 2`: the first three points, then the last two. -/
def split5Forward (i : Fin 5) : Sum (Fin 3) (Fin 2) :=
  if h : i.val < 3 then
    .inl ⟨i.val, h⟩
  else
    .inr ⟨i.val - 3, (show ∀ j : Fin 5, j.val - 3 < 2 from by decide) i⟩

def split5Backward : Sum (Fin 3) (Fin 2) → Fin 5
  | .inl i => ⟨i.val, (show ∀ j : Fin 3, j.val < 5 from by decide) i⟩
  | .inr j => ⟨3 + j.val, (show ∀ j : Fin 2, 3 + j.val < 5 from by decide) j⟩

/-- Both inverse laws are kernel-checked by finite computation. -/
def fiveSplit : Matching five.Point (Sum three.Point two.Point) where
  forward := split5Forward
  backward := split5Backward
  backward_forward :=
    (show ∀ i : Fin 5, split5Backward (split5Forward i) = i from by decide)
  forward_backward := by
    intro b
    cases b with
    | inl i =>
      exact (show ∀ j : Fin 3, split5Forward (split5Backward (.inl j)) = .inl j from by decide) i
    | inr j =>
      exact (show ∀ k : Fin 2, split5Forward (split5Backward (.inr k)) = .inr k from by decide) j

/-- `3 < 5`, structurally: removing three points from five leaves two. -/
def threeUnderFive : Removal five three where
  remainder := two
  split := fiveSplit

/-- `13 = 2 · 5 + 3`: the core's split of thirteen, reordered as `(2 × 5) ⊕ 3`. -/
def thirteenDivFive : Division thirteen five :=
  .withRem two three (thirteenSplit.trans (joinSwap three (.grid two five))) threeUnderFive

theorem thirteen_div_five :
    thirteenDivFive.quotCount = 2 ∧ thirteenDivFive.remCount = 3 := ⟨rfl, rfl⟩

/-- `3 ÷ 5`: quotient 0, remainder 3, by the same removal. -/
def threeDivFive : Division three five := .under threeUnderFive

theorem three_div_five : threeDivFive.quotCount = 0 ∧ threeDivFive.remCount = 3 := ⟨rfl, rfl⟩

/-- `10 ÷ 5`: exact, the core's remainder `2 × 5` is already a grid over `five`. -/
def tenDivFive : Division (.grid two five) five := .exact two (Matching.refl _)

theorem ten_div_five : tenDivFive.quotCount = 2 ∧ tenDivFive.remCount = 0 := ⟨rfl, rfl⟩

end TDLean.Core.DivisionCore
