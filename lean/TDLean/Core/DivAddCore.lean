import TDLean.Core.DivisionCore

/-!
# Division and addition: division as repeated subtraction, without grids

The core has three structural operations: `join` (addition), `grid` (multiplication) and removal
certificates (subtraction). This module builds a **division-and-addition** view in which `grid`
is not used at all: division of `A` by `D` is `A ≅ D ⊕ D ⊕ ⋯ ⊕ D ⊕ R`, `q + 1` joined copies of `D`
and a remainder `R` smaller than `D` (a removal of `R` from `D`), as in `DivisionCore`, only with
the quotient carried by a chain of joins instead of a grid `Q × D`.

* `copies D q`: `q + 1` joined copies of `D` (collections are positive, so there is at least one).
* `SubDiv A D`: the three certificate shapes `under` (quotient 0), `exact q` (`A ≅ copies D q`)
  and `withRem q R` (`A ≅ copies D q ⊕ R`, `R < D` as a removal).
* `IsPrimeDA A`: at least two points, and no matching onto two or more copies of a collection with
  at least two points. Multiplication enters only as "how many copies".
* Examples: `13 = 5 + 5 + 3`, `10 = 5 + 5`, `3 ÷ 5`, all kernel-checked.

Imports no mathlib; every declaration is axiom-free (tier L0), guarded in
`TDLean/Audit/CoreWave6.lean`. Agreement with the grid view, with `Nat` division and with
`IsPrimeCollection` is `TDLean.Core.DivAdd` (tier L1).
-/

namespace TDLean.Core.DivAddCore

open TDLean.Core.ArithmeticCore TDLean.Core.DivisionCore

/-- `q + 1` joined copies of `D`: `D ⊕ D ⊕ ⋯ ⊕ D`. -/
def copies (D : Collection) : Nat → Collection
  | 0 => D
  | q + 1 => .join (copies D q) D

theorem count_copies (D : Collection) : ∀ q, (copies D q).count = (q + 1) * D.count
  | 0 => (Nat.one_mul _).symm
  | q + 1 => by
    show (copies D q).count + D.count = (q + 1 + 1) * D.count
    rw [count_copies D q, Nat.succ_mul (q + 1)]

/-- A division of `A` by `D` by repeated subtraction: quotient as a chain of joined copies. -/
inductive SubDiv (A D : Collection) : Type where
  /-- `A` is smaller than `D`: quotient 0, remainder `A`. -/
  | under (lt : Removal D A)
  /-- `A ≅ D ⊕ ⋯ ⊕ D` (`q + 1` copies): remainder 0. -/
  | exact (q : Nat) (m : Matching A.Point (copies D q).Point)
  /-- `A ≅ (D ⊕ ⋯ ⊕ D) ⊕ R` with `R` smaller than `D`. -/
  | withRem (q : Nat) (R : Collection) (m : Matching A.Point (Collection.join (copies D q) R).Point)
      (lt : Removal D R)

variable {A D : Collection}

/-- Numerical bookkeeping: the number of copies. -/
def SubDiv.quotCount : SubDiv A D → Nat
  | .under _ => 0
  | .exact q _ => q + 1
  | .withRem q _ _ _ => q + 1

/-- Numerical bookkeeping: the size of the remainder. -/
def SubDiv.remCount : SubDiv A D → Nat
  | .under _ => A.count
  | .exact _ _ => 0
  | .withRem _ R _ _ => R.count

/-- **Primes in the division-and-addition view**: at least two points, and not two or more
  copies of a collection with at least two points. -/
def IsPrimeDA (A : Collection) : Prop :=
  2 ≤ A.count ∧ ∀ (D : Collection) (q : Nat), 2 ≤ D.count →
    Matching A.Point (copies D (q + 1)).Point → False

/-! ## Examples, checked in the kernel -/

/-- `13 ≅ (5 ⊕ 5) ⊕ 3`: points `0–4`, `5–9`, then `10–12`. -/
def split13Fwd (i : Fin 13) : Sum (Sum (Fin 5) (Fin 5)) (Fin 3) :=
  if h : i.val < 5 then .inl (.inl ⟨i.val, h⟩)
  else if h' : i.val < 10 then
    .inl (.inr ⟨i.val - 5, (show ∀ j : Fin 13, ¬ j.val < 5 → j.val < 10 → j.val - 5 < 5 from by decide) i h h'⟩)
  else .inr ⟨i.val - 10, (show ∀ j : Fin 13, j.val - 10 < 3 from by decide) i⟩

def split13Bwd : Sum (Sum (Fin 5) (Fin 5)) (Fin 3) → Fin 13
  | .inl (.inl i) => ⟨i.val, (show ∀ j : Fin 5, j.val < 13 from by decide) i⟩
  | .inl (.inr i) => ⟨i.val + 5, (show ∀ j : Fin 5, j.val + 5 < 13 from by decide) i⟩
  | .inr i => ⟨i.val + 10, (show ∀ j : Fin 3, j.val + 10 < 13 from by decide) i⟩

def thirteenCopies :
    Matching thirteen.Point (Collection.join (copies five 1) three).Point where
  forward := split13Fwd
  backward := split13Bwd
  backward_forward := (show ∀ i : Fin 13, split13Bwd (split13Fwd i) = i from by decide)
  forward_backward := by
    intro b
    cases b with
    | inl x =>
      cases x with
      | inl i => exact (show ∀ j : Fin 5, split13Fwd (split13Bwd (.inl (.inl j))) = .inl (.inl j) from by decide) i
      | inr i => exact (show ∀ j : Fin 5, split13Fwd (split13Bwd (.inl (.inr j))) = .inl (.inr j) from by decide) i
    | inr i => exact (show ∀ j : Fin 3, split13Fwd (split13Bwd (.inr j)) = .inr j from by decide) i

/-- **`13 = 5 + 5 + 3`**, with `3 < 5` the core's removal `5 ≅ 3 ⊕ 2`. -/
def thirteenSubFive : SubDiv thirteen five := .withRem 1 three thirteenCopies threeUnderFive

theorem thirteen_sub_five : thirteenSubFive.quotCount = 2 ∧ thirteenSubFive.remCount = 3 := ⟨rfl, rfl⟩

/-- **`10 = 5 + 5`.** -/
def tenSubFive : SubDiv (Collection.join five five) five := .exact 1 (Matching.refl _)

theorem ten_sub_five : tenSubFive.quotCount = 2 ∧ tenSubFive.remCount = 0 := ⟨rfl, rfl⟩

/-- **`3 ÷ 5`**: quotient 0. -/
def threeSubFive : SubDiv three five := .under threeUnderFive

theorem three_sub_five : threeSubFive.quotCount = 0 ∧ threeSubFive.remCount = 3 := ⟨rfl, rfl⟩

end TDLean.Core.DivAddCore
