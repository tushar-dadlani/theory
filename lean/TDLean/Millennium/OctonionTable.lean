/-
  TDLean.Millennium.OctonionTable -- `OctonionMillennium.v`: its table is not the octonions, its
  Admitted non-associativity witness is false, and the genuine octonion table.

  ORACLE: millennium-problems/OctonionMillennium.v (oct_mul, oct_non_associative,
          genuine_non_assoc, OCTONION_MILLENNIUM)

  `oct_mul` (`:199`) squares every imaginary unit to `+e₀`, is commutative, and defines only the
  product of the first two points of each Fano line; the other 28 ordered pairs of distinct
  imaginary units fall through to `_ => e0` (so `e₁e₄ = e₀` although `{e₁, e₂, e₄}` is a line). It is
  a commutative unital magma, not the octonions.

  **`oct_non_associative` (`:298`, Admitted; banner "ZERO Admitted") is false**: both sides are
  `e₇` (the file's own comment at `:305` says "These happen to be equal"). So the file's context
  proves `False`. `genuine_non_assoc` is true, but only through the `e₀` fallback. The reading
  "non-associativity = P ≠ NP" is a naming device: no statement about P or NP is involved.

  **The genuine octonions, absent in Rocq** (`octMul`): signed products on the seven oriented
  lines `(1,2,4), (1,3,6), (1,5,7), (3,2,5), (2,6,7), (4,3,7), (4,6,5)`, `eᵢ² = −1`. Every
  imaginary unit squares to `−1` and distinct units anticommute (`octMul_basis_sq`,
  `octMul_anticomm`); `(e₁e₂)e₃ = −e₁(e₂e₃)` (`octMul_nonassoc`). The orientation matters: with the
  Rocq file's orientation of line 4, `(2,3,5)`, the same signed rule has zero divisors,
  `(e₁ + e₂)(e₃ + e₇) = 0` (`rocq_orientation_zero_divisor`), so it is not a division algebra.
  (Checked numerically before being stated: with line 4 as `(3,2,5)` the norm is multiplicative
  on 2000 random integer pairs; exactly 16 of the 2⁷ orientations of the seven lines give a
  composition algebra.)
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.Ring.Int
import TDLean.Core.ListDecide

namespace TDLean.Millennium.OctonionTable

/-! ## The Rocq table -/

/-- ORACLE: OctonionMillennium.v : oct_mul, verbatim on `Fin 8` (`eᵢ ↦ i`). -/
def octMulRocq : Fin 8 → Fin 8 → Fin 8
  | 0, x => x
  | x, 0 => x
  | 1, 2 => 4 | 2, 1 => 4
  | 1, 3 => 6 | 3, 1 => 6
  | 1, 5 => 7 | 5, 1 => 7
  | 2, 3 => 5 | 3, 2 => 5
  | 2, 6 => 7 | 6, 2 => 7
  | 4, 3 => 7 | 3, 4 => 7
  | 4, 6 => 5 | 6, 4 => 5
  | _, _ => 0

/-- ORACLE: OctonionMillennium.v : oct_non_associative -- Admitted there, and **false**:
  `(e₁e₂)e₃ = e₄e₃ = e₇ = e₁e₅ = e₁(e₂e₃)`. -/
theorem oct_non_associative_false :
    octMulRocq (octMulRocq 1 2) 3 = octMulRocq 1 (octMulRocq 2 3) := rfl

/-- ORACLE: OctonionMillennium.v : genuine_non_assoc -- confirmed, via the `e₀` fallback. -/
theorem genuine_non_assoc : octMulRocq (octMulRocq 1 4) 2 ≠ octMulRocq 1 (octMulRocq 4 2) := by
  decide

/-- The Rocq table is commutative (octonions anticommute) and squares units to `+e₀`. -/
theorem octMulRocq_comm (a b : Fin 8) : octMulRocq a b = octMulRocq b a := by
  revert a b; decide

/-- `e₁e₄ = e₀` although `{e₁, e₂, e₄}` is a line: 28 ordered pairs are undefined. -/
theorem octMulRocq_e1e4 : octMulRocq 1 4 = 0 := rfl

/-! ## Signed tables from oriented Fano lines -/

/-- The signed product of basis units `eᵢeⱼ = s·e_k` for a list of oriented lines. -/
def basisMul (lines : List (Fin 8 × Fin 8 × Fin 8)) (i j : Fin 8) : ℤ × Fin 8 :=
  if i = 0 then (1, j)
  else if j = 0 then (1, i)
  else if i = j then (-1, 0)
  else
    match lines.find? (fun l => (l.1 = i ∧ l.2.1 = j) ∨ (l.2.1 = i ∧ l.2.2 = j) ∨
        (l.2.2 = i ∧ l.1 = j)) with
    | some (a, b, c) => (1, if a ≠ i ∧ a ≠ j then a else if b ≠ i ∧ b ≠ j then b else c)
    | none =>
      match lines.find? (fun l => (l.1 = j ∧ l.2.1 = i) ∨ (l.2.1 = j ∧ l.2.2 = i) ∨
          (l.2.2 = j ∧ l.1 = i)) with
      | some (a, b, c) => (-1, if a ≠ i ∧ a ≠ j then a else if b ≠ i ∧ b ≠ j then b else c)
      | none => (0, 0)

/-- The product of two vectors `Fin 8 → ℤ` from a signed basis table. -/
def vmul (m : Fin 8 → Fin 8 → ℤ × Fin 8) (x y : Fin 8 → ℤ) : Fin 8 → ℤ := fun k =>
  ((List.finRange 8).flatMap fun i => (List.finRange 8).map fun j => (i, j)).foldl
    (fun acc ij => if (m ij.1 ij.2).2 = k then acc + (m ij.1 ij.2).1 * x ij.1 * y ij.2 else acc) 0

/-- The basis vector `eᵢ`. -/
def e (i : Fin 8) : Fin 8 → ℤ := fun k => if k = i then 1 else 0

/-- Octonion lines (a standard orientation). -/
def octLines : List (Fin 8 × Fin 8 × Fin 8) :=
  [(1, 2, 4), (1, 3, 6), (1, 5, 7), (3, 2, 5), (2, 6, 7), (4, 3, 7), (4, 6, 5)]

/-- The Rocq file's orientation (line 4 as `(2, 3, 5)`). -/
def rocqLines : List (Fin 8 × Fin 8 × Fin 8) :=
  [(1, 2, 4), (1, 3, 6), (1, 5, 7), (2, 3, 5), (2, 6, 7), (4, 3, 7), (4, 6, 5)]

/-- The octonion product. -/
def octMul : (Fin 8 → ℤ) → (Fin 8 → ℤ) → Fin 8 → ℤ := vmul (basisMul octLines)

section
-- choice-free `decide` (TDLean.Core.ListDecide, LEDGER §2): `∀ i : Fin 8` through
-- `List.finRange`, and equality of vectors `Fin 8 → ℤ` coordinatewise (the default
-- `DecidableEq` on functions goes through `Fintype`, which uses choice)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

private instance (priority := high) decEqVec : DecidableEq (Fin 8 → ℤ) := fun f g =>
  @decidable_of_iff _ _ ⟨funext, fun h _ => h ▸ rfl⟩
    (TDLean.Core.ListDecide.decForall (fun k => f k = g k))

/-- Every imaginary unit squares to `−1`. -/
theorem octMul_basis_sq : ∀ i : Fin 8, i ≠ 0 → octMul (e i) (e i) = -e 0 := by decide +kernel

/-- Distinct imaginary units anticommute. -/
theorem octMul_anticomm :
    ∀ i j : Fin 8, i ≠ 0 → j ≠ 0 → i ≠ j → octMul (e i) (e j) = -octMul (e j) (e i) := by
  decide +kernel

/-- **Absent in Rocq**: the octonions are not associative, `(e₁e₂)e₃ = −e₁(e₂e₃)`. -/
theorem octMul_nonassoc :
    octMul (octMul (e 1) (e 2)) (e 3) = -octMul (e 1) (octMul (e 2) (e 3)) ∧
      octMul (octMul (e 1) (e 2)) (e 3) ≠ 0 := by decide +kernel

/-- With the Rocq file's orientation the signed rule has zero divisors: `(e₁ + e₂)(e₃ + e₇) = 0`,
  so it is not a composition (division) algebra. -/
theorem rocq_orientation_zero_divisor :
    vmul (basisMul rocqLines) (e 1 + e 2) (e 3 + e 7) = 0 ∧ e 1 + e 2 ≠ 0 ∧ e 3 + e 7 ≠ 0 := by
  decide +kernel

/-- With the octonion orientation the same pair does not vanish. -/
theorem octMul_no_zero_divisor_witness : octMul (e 1 + e 2) (e 3 + e 7) ≠ 0 := by decide +kernel

end

end TDLean.Millennium.OctonionTable
