import TDLean.Millennium.BSDRank
import TDLean.Millennium.BSD
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Bridge: `y² = x³ − x` has rank `0` over `ℚ`

The choice-free `CF.curve_points` (integer projective points of `Y²Z = X³ − XZ²`) gives, for
mathlib's curve `E32 : y² = x³ − x` over `ℚ` (Cremona 32a2, conductor 32):

* `E32_affine`: every affine rational point is `(0, 0)`, `(1, 0)` or `(−1, 0)`;
* `E32_two_torsion`: `P + P = 0` for every rational point;
* **`E32_rank`**: `Module.rank ℤ E32(ℚ) = 0`, the rank half of BSD for this curve.

Classical tier (mathlib's `ℚ` and point group).
-/

namespace TDLean.Millennium.BSD

open WeierstrassCurve WeierstrassCurve.Affine

/-- `y² = x³ − x` over `ℚ`. -/
def E32 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

theorem E32_affine {x y : ℚ} (h : E32.toAffine.Equation x y) :
    y = 0 ∧ (x = 0 ∨ x = 1 ∨ x = -1) := by
  rw [Affine.equation_iff] at h
  simp only [E32] at h
  have hy2 : y ^ 2 = x ^ 3 - x := by linear_combination h
  set X : ℤ := x.num * y.den
  set Y : ℤ := y.num * x.den
  set Z : ℤ := x.den * y.den
  have hZ0 : (Z : ℚ) ≠ 0 := by simp [Z]
  have hZ : Z ≠ 0 := by exact_mod_cast hZ0
  have hX : (X : ℚ) = x * Z := by
    simp only [X, Z]; push_cast; rw [← Rat.mul_den_eq_num x]; ring
  have hY : (Y : ℚ) = y * Z := by
    simp only [Y, Z]; push_cast; rw [← Rat.mul_den_eq_num y]; ring
  have heq : Y ^ 2 * Z = X ^ 3 - X * Z ^ 2 := by
    have : ((Y ^ 2 * Z : ℤ) : ℚ) = ((X ^ 3 - X * Z ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hX, hY]; linear_combination (Z : ℚ) ^ 3 * hy2
    exact_mod_cast this
  obtain ⟨hY0, hXc⟩ := CF.curve_points hZ heq
  have hxZ : x = X / Z := by rw [hX]; field_simp
  refine ⟨?_, ?_⟩
  · have : (Y : ℚ) = 0 := by rw [hY0]; simp
    rw [hY] at this
    exact (mul_eq_zero.mp this).resolve_right hZ0
  · rcases hXc with h0 | h0 | h0
    · left; rw [hxZ, h0]; simp
    · right; left; rw [hxZ, h0]; field_simp
    · right; right; rw [hxZ, h0]; push_cast; field_simp

/-- Every rational point of `y² = x³ − x` is `2`-torsion. -/
theorem E32_two_torsion (P : E32.toAffine.Point) : P + P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hy := (E32_affine h.1).1
    have hneg : -(Point.some x y h) = Point.some x y h := by
      rw [Point.neg_some]
      congr 1
      simp [Affine.negY, E32, hy]
    calc Point.some x y h + Point.some x y h = Point.some x y h + -(Point.some x y h) := by
          rw [hneg]
      _ = 0 := add_neg_cancel _

/-- **`y² = x³ − x` has rank `0` over `ℚ`.** -/
theorem E32_rank : Module.rank ℤ E32.toAffine.Point = 0 :=
  rank_eq_zero_iff.mpr fun P => ⟨2, by decide, by rw [two_smul]; exact E32_two_torsion P⟩

end TDLean.Millennium.BSD
