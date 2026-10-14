/-
  TDLean.Spectral.CDeriv2

  ORACLE: spectral-theory/CDeriv2.v

  WHAT IS PROVED. Both Rocq results, second derivatives of the two "atoms" of `gtermC`:
  * `Cpw_deriv2`: for a real base `c > 0`, `d/dw (ln c · c^w) = (ln c)² · c^w` (the second
    exponent-derivative of `c^w`);
  * `Cderiv_inv2`: for `z ≠ 0`, `d/dw (-(w·w)⁻¹) = -(-((z·z)(z·z))⁻¹ · (1·z + z·1))`, the
    unsimplified chain-rule output through `w ↦ w²`; it is `2/z³` (`Cderiv_inv2_clean`).

  MATHLIB IDENTIFICATIONS. `is_Cderiv ↔ HasDerivAt` (exact), `Cpw c w = (c : ℂ)^w` for
  `c > 0` (`CexpFull.Cpw_eq_cpow`), Rocq `ln c = Real.log c` for `c > 0`. The `cpow` form is
  `Cpw_deriv2_cpow`; mathlib's own second derivative of `w ↦ -w⁻²` is
  `Cderiv_inv2_clean` (via `hasDerivAt_inv`, `HasDerivAt.comp`).

  FINDINGS. Both true as stated. `Cpw_deriv2` holds for every real `c` with Rocq's
  convention `ln c = 0` for `c ≤ 0` (`Cpw_deriv2_all`); the hypothesis is only needed for
  the `cpow` reading.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPower
import TDLean.Spectral.CDeriv

namespace TDLean.Spectral.CDeriv2

open Complex TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals TDLean.Spectral.CPower

/-- `Cpw_deriv2` with no hypothesis on `c` (Rocq's `ln c = 0` for `c ≤ 0`). -/
theorem Cpw_deriv2_all (c : ℝ) (v : ℂ) :
    HasDerivAt (fun w => (ln c : ℂ) * Cpw c w) ((ln c : ℂ) * ((ln c : ℂ) * Cpw c v)) v :=
  (Cpw_deriv_all c v).const_mul _

/-- ORACLE: spectral-theory/CDeriv2.v : Cpw_deriv2.
    For `c > 0`: `d/dw (log c · c^w) = log c · (log c · c^v)` (Rocq's `Cpw`). -/
theorem Cpw_deriv2 (c : ℝ) (v : ℂ) (hc : 0 < c) :
    HasDerivAt (fun w => (Real.log c : ℂ) * Cpw c w)
      ((Real.log c : ℂ) * ((Real.log c : ℂ) * Cpw c v)) v := by
  rw [← ln_of_pos hc]; exact Cpw_deriv2_all c v

/-- mathlib form: `d/dw (log c · c^w) = (log c)² · c^v` for `c > 0`, mathlib's `cpow`. -/
theorem Cpw_deriv2_cpow (c : ℝ) (v : ℂ) (hc : 0 < c) :
    HasDerivAt (fun w : ℂ => (Real.log c : ℂ) * (c : ℂ) ^ w)
      ((Real.log c : ℂ) ^ 2 * (c : ℂ) ^ v) v := by
  have := (Cpw_deriv_cpow c v hc).const_mul (Real.log c : ℂ)
  convert this using 1; ring

/-- ORACLE: spectral-theory/CDeriv2.v : Cderiv_inv2.
    For `z ≠ 0`, the chain-rule derivative of `w ↦ -(w·w)⁻¹`. -/
theorem Cderiv_inv2 (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun w => -(w * w)⁻¹) (-(-((z * z) * (z * z))⁻¹ * (1 * z + z * 1))) z := by
  have hsq : HasDerivAt (fun w : ℂ => w * w) (1 * z + z * 1) z :=
    (hasDerivAt_id z).mul (hasDerivAt_id z)
  have hinv := CDeriv.Cderiv_inv (CDeriv.Cmul_ne0 hz hz)
  exact (CDeriv.Cderiv_comp (F := fun w => w⁻¹) (G := fun w => w * w) hinv hsq).neg

/-- The derivative in `Cderiv_inv2` is `2 / z³`. -/
theorem Cderiv_inv2_clean (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun w => -(w ^ 2)⁻¹) (2 / z ^ 3) z := by
  have h := Cderiv_inv2 z hz
  simp only [← sq] at h
  convert h using 1
  field_simp
  ring

end TDLean.Spectral.CDeriv2
