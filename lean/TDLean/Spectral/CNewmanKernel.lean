/-
  TDLean.Spectral.CNewmanKernel

  ORACLE: spectral-theory/CNewmanKernel.v

  What the Rocq file proves. For Newman's kernel `K_R z = z⁻¹ + z · (R·R)⁻¹`:
  * `newman_kernel_on_circle`: `0 < R`, `normSq z = R·R` ⇒ `K_R z = 2 Re z / (R·R)` (real);
  * `Cmod_newman_kernel`: under the same hypotheses `‖K_R z‖ = 2 |Re z| / (R·R)`;
  * `newman_kernel_split`: the defining equation (reflexivity).

  mathlib identification. `newman_kernel` (literal transcription, `Cnorm2 = Complex.normSq`,
  `Cmod = ‖·‖`) equals the existing brick `TDLean.Newman.newmanKernel` (`z⁻¹ + z / R²`),
  `newman_kernel_eq`; the circle hypothesis `normSq z = R·R` is `‖z‖ = R` for `0 < R`
  (`normSq_eq_iff_norm_eq`). The `0 < R` statements are the brick's
  `newmanKernel_of_norm_eq`, `norm_newmanKernel` (re-used).

  Findings. The hypothesis `0 < R` is unnecessary: `normSq z = R²` alone forces
  `z⁻¹ = conj z / R²` (for `R = 0` it forces `z = 0`, and both sides vanish since
  `0⁻¹ = 0`). `newman_kernel_on_circle_all`, `Cmod_newman_kernel_all` prove both results
  for every real `R`. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Newman.Kernel
import Mathlib.Analysis.Complex.Basic

namespace TDLean.Spectral.CNewmanKernel

open Complex

/-- ORACLE: spectral-theory/CNewmanKernel.v : newman_kernel. Literal: `z⁻¹ + z · (R R)⁻¹`. -/
noncomputable def newman_kernel (R : ℝ) (z : ℂ) : ℂ := z⁻¹ + z * ((R * R)⁻¹ : ℝ)

/-- Bridge: the literal kernel is the brick `TDLean.Newman.newmanKernel`. Exact. -/
theorem newman_kernel_eq (R : ℝ) (z : ℂ) :
    newman_kernel R z = TDLean.Newman.newmanKernel R z := by
  simp only [newman_kernel, TDLean.Newman.newmanKernel, div_eq_mul_inv]
  push_cast; ring

/-- The Coq circle hypothesis `Cnorm2 z = R R` is `‖z‖ = R` when `0 < R`. -/
theorem normSq_eq_iff_norm_eq {R : ℝ} (hR : 0 < R) (z : ℂ) :
    Complex.normSq z = R * R ↔ ‖z‖ = R := by
  rw [← Complex.sq_norm, ← sq]
  exact ⟨fun h => (sq_eq_sq₀ (norm_nonneg _) hR.le).1 h, fun h => by rw [h]⟩

/-- ORACLE: spectral-theory/CNewmanKernel.v : newman_kernel_on_circle.
    For `0 < R` and `normSq z = R R`, `K_R z = 2 Re z / (R R)`, a real number. -/
theorem newman_kernel_on_circle (R : ℝ) (z : ℂ) (hR : 0 < R) (hz : Complex.normSq z = R * R) :
    newman_kernel R z = ((2 * z.re / (R * R) : ℝ) : ℂ) := by
  rw [newman_kernel_eq, TDLean.Newman.newmanKernel_of_norm_eq hR
    ((normSq_eq_iff_norm_eq hR z).1 hz), sq]

/-- ORACLE: spectral-theory/CNewmanKernel.v : Cmod_newman_kernel.
    For `0 < R` and `normSq z = R R`, `‖K_R z‖ = 2 |Re z| / (R R)`. -/
theorem Cmod_newman_kernel (R : ℝ) (z : ℂ) (hR : 0 < R) (hz : Complex.normSq z = R * R) :
    ‖newman_kernel R z‖ = 2 * |z.re| / (R * R) := by
  rw [newman_kernel_eq, TDLean.Newman.norm_newmanKernel hR
    ((normSq_eq_iff_norm_eq hR z).1 hz), sq]

/-- ORACLE: spectral-theory/CNewmanKernel.v : newman_kernel_split. The defining equation. -/
theorem newman_kernel_split (R : ℝ) (z : ℂ) :
    newman_kernel R z = z⁻¹ + z * ((R * R)⁻¹ : ℝ) := rfl

/-- Finding: `newman_kernel_on_circle` holds for every real `R` (no `0 < R`). -/
theorem newman_kernel_on_circle_all (R : ℝ) (z : ℂ) (hz : Complex.normSq z = R * R) :
    newman_kernel R z = ((2 * z.re / (R * R) : ℝ) : ℂ) := by
  have hinv : z⁻¹ = (starRingEnd ℂ) z * (((R * R)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.inv_def, hz]
  rw [newman_kernel, hinv]
  have : (starRingEnd ℂ) z * (((R * R)⁻¹ : ℝ) : ℂ) + z * (((R * R)⁻¹ : ℝ) : ℂ)
      = (z + (starRingEnd ℂ) z) * (((R * R)⁻¹ : ℝ) : ℂ) := by ring
  rw [this, Complex.add_conj]
  push_cast; ring

/-- Finding: `Cmod_newman_kernel` holds for every real `R` (no `0 < R`). -/
theorem Cmod_newman_kernel_all (R : ℝ) (z : ℂ) (hz : Complex.normSq z = R * R) :
    ‖newman_kernel R z‖ = 2 * |z.re| / (R * R) := by
  rw [newman_kernel_on_circle_all R z hz, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg (mul_self_nonneg R)]

end TDLean.Spectral.CNewmanKernel
