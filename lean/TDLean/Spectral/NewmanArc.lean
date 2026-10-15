/-
  TDLean.Spectral.NewmanArc

  ORACLE: spectral-theory/NewmanArc.v

  WHAT IS PROVED. The single Rocq result `right_arc_bound`: for `f` continuous with
  `‖f‖ ≤ B`, `Re z > 0`, `T ≥ 0`, `R > 0` and `normSq z = R·R`, Newman's integrand on the right
  semicircle satisfies
    `‖(g(z) − g_T(z)) · (e^{zT} · K_R(z))‖ ≤ 4B/R²`,
  `g = LaplaceFull.gfull f`, `g_T = LaplaceFull.LT f · T`, `K_R = CNewmanKernel.newman_kernel R`.
  Route (Rocq's): `gfull_tail` × `Cmod_cexpzt` × `Cmod_newman_kernel`; every `z` cancels.

  TRANSCRIPTION. `Cmod` is `‖·‖`, `Cnorm2` is `Complex.normSq`, `Cmul`/`Cminus` are `*`/`−`,
  `cexpzt z T = exp (z T)`. The witnesses `Hfc` (`Ccont f`) and `Hz` of `gfull` become plain
  hypotheses (Lean's `gfull` is the integral over `(0, ∞)`, `LaplaceFull.gfull_cv`).

  NEWMAN IDENTIFICATIONS (beyond Rocq).
  * `right_arc_bound_sharp`: the sharp constant `2B/R²` — this is the repository's
    `TDLean.Newman.norm_newman_integrand_right`, applied to `G = g − g_T` with the sharp tail
    `LaplaceFull.gfull_tail_sharp`.
  * `right_semicircle_bound`: integrated over the right semicircle (`TDLean.Newman.rightSemi`,
    via `norm_rightSemi_le`, a.e. on the arc since `Re z = 0` at the endpoints),
    `‖∫_{right half of |z| = R}‖ ≤ 2πB/R`: the `O(B/R)` contribution the Rocq header names.
    It enters `TDLean.Newman.newman_inequality`, hence `newman_tauberian`.

  FINDINGS. True, not vacuous. The constant `4` is twice the sharp `2` (Re/Im artifact of
  `gfull_tail`'s factor `2`). `0 < R` is used only through `Cmod_newman_kernel` (which holds
  for every real `R`, `CNewmanKernel.Cmod_newman_kernel_all`). Axioms: `[propext,
  Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.LaplaceFull
import TDLean.Spectral.CNewmanKernel
import TDLean.Spectral.CExpKernel
import TDLean.Newman.Tauberian

namespace TDLean.Spectral.NewmanArc

open Complex Real TDLean.Spectral.CExpKernel TDLean.Spectral.LaplaceFull
  TDLean.Spectral.CNewmanKernel

/-- **Sharp pointwise right-semicircle bound** (`2B/R²`), via
`TDLean.Newman.norm_newman_integrand_right`. -/
theorem right_arc_bound_sharp (f : ℝ → ℂ) (Hfc : Continuous f) (B : ℝ)
    (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (Hz : 0 < z.re) (T : ℝ) (HT : 0 ≤ T) (R : ℝ) (HR : 0 < R)
    (Hcirc : Complex.normSq z = R * R) :
    ‖(gfull f z - LT f z T) * (cexpzt z T * newman_kernel R z)‖ ≤ 2 * B / (R * R) := by
  have hnorm := (normSq_eq_iff_norm_eq HR z).1 Hcirc
  have htail : ‖gfull f z - LT f z T‖ ≤ B * Real.exp (-z.re * T) / z.re := by
    simpa only [neg_mul] using gfull_tail_sharp f B Hfc Hfb z Hz T HT
  have h := TDLean.Newman.norm_newman_integrand_right (G := fun w => gfull f w - LT f w T)
    HR hnorm Hz htail
  rw [← sq, ← mul_assoc, newman_kernel_eq]
  simpa [cexpzt] using h

/-- ORACLE: spectral-theory/NewmanArc.v : right_arc_bound.
On `|z| = R`, `Re z > 0`: `‖(g(z) − g_T(z)) e^{zT} K_R(z)‖ ≤ 4B/R²`
(sharp constant `2`: `right_arc_bound_sharp`). -/
theorem right_arc_bound (f : ℝ → ℂ) (Hfc : Continuous f) (B : ℝ) (Hfb : ∀ t, ‖f t‖ ≤ B)
    (z : ℂ) (Hz : 0 < z.re) (T : ℝ) (HT : 0 ≤ T) (R : ℝ) (HR : 0 < R)
    (Hcirc : Complex.normSq z = R * R) :
    ‖(gfull f z - LT f z T) * (cexpzt z T * newman_kernel R z)‖ ≤ 4 * B / (R * R) := by
  have h := right_arc_bound_sharp f Hfc B Hfb z Hz T HT R HR Hcirc
  have hB := B_nonneg f B Hfb
  have : 2 * B / (R * R) ≤ 4 * B / (R * R) := by gcongr; norm_num
  linarith

/-- **The right semicircle contributes `O(B/R)`**: `‖∫_{right half of |z| = R}
(g − g_T) e^{zT} K_R dz‖ ≤ 2πB/R` (`TDLean.Newman.rightSemi`, `norm_rightSemi_le`). -/
theorem right_semicircle_bound (f : ℝ → ℂ) (Hfc : Continuous f) (B : ℝ)
    (Hfb : ∀ t, ‖f t‖ ≤ B) (T : ℝ) (HT : 0 ≤ T) (R : ℝ) (HR : 0 < R) :
    ‖TDLean.Newman.rightSemi
        (fun z => (gfull f z - LT f z T) * (cexpzt z T * newman_kernel R z)) R‖
      ≤ 2 * π * B / R := by
  have h := TDLean.Newman.norm_rightSemi_le (B := B) HR fun z hz hre => by
    have hc : Complex.normSq z = R * R := (normSq_eq_iff_norm_eq HR z).2 hz
    rw [sq]
    exact right_arc_bound_sharp f Hfc B Hfb z hre T HT R HR hc
  calc _ ≤ R * (2 * B / R ^ 2) * π := h
    _ = 2 * π * B / R := by field_simp

end TDLean.Spectral.NewmanArc
