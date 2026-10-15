/-
  TDLean.Spectral.NewmanLeft

  ORACLE: spectral-theory/NewmanLeft.v

  WHAT IS PROVED. All 3 Rocq results.
  * `exp_int_AB_ne`: `∫_A^B Bc e^{−at} dt = Bc (e^{−aA} − e^{−aB})/a` for every `a ≠ 0`
    (every Riemann witness);
  * `LT_left_bound`: for `Re z < 0`, `T ≥ 0`, `‖g_T(z)‖ ≤ 2 B e^{−(Re z)T}/(−Re z)`;
  * `left_arc_bound`: on `|z| = R` with `Re z < 0`, `‖g_T(z) e^{zT} K_R(z)‖ ≤ 4B/R²`
  (`g_T = LaplaceFull.LT f · T`, `K_R = CNewmanKernel.newman_kernel R`, `f` continuous,
  `‖f‖ ≤ B`).

  TRANSCRIPTION. `RiemannInt pr` is `RiemannInt.RiemannInt` (`= ∫`, `RiemannInt_eq`), `Cmod`
  is `‖·‖`, `Cnorm2` is `normSq`, `cexpzt z T = exp (z T)`; `Ccont f` is `Continuous f`.

  NEWMAN IDENTIFICATIONS (beyond Rocq).
  * `LT_left_bound_sharp`: constant `1`; this is `TDLean.Newman.norm_gT_le_of_re_neg` through
    `LaplaceFull.LT_eq_gT` (which needs only interval integrability of `f`).
  * `left_arc_bound_sharp`: `2B/R²`, the repository's
    `TDLean.Newman.norm_newman_integrand_left`.
  * `left_semicircle_bound`: integrated over the left semicircle (`TDLean.Newman.leftPart … π`,
    `norm_leftPart_pi_le`), `≤ 2πB/R` — the `O(B/R)` left `g_T` contribution, used in
    `TDLean.Newman.newman_inequality` (after the deformation `leftPart_kernel_deform`).

  FINDINGS. All true, none vacuous. The constants `2` (in `LT_left_bound`) and `4` (in
  `left_arc_bound`) are twice the sharp ones (Re/Im artifact of `Cintf_mod_le2`).
  `exp_int_AB_ne` needs no `A ≤ B` (`LaplaceFull.integral_Bexp`). Axioms: `[propext,
  Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.LaplaceFull
import TDLean.Spectral.CNewmanKernel
import TDLean.Spectral.CExpKernel
import TDLean.Newman.Tauberian

namespace TDLean.Spectral.NewmanLeft

open Complex Real TDLean.Spectral.CExpKernel TDLean.Spectral.LaplaceFull
  TDLean.Spectral.CNewmanKernel TDLean.Spectral.RiemannInt

/-- ORACLE: spectral-theory/NewmanLeft.v : exp_int_AB_ne.
`∫_A^B Bc e^{−at} dt = Bc (e^{−aA} − e^{−aB})/a` for `a ≠ 0` (any sign), every witness. -/
theorem exp_int_AB_ne (Bc a A B0 : ℝ) (Ha : a ≠ 0) (_Hab : A ≤ B0)
    (pr : Riemann_integrable (fun t => Bc * Real.exp (-(a * t))) A B0) :
    RiemannInt pr = Bc * (Real.exp (-(a * A)) - Real.exp (-(a * B0))) / a := by
  rw [RiemannInt_eq, integral_Bexp Bc a A B0 Ha]

/-- **Sharp left bound** (`TDLean.Newman.norm_gT_le_of_re_neg`): for `Re z < 0`, `T ≥ 0`,
`‖g_T(z)‖ ≤ B e^{−(Re z)T}/(−Re z)`. -/
theorem LT_left_bound_sharp (f : ℝ → ℂ) (Hfc : Continuous f) (B : ℝ) (Hfb : ∀ t, ‖f t‖ ≤ B)
    (z : ℂ) (HzL : z.re < 0) (T : ℝ) (HT : 0 ≤ T) :
    ‖LT f z T‖ ≤ B * Real.exp (-(z.re * T)) / (-z.re) := by
  rw [LT_eq_gT, ← neg_mul]
  exact TDLean.Newman.norm_gT_le_of_re_neg HT (Hfc.intervalIntegrable _ _)
    (fun t _ => Hfb t) HzL

/-- ORACLE: spectral-theory/NewmanLeft.v : LT_left_bound.
For `Re z < 0`, `T ≥ 0`: `‖g_T(z)‖ ≤ 2 B e^{−(Re z)T}/(−Re z)` (sharp: `LT_left_bound_sharp`). -/
theorem LT_left_bound (f : ℝ → ℂ) (Hfc : Continuous f) (B : ℝ) (Hfb : ∀ t, ‖f t‖ ≤ B)
    (z : ℂ) (HzL : z.re < 0) (T : ℝ) (HT : 0 ≤ T) :
    ‖LT f z T‖ ≤ 2 * (B * Real.exp (-(z.re * T)) / (-z.re)) := by
  have h := LT_left_bound_sharp f Hfc B Hfb z HzL T HT
  have h0 := (norm_nonneg _).trans h
  linarith

/-- **Sharp pointwise left-semicircle bound** (`2B/R²`), via
`TDLean.Newman.norm_newman_integrand_left`. -/
theorem left_arc_bound_sharp (f : ℝ → ℂ) (Hfc : Continuous f) (B : ℝ)
    (Hfb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) (HzL : z.re < 0) (T : ℝ) (HT : 0 ≤ T) (R : ℝ) (HR : 0 < R)
    (Hcirc : Complex.normSq z = R * R) :
    ‖LT f z T * (cexpzt z T * newman_kernel R z)‖ ≤ 2 * B / (R * R) := by
  have hnorm := (normSq_eq_iff_norm_eq HR z).1 Hcirc
  have hG : ‖LT f z T‖ ≤ B * Real.exp (-z.re * T) / (-z.re) := by
    simpa only [neg_mul] using LT_left_bound_sharp f Hfc B Hfb z HzL T HT
  have h := TDLean.Newman.norm_newman_integrand_left (G := fun w => LT f w T) HR hnorm HzL hG
  rw [← sq, ← mul_assoc, newman_kernel_eq]
  simpa [cexpzt] using h

/-- ORACLE: spectral-theory/NewmanLeft.v : left_arc_bound.
On `|z| = R`, `Re z < 0`: `‖g_T(z) e^{zT} K_R(z)‖ ≤ 4B/R²`
(sharp constant `2`: `left_arc_bound_sharp`). -/
theorem left_arc_bound (f : ℝ → ℂ) (Hfc : Continuous f) (B : ℝ) (Hfb : ∀ t, ‖f t‖ ≤ B)
    (z : ℂ) (HzL : z.re < 0) (T : ℝ) (HT : 0 ≤ T) (R : ℝ) (HR : 0 < R)
    (Hcirc : Complex.normSq z = R * R) :
    ‖LT f z T * (cexpzt z T * newman_kernel R z)‖ ≤ 4 * B / (R * R) := by
  have h := left_arc_bound_sharp f Hfc B Hfb z HzL T HT R HR Hcirc
  have hB := B_nonneg f B Hfb
  have : 2 * B / (R * R) ≤ 4 * B / (R * R) := by gcongr; norm_num
  linarith

/-- **The left semicircle `g_T` piece is `O(B/R)`**: `‖∫_{left half of |z| = R}
g_T e^{zT} K_R dz‖ ≤ 2πB/R` (`TDLean.Newman.leftPart … π`, `norm_leftPart_pi_le`). -/
theorem left_semicircle_bound (f : ℝ → ℂ) (Hfc : Continuous f) (B : ℝ)
    (Hfb : ∀ t, ‖f t‖ ≤ B) (T : ℝ) (HT : 0 ≤ T) (R : ℝ) (HR : 0 < R) :
    ‖TDLean.Newman.leftPart (fun z => LT f z T * (cexpzt z T * newman_kernel R z)) R π‖
      ≤ 2 * π * B / R := by
  have h := TDLean.Newman.norm_leftPart_pi_le (B := B) HR fun z hz hre => by
    have hc : Complex.normSq z = R * R := (normSq_eq_iff_norm_eq HR z).2 hz
    rw [sq]
    exact left_arc_bound_sharp f Hfc B Hfb z hre T HT R HR hc
  calc _ ≤ R * (2 * B / R ^ 2) * π := h
    _ = 2 * π * B / R := by field_simp

end TDLean.Spectral.NewmanLeft
