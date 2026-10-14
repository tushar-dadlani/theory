/-
  TDLean.Spectral.WeylTerm

  ORACLE: spectral-theory/WeylTerm.v

  WHAT IS ACTUALLY PROVED. Pure one-variable calculus about the explicit function
    `Nsmooth T = (T/2π) log(T/2π) − T/2π`,   `dens T = (1/2π) log(T/2π)`:
  its derivative at every `T > 0` is `dens T` (`Nsmooth_deriv`), `dens > 0` on `(2π, ∞)`,
  so `Nsmooth` is strictly increasing there (`Nsmooth_increasing`), and
  `dens T · (2π / log(T/2π)) = 1` (`dens_gap`). No zero of ζ, and no counting function, occurs:
  the relation of `Nsmooth` to the Riemann–von Mangoldt `N(T)` is the file's motivation only.

  MATHLIB. `derivable_pt_lim f x l` ↦ `HasDerivAt f l x`; `MVT_cor2` ↦
  `strictMonoOn_of_deriv_pos` (`Nsmooth_strictMonoOn` is the bundled form, on `[2π, ∞)`).

  FINDINGS. All statements are correct as stated. Small strengthenings proved here:
  monotonicity holds on the closed ray `[2π, ∞)`, and `Nsmooth` is strictly decreasing on
  `(0, 2π]` (`Nsmooth_strictAntiOn`), with minimum `Nsmooth (2π) = -1`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue

namespace TDLean.Spectral.WeylTerm

open Real Set

/-- ORACLE: spectral-theory/WeylTerm.v : twopi. -/
noncomputable def twopi : ℝ := 2 * π

/-- ORACLE: spectral-theory/WeylTerm.v : twopi_pos. -/
theorem twopi_pos : 0 < twopi := by unfold twopi; positivity

/-- ORACLE: spectral-theory/WeylTerm.v : dens. -/
noncomputable def dens (T : ℝ) : ℝ := twopi⁻¹ * Real.log (T / twopi)

/-- ORACLE: spectral-theory/WeylTerm.v : Nsmooth. -/
noncomputable def Nsmooth (T : ℝ) : ℝ := T / twopi * Real.log (T / twopi) - T / twopi

/-- ORACLE: spectral-theory/WeylTerm.v : quotient_gt_1. -/
theorem quotient_gt_1 (T : ℝ) (hT : twopi < T) : 1 < T / twopi := by
  rw [lt_div_iff₀ twopi_pos]; linarith

/-- ORACLE: spectral-theory/WeylTerm.v : dens_pos. -/
theorem dens_pos (T : ℝ) (hT : twopi < T) : 0 < dens T :=
  mul_pos (inv_pos.mpr twopi_pos) (Real.log_pos (quotient_gt_1 T hT))

/-- ORACLE: spectral-theory/WeylTerm.v : deriv_lin. -/
theorem deriv_lin (T : ℝ) : HasDerivAt (fun x => x / twopi) twopi⁻¹ T := by
  simpa [div_eq_mul_inv] using (hasDerivAt_id T).mul_const twopi⁻¹

/-- ORACLE: spectral-theory/WeylTerm.v : Nsmooth_deriv. -/
theorem Nsmooth_deriv (T : ℝ) (hT : 0 < T) : HasDerivAt Nsmooth (dens T) T := by
  have hq : T / twopi ≠ 0 := (div_pos hT twopi_pos).ne'
  have hlog : HasDerivAt (fun x => Real.log (x / twopi)) ((T / twopi)⁻¹ * twopi⁻¹) T := by
    simpa [mul_comm] using (deriv_lin T).log hq |>.congr_deriv (by field_simp)
  have h := ((deriv_lin T).mul hlog).sub (deriv_lin T)
  convert h using 1
  have := twopi_pos.ne'
  simp only [dens]; field_simp; ring

/-- ORACLE: spectral-theory/WeylTerm.v : Nsmooth_increasing. -/
theorem Nsmooth_increasing (a b : ℝ) (ha : twopi < a) (hab : a < b) :
    Nsmooth a < Nsmooth b := by
  have hcont : ContinuousOn Nsmooth (Icc a b) := fun x hx =>
    (Nsmooth_deriv x (by linarith [hx.1, twopi_pos])).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope Nsmooth dens hab hcont
    (fun x hx => Nsmooth_deriv x (by linarith [hx.1, twopi_pos]))
  have hpos := dens_pos c (by linarith [hc.1])
  rw [hcd, lt_div_iff₀ (by linarith)] at hpos
  linarith

/-- `Nsmooth (2π) = -1`. -/
theorem Nsmooth_twopi : Nsmooth twopi = -1 := by
  simp [Nsmooth, div_self twopi_pos.ne']

/-- Bundled form, strengthened to the closed ray `[2π, ∞)`. -/
theorem Nsmooth_strictMonoOn : StrictMonoOn Nsmooth (Ici twopi) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x hx => (Nsmooth_deriv x (by linarith [twopi_pos, mem_Ici.mp hx]))
      |>.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(Nsmooth_deriv x (by linarith [twopi_pos, mem_Ioi.mp hx])).deriv]
    exact dens_pos x hx

/-- Strictly decreasing on `(0, 2π]` (where `log(T/2π) < 0`). -/
theorem Nsmooth_strictAntiOn : StrictAntiOn Nsmooth (Ioc 0 twopi) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun x hx => (Nsmooth_deriv x hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(Nsmooth_deriv x hx.1).deriv]
    refine mul_neg_of_pos_of_neg (inv_pos.mpr twopi_pos) (Real.log_neg (div_pos hx.1 twopi_pos)
      ?_)
    rw [div_lt_one twopi_pos]; exact hx.2

/-- ORACLE: spectral-theory/WeylTerm.v : mean_gap. -/
noncomputable def mean_gap (T : ℝ) : ℝ := twopi / Real.log (T / twopi)

/-- ORACLE: spectral-theory/WeylTerm.v : dens_gap. -/
theorem dens_gap (T : ℝ) (hT : twopi < T) : dens T * mean_gap T = 1 := by
  have hl := (Real.log_pos (quotient_gt_1 T hT)).ne'
  have := twopi_pos.ne'
  simp only [dens, mean_gap]; field_simp

end TDLean.Spectral.WeylTerm
