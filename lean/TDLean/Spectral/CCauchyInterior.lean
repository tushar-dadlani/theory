/-
  TDLean.Spectral.CCauchyInterior

  ORACLE: spectral-theory/CCauchyInterior.v

  What the Rocq file proves. Cauchy's integral formula at an interior point of a circle,
    `∫₀^{2π} F(arc R u)/(arc R u − w) · arc' R u du = 2πi · F(w)`   for `|w| < R`
  (`cauchy_interior_cond`), CONDITIONALLY: the removable quotient `φ` (equal to
  `(F z − F w)/(z − w)` on the circle) is assumed `CcontC`, holomorphic off `w` on a larger disc
  `{|z| < R₂}`, bounded near `w` and continuous on that disc. The proof splits
  `F/(z − w) = φ + F(w)/(z − w)` on the circle; the `φ` loop vanishes (`phi_loop_zero`, by
  `CGoursatExcept.pathint_loop_except`), the pole term is `CWindingOffCenter.winding_interior`.
  Supporting lemmas: the disc `{|z| < R₂}` is convex and open, contains the circle, `w` and
  `0`, and `arc R u − w ≠ 0`.

  mathlib identifications. The full-turn `pathint` over `arc R` is `∮ z in C(0, R)`
  (`CPathIntegral.pathint_arc_eq_circleIntegral`); the formula itself is mathlib's
  `DiffContOnCl.circleIntegral_sub_inv_smul` (`cauchy_interior_circleIntegral`), with `φ`
  realised as `dslope F w`.

  Findings. All true as stated; the hypotheses are satisfiable (`cauchy_interior_entire`
  discharges them with `φ = dslope F w` for entire `F`). The Rocq continuity witness `Hf` of
  the integrand is not needed (Lean's `pathint` carries none, and the integrand is continuous
  on the circle by `Hphi_arc`). The "remaining step" of the header — deriving `φ`'s properties
  from `F` — is done here unconditionally: for `F` holomorphic on the open disc and continuous
  on its closure, `cauchy_interior_pathint` gives the Rocq-shaped formula with no hypothesis
  on any `φ`. The Rocq section hypothesis `Hphi_cont` (ε–δ continuity at points of the disc)
  is stated as `ContinuousAt` (`Metric.continuousAt_iff`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CGoursatExcept
import TDLean.Spectral.CWindingOffCenter
import Mathlib.Analysis.Complex.RemovableSingularity

namespace TDLean.Spectral.CCauchyInterior

open Complex Metric Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CSegInt TDLean.Spectral.CPrimConv TDLean.Spectral.CGoursatExcept
  TDLean.Spectral.CWindingOffCenter

section CauchyInterior

variable (R2 Rr : ℝ) (w : ℂ) (F phi : ℂ → ℂ)

/-- ORACLE: spectral-theory/CCauchyInterior.v : disk. The disc `{|z| < R₂}`. -/
def disk (z : ℂ) : Prop := ‖z‖ < R2

theorem disk_eq_ball : disk R2 = (· ∈ ball (0 : ℂ) R2) := by
  funext z; simp [disk]

/-- ORACLE: spectral-theory/CCauchyInterior.v : disk_convex. -/
theorem disk_convex : Convex (disk R2) := by
  rw [disk_eq_ball, Convex_iff]; exact convex_ball 0 R2

/-- ORACLE: spectral-theory/CCauchyInterior.v : disk_open. -/
theorem disk_open : Open (disk R2) := by
  rw [disk_eq_ball, Open_iff]; exact isOpen_ball

variable {R2 Rr w}

/-- ORACLE: spectral-theory/CCauchyInterior.v : arc_in_disk. -/
theorem arc_in_disk (HR : 0 < Rr) (HRR2 : Rr < R2) (u : ℝ) : disk R2 (arc Rr u) := by
  rw [disk, arc_eq_circleMap, Cmod_arc Rr u HR.le]; exact HRR2

/-- ORACLE: spectral-theory/CCauchyInterior.v : w_in_disk. -/
theorem w_in_disk (HRR2 : Rr < R2) (HwR : ‖w‖ < Rr) : disk R2 w := by
  unfold disk; linarith

/-- ORACLE: spectral-theory/CCauchyInterior.v : c0_in_disk. -/
theorem c0_in_disk (HR : 0 < Rr) (HRR2 : Rr < R2) : disk R2 0 := by
  unfold disk; simp; linarith

/-- ORACLE: spectral-theory/CCauchyInterior.v : arc_minus_w_ne. -/
theorem arc_minus_w_ne (HR : 0 < Rr) (HwR : ‖w‖ < Rr) (u : ℝ) : arc Rr u - w ≠ 0 := by
  intro h
  have := Cmod_rev_triangle (arc Rr u) w
  rw [h, arc_eq_circleMap, Cmod_arc Rr u HR.le, norm_zero] at this
  linarith

/-- ORACLE: spectral-theory/CCauchyInterior.v : phi_loop_zero. The loop integral of the
removable quotient vanishes. -/
theorem phi_loop_zero (HR : 0 < Rr) (HRR2 : Rr < R2) (HwR : ‖w‖ < Rr) (Hphi_cc : CcontC phi)
    (Hphi_hol : ∀ z, ‖z‖ < R2 → z ≠ w → ∃ d, HasDerivAt phi d z)
    (Hphi_bd : ∃ M eta, 0 < eta ∧ ∀ z, ‖z - w‖ < eta → ‖phi z‖ ≤ M)
    (Hphi_cont : ∀ z, ‖z‖ < R2 → ContinuousAt phi z) :
    pathint (arc Rr) (arc' Rr) phi 0 (2 * Real.pi) = 0 := by
  have hc : Continuous fun u => phi (arc Rr u) :=
    (Ccont_iff _).1 (Hphi_cc _ ((Ccont_iff _).2 (continuous_arc Rr)))
  exact pathint_loop_except (U := disk R2) (disk_convex R2) (disk_open R2) Hphi_cc
    (w_in_disk HRR2 HwR) Hphi_hol Hphi_bd Hphi_cont (c0_in_disk HR HRR2) (arc Rr) (arc' Rr)
    ((Ccont_iff _).2 (hc.mul (continuous_arc' Rr))) 0 (2 * Real.pi) (by positivity)
    (arc_closed Rr).symm (fun s _ => arc_in_disk HR HRR2 s) (fun s _ => arc_Re_deriv Rr s)
    (fun s _ => arc_Im_deriv Rr s)

/-- ORACLE: spectral-theory/CCauchyInterior.v : cauchy_interior_cond.
`∫₀^{2π} F(arc R u)(arc R u − w)⁻¹ arc' R u du = 2πi · F(w)`, given the removable quotient. -/
theorem cauchy_interior_cond (HR : 0 < Rr) (HRR2 : Rr < R2) (HwR : ‖w‖ < Rr)
    (Hphi_cc : CcontC phi)
    (Hphi_arc : ∀ u, phi (arc Rr u) = (F (arc Rr u) - F w) * (arc Rr u - w)⁻¹)
    (Hphi_hol : ∀ z, ‖z‖ < R2 → z ≠ w → ∃ d, HasDerivAt phi d z)
    (Hphi_bd : ∃ M eta, 0 < eta ∧ ∀ z, ‖z - w‖ < eta → ‖phi z‖ ≤ M)
    (Hphi_cont : ∀ z, ‖z‖ < R2 → ContinuousAt phi z) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * (z - w)⁻¹) 0 (2 * Real.pi) =
      ⟨0, 2 * Real.pi⟩ * F w := by
  have hc : Continuous fun u => phi (arc Rr u) :=
    (Ccont_iff _).1 (Hphi_cc _ ((Ccont_iff _).2 (continuous_arc Rr)))
  have hP : Continuous fun u => phi (arc Rr u) * arc' Rr u := hc.mul (continuous_arc' Rr)
  have hW : Continuous fun u => (arc Rr u - w)⁻¹ * arc' Rr u :=
    (((continuous_arc Rr).sub continuous_const).inv₀ (arc_minus_w_ne HR HwR)).mul
      (continuous_arc' Rr)
  have hsplit : (fun u => F (arc Rr u) * (arc Rr u - w)⁻¹ * arc' Rr u) =
      fun u => phi (arc Rr u) * arc' Rr u + F w * ((arc Rr u - w)⁻¹ * arc' Rr u) := by
    funext u
    have hne := arc_minus_w_ne HR HwR u
    rw [Hphi_arc]; field_simp; ring
  have h0 := phi_loop_zero phi HR HRR2 HwR Hphi_cc Hphi_hol Hphi_bd Hphi_cont
  have hwind := winding_interior Rr w HR HwR
  rw [pathint_eq ((Ccont_iff _).2 hP)] at h0
  rw [pathint_eq (f := fun z => (z - w)⁻¹) ((Ccont_iff _).2 hW)] at hwind
  rw [pathint_eq (f := fun z => F z * (z - w)⁻¹)
      ((Ccont_iff _).2 (by rw [hsplit]; exact hP.add (continuous_const.mul hW))), hsplit,
    intervalIntegral.integral_add (hP.intervalIntegrable _ _)
      ((show Continuous fun u => F w * ((arc Rr u - w)⁻¹ * arc' Rr u) from
        continuous_const.mul hW).intervalIntegrable _ _),
    h0, zero_add]
  have := intervalIntegral.integral_const_mul (a := 0) (b := 2 * Real.pi)
    (μ := MeasureTheory.volume) (F w) (fun u => (arc Rr u - w)⁻¹ * arc' Rr u)
  erw [this, hwind]
  ring

/-- Non-vacuity: for an entire `F` the Rocq hypotheses hold with `φ = dslope F w`, so the
formula holds unconditionally. -/
theorem cauchy_interior_entire (hF : Differentiable ℂ F) (HR : 0 < Rr) (HwR : ‖w‖ < Rr) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * (z - w)⁻¹) 0 (2 * Real.pi) =
      ⟨0, 2 * Real.pi⟩ * F w := by
  have hds : Differentiable ℂ (dslope F w) := fun z =>
    ((differentiableOn_dslope (s := univ) Filter.univ_mem).2 hF.differentiableOn z
      (mem_univ z)).differentiableAt Filter.univ_mem
  have hcont := hds.continuous
  refine cauchy_interior_cond (R2 := Rr + 1) F (dslope F w) HR (by linarith) HwR
    (CcontC_of_continuous hcont) (fun u => ?_) (fun z _ _ => ⟨_, (hds z).hasDerivAt⟩) ?_
    (fun z _ => hcont.continuousAt)
  · rw [dslope_of_ne F (arc_minus_w_ne HR HwR u ∘ sub_eq_zero.2), slope_def_field, div_eq_mul_inv]
  · obtain ⟨del, hdel, H⟩ := Metric.continuousAt_iff.1 hcont.continuousAt 1 one_pos
    refine ⟨‖dslope F w w‖ + 1, del, hdel, fun z hz => ?_⟩
    have := H (x := z) (by rwa [dist_eq_norm])
    rw [dist_eq_norm] at this
    linarith [norm_le_insert' (dslope F w z) (dslope F w w)]

end CauchyInterior

/-! ## mathlib's form, unconditional -/

/-- Cauchy's formula at an interior point, from mathlib
(`DiffContOnCl.circleIntegral_sub_inv_smul`): `∮ z in C(0, R), F z (z − w)⁻¹ = 2πi F(w)` for
`F` holomorphic on the open disc, continuous on its closure. -/
theorem cauchy_interior_circleIntegral {F : ℂ → ℂ} {Rr : ℝ} {w : ℂ}
    (hF : DiffContOnCl ℂ F (ball 0 Rr)) (hw : ‖w‖ < Rr) :
    (∮ z in C(0, Rr), F z * (z - w)⁻¹) = 2 * Real.pi * I * F w := by
  have := hF.circleIntegral_sub_inv_smul (w := w) (by simpa using hw)
  simpa [smul_eq_mul, mul_comm] using this

/-- The Rocq-shaped formula with no hypothesis on a quotient `φ`: `F` holomorphic on the open
disc and continuous on its closure. -/
theorem cauchy_interior_pathint {F : ℂ → ℂ} {Rr : ℝ} {w : ℂ}
    (hF : DiffContOnCl ℂ F (ball 0 Rr)) (hw : ‖w‖ < Rr) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * (z - w)⁻¹) 0 (2 * Real.pi) =
      ⟨0, 2 * Real.pi⟩ * F w := by
  have hR : 0 < Rr := lt_of_le_of_lt (norm_nonneg w) hw
  have hFc : Continuous fun u => F (arc Rr u) := by
    have hcl : ContinuousOn F (closedBall 0 Rr) := hF.continuousOn_ball
    refine hcl.comp_continuous (continuous_arc Rr) fun u => ?_
    rw [mem_closedBall, dist_zero_right, arc_eq_circleMap, Cmod_arc Rr u hR.le]
  have hc : Continuous fun u => F (arc Rr u) * (arc Rr u - w)⁻¹ * arc' Rr u :=
    (hFc.mul (((continuous_arc Rr).sub continuous_const).inv₀
      (arc_minus_w_ne hR hw))).mul (continuous_arc' Rr)
  rw [pathint_arc_eq_circleIntegral Rr _ hc, cauchy_interior_circleIntegral hF hw]
  apply Complex.ext <;> simp

end TDLean.Spectral.CCauchyInterior
