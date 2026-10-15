/-
  TDLean.Spectral.CCauchyDeriv

  ORACLE: spectral-theory/CCauchyDeriv.v

  What the Rocq file proves. Cauchy's formula for the first derivative (`cauchy_deriv`): if
  `F' = Fd` everywhere, `Fd` is itself complex-differentiable everywhere, and `|w| < R`, then
    `∫₀^{2π} F(arc R u) ((arc R u − w)²)⁻¹ arc' R u du = 2πi · Fd(w)`.
  Route (no differentiation under the integral): `H(z) = F(z)/(z − w)` has derivative
  `kFd − kF2 = Fd/(z−w) − F/(z−w)²` off `w` (`Hprim_deriv`), so the loop integral of
  `kFd − kF2` vanishes (`loop_zero`, path FTC on the closed circle), and the `kFd` loop is
  `2πi Fd(w)` by `CCauchyFull.cauchy_interior`. Helpers: `arc R u ≠ w` (`arcw_ne`,
  `arc_ne_w`), continuity of the kernels along the circle (`kFd_arc_cont`, `kF2_arc_cont`).

  Mathlib identifications. The loop is `∮ z in C(0, R), F z ((z − w)²)⁻¹`
  (`CPathIntegral.pathint_arc_eq_circleIntegral`), and the formula is mathlib's
  `two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable`
  (`cauchy_deriv_circleIntegral`, proved from mathlib and compared with the port in
  `cauchy_deriv_differentiable`).

  Transcription. Rocq's `Section` variables become explicit arguments; Lean's `pathint` has no
  continuity witness, so the witnesses `Hf` of `loop_zero` and `cauchy_deriv` are dropped.

  Findings. True as stated. Hypotheses are redundant: `HFcc`, `HFdcc` (continuity follows from
  differentiability), `HFdhol` (`Fd = deriv F` of an entire `F` is entire) and `0 < R`
  (follows from `|w| < R`). Honest form `cauchy_deriv_differentiable`: only
  `Differentiable ℂ F` and `|w| < R`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CCauchyFull
import TDLean.Spectral.CWindingOffCenter
import TDLean.Spectral.CHoloCalculus
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace TDLean.Spectral.CCauchyDeriv

open Complex Metric TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CSegInt (CcontC CcontC_of_continuous)

/-- ORACLE (definition): spectral-theory/CCauchyDeriv.v : kFd. `Fd z / (z − w)`. -/
noncomputable def kFd (Fd : ℂ → ℂ) (w z : ℂ) : ℂ := Fd z * (z - w)⁻¹

/-- ORACLE (definition): spectral-theory/CCauchyDeriv.v : kF2. `F z / (z − w)²`. -/
noncomputable def kF2 (F : ℂ → ℂ) (w z : ℂ) : ℂ := F z * ((z - w) * (z - w))⁻¹

/-- ORACLE (definition): spectral-theory/CCauchyDeriv.v : Hprim. `F z / (z − w)`. -/
noncomputable def Hprim (F : ℂ → ℂ) (w z : ℂ) : ℂ := F z * (z - w)⁻¹

theorem continuous_arc (Rr : ℝ) : Continuous (arc Rr) := by
  rw [arc_eq_circleMap]; exact continuous_circleMap 0 Rr

theorem continuous_arc' (Rr : ℝ) : Continuous (arc' Rr) := by
  rw [arc'_eq_deriv_circleMap]; exact Ccont_arc' Rr

/-- ORACLE: spectral-theory/CCauchyDeriv.v : arcw_ne. -/
theorem arcw_ne {Rr : ℝ} {w : ℂ} (HR : 0 < Rr) (HwR : ‖w‖ < Rr) (u : ℝ) : arc Rr u - w ≠ 0 :=
  CCauchyInterior.arc_minus_w_ne HR HwR u

/-- ORACLE: spectral-theory/CCauchyDeriv.v : arc_ne_w. -/
theorem arc_ne_w {Rr : ℝ} {w : ℂ} (HR : 0 < Rr) (HwR : ‖w‖ < Rr) (u : ℝ) : arc Rr u ≠ w :=
  fun h => arcw_ne HR HwR u (sub_eq_zero.2 h)

/-- ORACLE: spectral-theory/CCauchyDeriv.v : Hprim_deriv. `H' = kFd − kF2` off `w`. -/
theorem Hprim_deriv {F Fd : ℂ → ℂ} (HFd : ∀ z, HasDerivAt F (Fd z) z) {w z : ℂ} (hz : z ≠ w) :
    HasDerivAt (Hprim F w) (kFd Fd w z - kF2 F w z) z := by
  have h := CHoloCalculus.Cderiv_div (HFd z) ((hasDerivAt_id' z).sub_const w)
    (sub_ne_zero.2 hz)
  refine h.congr_deriv ?_
  simp only [kFd, kF2]; ring

/-- ORACLE: spectral-theory/CCauchyDeriv.v : kFd_arc_cont. -/
theorem kFd_arc_cont {Fd : ℂ → ℂ} (HFdcc : CcontC Fd) {Rr : ℝ} {w : ℂ} (HR : 0 < Rr)
    (HwR : ‖w‖ < Rr) : Continuous fun u => kFd Fd w (arc Rr u) := by
  have hc : Continuous fun u => Fd (arc Rr u) :=
    (Ccont_iff _).1 (HFdcc _ ((Ccont_iff _).2 (continuous_arc Rr)))
  exact hc.mul (((continuous_arc Rr).sub continuous_const).inv₀ (arcw_ne HR HwR))

/-- ORACLE: spectral-theory/CCauchyDeriv.v : kF2_arc_cont. -/
theorem kF2_arc_cont {F : ℂ → ℂ} (HFcc : CcontC F) {Rr : ℝ} {w : ℂ} (HR : 0 < Rr)
    (HwR : ‖w‖ < Rr) : Continuous fun u => kF2 F w (arc Rr u) := by
  have hc : Continuous fun u => F (arc Rr u) :=
    (Ccont_iff _).1 (HFcc _ ((Ccont_iff _).2 (continuous_arc Rr)))
  have hs : Continuous fun u => arc Rr u - w := (continuous_arc Rr).sub continuous_const
  exact hc.mul ((hs.mul hs).inv₀ fun u => mul_ne_zero (arcw_ne HR HwR u) (arcw_ne HR HwR u))

/-- ORACLE: spectral-theory/CCauchyDeriv.v : loop_zero.
`∮ (kFd − kF2) = 0` over the circle `|z| = R` (integral of a derivative over a loop). -/
theorem loop_zero {F Fd : ℂ → ℂ} (HFd : ∀ z, HasDerivAt F (Fd z) z) (HFcc : CcontC F)
    (HFdcc : CcontC Fd) {Rr : ℝ} {w : ℂ} (HR : 0 < Rr) (HwR : ‖w‖ < Rr) :
    pathint (arc Rr) (arc' Rr) (fun z => kFd Fd w z - kF2 F w z) 0 (2 * Real.pi) = 0 := by
  have hc : Continuous fun u => (kFd Fd w (arc Rr u) - kF2 F w (arc Rr u)) * arc' Rr u :=
    ((kFd_arc_cont HFdcc HR HwR).sub (kF2_arc_cont HFcc HR HwR)).mul (continuous_arc' Rr)
  rw [pathint_eq ((Ccont_iff _).2 hc)]
  exact CPathFTC.pathint_primitive_loop (Hprim F w) (fun z => kFd Fd w z - kF2 F w z)
    (arc Rr) (arc' Rr) hc 0 (2 * Real.pi)
    (by positivity) (CWindingOffCenter.arc_closed Rr).symm
    (fun s _ _ => Hprim_deriv HFd (arc_ne_w HR HwR s))
    (fun s _ _ => CWindingOffCenter.arc_Re_deriv Rr s)
    (fun s _ _ => CWindingOffCenter.arc_Im_deriv Rr s)

/-- ORACLE: spectral-theory/CCauchyDeriv.v : cauchy_deriv.
`∫₀^{2π} F(arc R u) ((arc R u − w)²)⁻¹ arc' R u du = 2πi · Fd(w)` for `|w| < R`. -/
theorem cauchy_deriv (F Fd : ℂ → ℂ) (HFd : ∀ z, HasDerivAt F (Fd z) z)
    (HFdhol : ∀ z, ∃ d, HasDerivAt Fd d z) (HFcc : CcontC F) (HFdcc : CcontC Fd)
    (Rr : ℝ) (w : ℂ) (HR : 0 < Rr) (HwR : ‖w‖ < Rr) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * ((z - w) * (z - w))⁻¹) 0 (2 * Real.pi) =
      ⟨0, 2 * Real.pi⟩ * Fd w := by
  have c1 : Continuous fun u => kFd Fd w (arc Rr u) * arc' Rr u :=
    (kFd_arc_cont HFdcc HR HwR).mul (continuous_arc' Rr)
  have c2 : Continuous fun u => kF2 F w (arc Rr u) * arc' Rr u :=
    (kF2_arc_cont HFcc HR HwR).mul (continuous_arc' Rr)
  have hc : Continuous fun u => (kFd Fd w (arc Rr u) - kF2 F w (arc Rr u)) * arc' Rr u :=
    ((kFd_arc_cont HFdcc HR HwR).sub (kF2_arc_cont HFcc HR HwR)).mul (continuous_arc' Rr)
  have hl := loop_zero HFd HFcc HFdcc HR HwR
  rw [pathint_eq ((Ccont_iff _).2 hc)] at hl
  have hsplit : (∫ u in (0 : ℝ)..2 * Real.pi,
      (kFd Fd w (arc Rr u) - kF2 F w (arc Rr u)) * arc' Rr u) =
      (∫ u in (0 : ℝ)..2 * Real.pi, kFd Fd w (arc Rr u) * arc' Rr u) -
        ∫ u in (0 : ℝ)..2 * Real.pi, kF2 F w (arc Rr u) * arc' Rr u := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)
  rw [hsplit, sub_eq_zero] at hl
  obtain ⟨dd, Hdd⟩ := HFdhol w
  have hcauchy := CCauchyFull.cauchy_interior Fd Rr w dd HFdhol Hdd HR HwR
  rw [pathint_eq (f := fun z => Fd z * (z - w)⁻¹) ((Ccont_iff _).2 c1)] at hcauchy
  rw [pathint_eq (f := fun z => F z * ((z - w) * (z - w))⁻¹) ((Ccont_iff _).2 c2)]
  exact hl.symm.trans hcauchy

/-- Honest form: only `Differentiable ℂ F` and `|w| < R`; the derivative is `deriv F`. -/
theorem cauchy_deriv_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F) {Rr : ℝ} {w : ℂ}
    (HwR : ‖w‖ < Rr) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * ((z - w) * (z - w))⁻¹) 0 (2 * Real.pi) =
      ⟨0, 2 * Real.pi⟩ * deriv F w := by
  have hd : Differentiable ℂ (deriv F) := fun z =>
    ((hF.analyticAt z).deriv).differentiableAt
  exact cauchy_deriv F (deriv F) (fun z => (hF z).hasDerivAt) (fun z => ⟨_, (hd z).hasDerivAt⟩)
    (CcontC_of_continuous hF.continuous) (CcontC_of_continuous hd.continuous) Rr w
    (lt_of_le_of_lt (norm_nonneg w) HwR) HwR

/-- Mathlib's Cauchy formula for the derivative, in the shape of `cauchy_deriv`:
`∮ z in C(0, R), F z ((z − w)²)⁻¹ = 2πi F'(w)`. -/
theorem cauchy_deriv_circleIntegral {F : ℂ → ℂ} (hF : Differentiable ℂ F) {Rr : ℝ} {w : ℂ}
    (HwR : ‖w‖ < Rr) :
    (∮ z in C(0, Rr), F z * ((z - w) * (z - w))⁻¹) = 2 * Real.pi * I * deriv F w := by
  have h := two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable isOpen_univ
    (Set.subset_univ (closedBall (0 : ℂ) Rr)) hF.differentiableOn
    (by simpa [mem_ball, dist_zero_right] using HwR)
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [← h, smul_eq_mul, mul_inv_cancel_left₀ hpi]
  refine circleIntegral.integral_congr (by linarith [norm_nonneg w]) fun z _ => ?_
  simp only [smul_eq_mul, sq]; ring

/-- The port agrees with mathlib: both loops are `2πi F'(w)`. -/
theorem cauchy_deriv_eq_circleIntegral {F : ℂ → ℂ} (hF : Differentiable ℂ F) {Rr : ℝ} {w : ℂ}
    (HwR : ‖w‖ < Rr) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * ((z - w) * (z - w))⁻¹) 0 (2 * Real.pi) =
      ∮ z in C(0, Rr), F z * ((z - w) * (z - w))⁻¹ := by
  rw [cauchy_deriv_differentiable hF HwR, cauchy_deriv_circleIntegral hF HwR]
  apply Complex.ext <;> simp

end TDLean.Spectral.CCauchyDeriv
