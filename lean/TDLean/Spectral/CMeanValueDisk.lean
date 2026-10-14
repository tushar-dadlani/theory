/-
  TDLean.Spectral.CMeanValueDisk

  ORACLE: spectral-theory/CMeanValueDisk.v

  WHAT THE ROCQ FILE PROVES. The mean value property for a function holomorphic only on a disc
  `{|z| < R₂}`: with `M(r) = ∫₀^{2π} F(re^{iθ}) dθ`, `M R = M 0` for `0 < R < R₂`
  (`M_const_disk`) and `M 0 = 2π F(0)` (`meanval0_disk`). It is `CCauchyFormula`'s chain with
  the two uses of global holomorphy localised: the radial segment FTC uses
  `CSegFTCDisk.seg_FTC_disk` (`Fdphi_unif_disk`, Leibniz neighbourhood shrunk to stay inside
  the disc), and `Mder r = 0` uses the loop FTC with the derivative only on the circle
  (`Mder_zero_disk`). Supporting: `‖arc r t‖ = |r|` (`Cmod_arc_abs`), `Hdphi_cont`,
  `M_deriv_disk`. All 7 Rocq results are ported.

  TRANSCRIPTION. `Fphi`, `Fdphi`, `M`, `Mder` are literally `CCauchyFormula`'s (same Rocq
  definitions) and are reused; Rocq's section hypotheses `HF`, `HFp` (`CcontC`), `HFhol_disk`
  (`HasDerivAt F (Fp z) z` on `disk R₂`) and `Harc_uc` (`CCauchyFormula.ArcUC Fp`) become
  explicit hypotheses, each only where used. `disk` is `CPrimitiveDisk.disk` (`= ball 0 R`).

  MATHLIB IDENTIFICATIONS. `M F r = 2π · Real.circleAverage F 0 r` (`M_eq_circleAverage`), so the
  theorem is mathlib's `DiffContOnCl.circleAverage` (`mean_value_disk_mathlib`). `Cmod_arc_abs`
  is `norm_circleMap_zero`.

  FINDINGS. All true as stated, none vacuous. `Harc_uc` is redundant given continuity of `Fp`
  (`CCauchyFormula.Harc_uc_of_continuous`; `M_const_disk_of_continuous`), and all of
  `HF`, `HFp`, `Harc_uc`, `0 < R` are redundant: `DifferentiableOn ℂ F (ball 0 R₂)` and
  `0 ≤ R < R₂` suffice for `M F R = 2π F(0)` (`mean_value_disk_mathlib`).
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CCauchyFormula
import TDLean.Spectral.CSegFTCDisk
import TDLean.Spectral.CPrimitiveDisk
import Mathlib.Analysis.Complex.MeanValue

namespace TDLean.Spectral.CMeanValueDisk

open Complex Set Metric TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CSegInt TDLean.Spectral.CTriangle TDLean.Spectral.CLeibniz
  TDLean.Spectral.CCauchyFormula TDLean.Spectral.CPrimitiveDisk

/-- ORACLE: spectral-theory/CMeanValueDisk.v : Cmod_arc_abs. `‖arc r t‖ = |r|`
(mathlib `norm_circleMap_zero`). -/
theorem Cmod_arc_abs (r t : ℝ) : ‖arc r t‖ = |r| := by
  rw [arc_eq_circleMap, norm_circleMap_zero]

section MeanValueDisk

variable {R2 : ℝ} {F Fp : ℂ → ℂ}

/-- ORACLE: spectral-theory/CMeanValueDisk.v : Hdphi_cont. -/
theorem Hdphi_cont (HFp : CcontC Fp) (r : ℝ) : Continuous (Fdphi Fp r) :=
  CCauchyFormula.Hdphi_cont HFp r

/-- ORACLE: spectral-theory/CMeanValueDisk.v : Fdphi_unif_disk. The uniform first-order
estimate at a radius `0 ≤ r₀ < R₂`, using the derivative only inside the disc. -/
theorem Fdphi_unif_disk (HFp : CcontC Fp)
    (HFhol_disk : ∀ z, disk R2 z → HasDerivAt F (Fp z) z) (Harc_uc : ArcUC Fp)
    (r0 : ℝ) (hr0 : 0 ≤ r0 ∧ r0 < R2) (eps : ℝ) (heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ r t : ℝ, 0 ≤ t ∧ t ≤ 2 * Real.pi → |r - r0| < del →
      ‖Fphi F r t - Fphi F r0 t - Fdphi Fp r0 t * ((r - r0 : ℝ) : ℂ)‖ ≤ eps * |r - r0| := by
  obtain ⟨del, hdel, huc⟩ := Harc_uc r0 (eps / 2) (by linarith)
  refine ⟨min del (R2 - r0), lt_min hdel (by linarith), fun r t ht hr => ?_⟩
  have hrdel : |r - r0| < del := lt_of_lt_of_le hr (min_le_left _ _)
  have hrR : |r - r0| < R2 - r0 := lt_of_lt_of_le hr (min_le_right _ _)
  have hrR2 : |r| < R2 := by
    have := abs_sub_abs_le_abs_sub r r0
    rw [abs_of_nonneg hr0.1] at this; linarith
  set a := arc r0 t
  set b := arc r t
  have ha : disk R2 a := by
    change ‖arc r0 t‖ < R2; rw [Cmod_arc_abs, abs_of_nonneg hr0.1]; exact hr0.2
  have hb : disk R2 b := by change ‖arc r t‖ < R2; rw [Cmod_arc_abs]; exact hrR2
  have hc := continuous_seg_of_CcontC HFp a b
  have hFTC : F b - F a = edge Fp a b :=
    (CSegFTCDisk.edge_FTC_disk (disk R2) (disk_convex R2) F Fp a b hc ha hb HFhol_disk).symm
  have hlin : Fdphi Fp r0 t * ((r - r0 : ℝ) : ℂ) = Fp a * (b - a) := by
    simp only [Fdphi, a, b, arc_diff]; ring
  have hsub : edge Fp a b - Fp a * (b - a) = edge (fun w => Fp w - Fp a) a b := by
    simp only [edge, sub_mul]
    rw [intervalIntegral.integral_sub (f := fun u => Fp (seg a b u) * (b - a))
      (g := fun _ => Fp a * (b - a)) ((hc.mul continuous_const).intervalIntegrable _ _)
      intervalIntegrable_const]
    simp
  simp only [Fphi]
  rw [hFTC, hlin, hsub]
  refine (CGoursatML.seg_int_ML_sharp _ a b (eps / 2) fun s hs0 hs1 => ?_).trans ?_
  · simp only [a, b]
    rw [seg_arc]
    refine (huc _ t ht ?_).le
    rw [show r0 + s * (r - r0) - r0 = s * (r - r0) by ring, abs_mul, abs_of_nonneg hs0]
    calc s * |r - r0| ≤ 1 * |r - r0| := by gcongr
      _ < del := by simpa using hrdel
  · simp only [a, b]
    rw [arc_diff, norm_mul, Cmod_cossin, norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg (r - r0)]

/-- ORACLE: spectral-theory/CMeanValueDisk.v : M_deriv_disk. -/
theorem M_deriv_disk (HF : CcontC F) (HFp : CcontC Fp)
    (HFhol_disk : ∀ z, disk R2 z → HasDerivAt F (Fp z) z) (Harc_uc : ArcUC Fp)
    (r0 : ℝ) (hr0 : 0 ≤ r0 ∧ r0 < R2) :
    HasDerivAt (fun r => (M F r).re) (Mder Fp r0).re r0 ∧
      HasDerivAt (fun r => (M F r).im) (Mder Fp r0).im r0 := by
  have hM : (fun r => M F r) = Ig (Fphi F) 0 (2 * Real.pi) := funext fun r => M_eq HF r
  have hJ : Mder Fp r0 = Jg (Fdphi Fp) 0 (2 * Real.pi) r0 := Mder_eq HFp r0
  have h := leibniz_deriv (phi := Fphi F) (dphi := Fdphi Fp) (a := 0) (b := 2 * Real.pi)
    (r0 := r0) Real.two_pi_pos.le
    (fun r => continuous_comp_arc HF r) (CCauchyFormula.Hdphi_cont HFp r0)
    (fun eps heps => by
      obtain ⟨del, hdel, h⟩ := Fdphi_unif_disk HFp HFhol_disk Harc_uc r0 hr0 eps heps
      exact ⟨del, hdel, fun r t h1 h2 hr => h r t ⟨h1, h2⟩ hr⟩)
  rw [hJ]
  exact ⟨by simpa [← hM] using h.1, by simpa [← hM] using h.2⟩

/-- ORACLE: spectral-theory/CMeanValueDisk.v : Mder_zero_disk. -/
theorem Mder_zero_disk (HFp : CcontC Fp)
    (HFhol_disk : ∀ z, disk R2 z → HasDerivAt F (Fp z) z) (r : ℝ) (hr : 0 < r)
    (hrR2 : r < R2) : Mder Fp r = 0 := by
  have hcont : Continuous fun u => Fp (arc r u) * arc' r u := by
    simp only [arc'_eq]
    exact (continuous_comp_arc HFp r).mul (continuous_const.mul Ccont_cossin)
  have h0 := CPathFTC.pathint_primitive_loop F Fp (arc r) (arc' r) hcont 0 (2 * Real.pi)
    (by positivity) (CMeanValue.arc_loop r)
    (fun s _ _ => HFhol_disk _ (by
      change ‖arc r s‖ < R2; rw [Cmod_arc_abs, abs_of_pos hr]; exact hrR2))
    (fun s _ _ => CMeanValue.dRe_arc_theta r s) (fun s _ _ => CMeanValue.dIm_arc_theta r s)
  have e : (fun u => Fp (arc r u) * arc' r u) = fun u => ((r : ℂ) * I) * Fdphi Fp r u := by
    funext u; simp only [arc'_eq, Fdphi]; ring
  rw [e, Cintf_cmul_l ((r : ℂ) * I) (Fdphi Fp r),
    show (∫ u in (0 : ℝ)..2 * Real.pi, Fdphi Fp r u) = Mder Fp r from (Mder_eq HFp r).symm] at h0
  exact Cmul_eq0_l _ _ (mul_ne_zero (RtoC_neq0 r hr.ne') Ci_neq0) h0

/-- ORACLE: spectral-theory/CMeanValueDisk.v : M_const_disk. `M R = M 0` for `0 < R < R₂`. -/
theorem M_const_disk (HF : CcontC F) (HFp : CcontC Fp)
    (HFhol_disk : ∀ z, disk R2 z → HasDerivAt F (Fp z) z) (Harc_uc : ArcUC Fp)
    (R : ℝ) (hR : 0 < R) (hRR2 : R < R2) : M F R = M F 0 := by
  have hd := fun c (hc : c ∈ Icc 0 R) =>
    M_deriv_disk HF HFp HFhol_disk Harc_uc c ⟨hc.1, by linarith [hc.2]⟩
  apply Complex.ext
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => (M F r).re)
      (fun r => (Mder Fp r).re) hR
      (fun r hr => (hd r hr).1.continuousAt.continuousWithinAt)
      fun r hr => (hd r (Ioo_subset_Icc_self hr)).1
    rw [Mder_zero_disk HFp HFhol_disk c hc.1 (by linarith [hc.2]), zero_re, eq_comm,
      div_eq_zero_iff] at hslope
    rcases hslope with h | h
    · linarith
    · exact absurd h (by linarith)
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => (M F r).im)
      (fun r => (Mder Fp r).im) hR
      (fun r hr => (hd r hr).2.continuousAt.continuousWithinAt)
      fun r hr => (hd r (Ioo_subset_Icc_self hr)).2
    rw [Mder_zero_disk HFp HFhol_disk c hc.1 (by linarith [hc.2]), zero_im, eq_comm,
      div_eq_zero_iff] at hslope
    rcases hslope with h | h
    · linarith
    · exact absurd h (by linarith)

/-- ORACLE: spectral-theory/CMeanValueDisk.v : meanval0_disk. `M 0 = 2π F(0)`. -/
theorem meanval0_disk : M F 0 = ((2 * Real.pi : ℝ) : ℂ) * F 0 := meanval0

/-- `M_const_disk` with `Harc_uc` dropped: it follows from continuity of `Fp`. -/
theorem M_const_disk_of_continuous (HF : Continuous F) (HFp : Continuous Fp)
    (HFhol_disk : ∀ z, disk R2 z → HasDerivAt F (Fp z) z) (R : ℝ) (hR : 0 < R)
    (hRR2 : R < R2) : M F R = ((2 * Real.pi : ℝ) : ℂ) * F 0 := by
  rw [M_const_disk (CcontC_of_continuous HF) (CcontC_of_continuous HFp) HFhol_disk
    (Harc_uc_of_continuous HFp) R hR hRR2, meanval0_disk]

end MeanValueDisk

/-! ## mathlib's mean value property -/

/-- `M F r` is `2π` times mathlib's `Real.circleAverage F 0 r` whenever `F` is integrable on the
circle (for instance continuous there). -/
theorem M_eq_circleAverage (F : ℂ → ℂ) (r : ℝ)
    (hF : IntervalIntegrable (fun t => F (arc r t)) MeasureTheory.volume 0 (2 * Real.pi)) :
    M F r = ((2 * Real.pi : ℝ) : ℂ) * Real.circleAverage F 0 r := by
  rw [Real.circleAverage_def, M, show Fphi F r = fun t => F (arc r t) from rfl,
    Cintf_eq_of_intervalIntegrable hF, arc_eq_circleMap]
  generalize (∫ t in (0 : ℝ)..2 * Real.pi, F (circleMap 0 r t)) = z
  change z = ((2 * Real.pi : ℝ) : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) • z)
  rw [Complex.real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ Real.two_pi_pos.ne',
    ofReal_one, one_mul]

/-- The mean value property on a disc from mathlib (`DiffContOnCl.circleAverage`), with none
of the Rocq hypotheses `HF`, `HFp`, `Harc_uc`, nor `0 < R`: `F` holomorphic on `ball 0 R₂`
and `0 ≤ R < R₂` give `M F R = 2π F(0)`. -/
theorem mean_value_disk_mathlib {F : ℂ → ℂ} {R2 R : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 R2)) (hR : 0 ≤ R) (hRR2 : R < R2) :
    M F R = ((2 * Real.pi : ℝ) : ℂ) * F 0 := by
  have hc : ContinuousOn F (ball 0 R2) := hF.continuousOn
  have hcont : Continuous fun t => F (arc R t) := by
    rw [arc_eq_circleMap]
    refine hc.comp_continuous (continuous_circleMap 0 R) fun t => ?_
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hR]; exact hRR2
  rw [M_eq_circleAverage F R (hcont.intervalIntegrable _ _)]
  congr 1
  apply DiffContOnCl.circleAverage
  refine (hF.mono ?_).diffContOnCl
  rw [abs_of_nonneg hR]
  exact (closure_ball_subset_closedBall).trans (closedBall_subset_ball hRR2)

end TDLean.Spectral.CMeanValueDisk
