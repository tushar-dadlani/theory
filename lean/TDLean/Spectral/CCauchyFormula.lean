/-
  TDLean.Spectral.CCauchyFormula

  ORACLE: spectral-theory/CCauchyFormula.v

  WHAT IS PROVED. Cauchy's integral formula at the centre of a circle,
  `∫₀^{2π} F(Re^{iθ}) (Re^{iθ})⁻¹ · iRe^{iθ} dθ = 2πi · F(0)` (`cauchy_integral_formula`), for
  `F` entire with derivative `Fp` (`HFhol`), `F`, `Fp` continuous along paths (`HF`, `HFp`), and
  `Fp ∘ arc` continuous in the radius uniformly in the angle (`Harc_uc`). The route is the mean
  value one: `M(r) = ∫₀^{2π} F(re^{iθ}) dθ` is differentiable in `r` with derivative
  `Mder(r) = ∫₀^{2π} F'(re^{iθ}) e^{iθ} dθ` (`Fdphi_unif`, `M_deriv`, by the Leibniz rule of
  `CLeibniz`), `Mder(r) = 0` for `r > 0` because `ir · Mder(r) = ∮_{|z|=r} F' = 0` (`Mder_zero`),
  so `M(R) = M(0) = 2πF(0)` (`M_const` by the mean value theorem, `meanval0`), and the loop
  integral of `F/z` is `i M(R)` (`winding_F_over_z`). Helpers: `Cmul_eq0_l`, `RtoC_neq0`,
  `Ci_neq0`, `Ccont_cossin`, `Cmod_cossin`, `arc_diff`, `seg_arc`, `Hdphi_cont`. All 15 Rocq
  results and the definitions `Fphi`, `Fdphi`, `M`, `Mder` are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `Cmod` the norm, `mkC (cos t) (sin t)` is
  `⟨cos t, sin t⟩` (`= exp(it)`, `CMeanValue.cos_sin_eq_exp`), `is_Cderiv F z d` is
  `HasDerivAt F d z`, `derivable_pt_lim` is `HasDerivAt`, `arc`, `arc'`, `seg`, `pathint`,
  `Cintf` are the repository's (`CPathIntegral`, `CIntegral2`; `Cintf` is `∫ x in a..b` for
  continuous integrands). The Rocq section variables become explicit hypotheses.

  MATHLIB IDENTIFICATIONS. `pathint (arc R) (arc' R) f 0 (2π)` is `∮ z in C(0, R), f z`
  (`CPathIntegral.pathint_arc_eq_circleIntegral`), so the theorem is mathlib's
  `DiffContOnCl.circleIntegral_sub_inv_smul` at `w = 0`
  (`cauchy_integral_formula_circleIntegral`, proved along the Rocq route, and
  `cauchy_integral_formula_mathlib`, proved from mathlib; mathlib also covers every `w` in the
  disc and an off-countable exceptional set). `M R = 2π F 0` is the mean value property
  (`M_eq_two_pi_mul`).

  FINDINGS. All true as stated, not vacuous. The hypotheses `HF`, `HFp`, `Harc_uc` are
  redundant: an entire `F` is continuous, its derivative is entire (so continuous), and
  `Harc_uc` follows from continuity of `Fp` by uniform continuity on a compact rectangle
  (`Harc_uc_of_continuous`); `cauchy_integral_formula_of_differentiable` assumes only
  `Differentiable ℂ F`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPrimitive
import TDLean.Spectral.CMeanValue
import TDLean.Spectral.CLeibniz
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.UniformSpace.HeineCantor

namespace TDLean.Spectral.CCauchyFormula

open Complex Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CSegInt TDLean.Spectral.CTriangle TDLean.Spectral.CLeibniz

/-! ## Small field / geometry helpers -/

/-- ORACLE: spectral-theory/CCauchyFormula.v : Cmul_eq0_l. -/
theorem Cmul_eq0_l (a b : ℂ) (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  (mul_eq_zero.1 h).resolve_left ha

/-- ORACLE: spectral-theory/CCauchyFormula.v : RtoC_neq0. -/
theorem RtoC_neq0 (r : ℝ) (hr : r ≠ 0) : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr

/-- ORACLE: spectral-theory/CCauchyFormula.v : Ci_neq0. -/
theorem Ci_neq0 : I ≠ 0 := I_ne_zero

/-- The unit vector `⟨cos t, sin t⟩`. -/
noncomputable def cs (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩

theorem cs_eq_exp (t : ℝ) : cs t = exp (t * I) := CMeanValue.cos_sin_eq_exp t

/-- ORACLE: spectral-theory/CCauchyFormula.v : Ccont_cossin. -/
theorem Ccont_cossin : Continuous cs := by
  rw [show cs = fun t : ℝ => exp (t * I) from funext cs_eq_exp]; fun_prop

/-- ORACLE: spectral-theory/CCauchyFormula.v : Cmod_cossin. -/
theorem Cmod_cossin (t : ℝ) : ‖cs t‖ = 1 := by
  rw [cs_eq_exp, norm_exp_ofReal_mul_I]

/-- ORACLE: spectral-theory/CCauchyFormula.v : arc_diff. -/
theorem arc_diff (r r0 t : ℝ) : arc r t - arc r0 t = ((r - r0 : ℝ) : ℂ) * cs t := by
  apply Complex.ext <;> simp [arc, cs] <;> ring

/-- ORACLE: spectral-theory/CCauchyFormula.v : seg_arc. -/
theorem seg_arc (r r0 t s : ℝ) : seg (arc r0 t) (arc r t) s = arc (r0 + s * (r - r0)) t := by
  apply Complex.ext <;> simp [seg, arc] <;> ring

theorem arc'_eq (r t : ℝ) : arc' r t = (r : ℂ) * I * cs t := by
  apply Complex.ext <;> simp [arc', cs]

theorem arc_zero (u : ℝ) : arc 0 u = 0 := by apply Complex.ext <;> simp [arc]

theorem continuous_arc (r : ℝ) : Continuous (arc r) := by
  rw [arc_eq_circleMap]; exact continuous_circleMap 0 r

theorem continuous_comp_arc {F : ℂ → ℂ} (HF : CcontC F) (r : ℝ) :
    Continuous fun t => F (arc r t) :=
  (Ccont_iff _).1 (HF _ ((Ccont_iff _).2 (continuous_arc r)))

/-! ## The mean value function and its derivative -/

/-- ORACLE: spectral-theory/CCauchyFormula.v : Fphi. -/
noncomputable def Fphi (F : ℂ → ℂ) (r t : ℝ) : ℂ := F (arc r t)

/-- ORACLE: spectral-theory/CCauchyFormula.v : Fdphi. -/
noncomputable def Fdphi (Fp : ℂ → ℂ) (r t : ℝ) : ℂ := Fp (arc r t) * cs t

/-- ORACLE: spectral-theory/CCauchyFormula.v : Hdphi_cont. -/
theorem Hdphi_cont {Fp : ℂ → ℂ} (HFp : CcontC Fp) (r : ℝ) : Continuous (Fdphi Fp r) :=
  (continuous_comp_arc HFp r).mul Ccont_cossin

/-- ORACLE: spectral-theory/CCauchyFormula.v : M. `M(r) = ∫₀^{2π} F(re^{iθ}) dθ`. -/
noncomputable def M (F : ℂ → ℂ) (r : ℝ) : ℂ := Cintf (Fphi F r) 0 (2 * Real.pi)

/-- ORACLE: spectral-theory/CCauchyFormula.v : Mder. `∫₀^{2π} F'(re^{iθ}) e^{iθ} dθ`. -/
noncomputable def Mder (Fp : ℂ → ℂ) (r : ℝ) : ℂ := Cintf (Fdphi Fp r) 0 (2 * Real.pi)

theorem M_eq {F : ℂ → ℂ} (HF : CcontC F) (r : ℝ) :
    M F r = ∫ t in (0 : ℝ)..2 * Real.pi, F (arc r t) :=
  Cintf_eq ((Ccont_iff _).2 (continuous_comp_arc HF r)) _ _

theorem Mder_eq {Fp : ℂ → ℂ} (HFp : CcontC Fp) (r : ℝ) :
    Mder Fp r = ∫ t in (0 : ℝ)..2 * Real.pi, Fp (arc r t) * cs t :=
  Cintf_eq ((Ccont_iff _).2 (Hdphi_cont HFp r)) _ _

/-- The Rocq section hypothesis `Harc_uc`. -/
def ArcUC (Fp : ℂ → ℂ) : Prop :=
  ∀ r0 eps : ℝ, 0 < eps → ∃ del, 0 < del ∧ ∀ rho t : ℝ, 0 ≤ t ∧ t ≤ 2 * Real.pi →
    |rho - r0| < del → ‖Fp (arc rho t) - Fp (arc r0 t)‖ < eps

/-- `Harc_uc` holds for every continuous `Fp` (uniform continuity on a compact rectangle). -/
theorem Harc_uc_of_continuous {Fp : ℂ → ℂ} (hFp : Continuous Fp) : ArcUC Fp := by
  intro r0 eps heps
  set K : Set (ℝ × ℝ) := Icc (r0 - 1) (r0 + 1) ×ˢ Icc 0 (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hg : Continuous fun p : ℝ × ℝ => Fp (arc p.1 p.2) := by
    have : (fun p : ℝ × ℝ => arc p.1 p.2) = fun p => (p.1 : ℂ) * exp (p.2 * I) := by
      funext p; rw [arc_eq_circleMap, circleMap_zero]
    exact hFp.comp (by rw [this]; fun_prop)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg.continuousOn) eps heps
  refine ⟨min δ 1, lt_min hδ one_pos, fun rho t ht hr => ?_⟩
  have hr' := lt_min_iff.1 hr
  have h1 : (rho, t) ∈ K := ⟨⟨by linarith [(abs_lt.1 hr'.2).1], by
    linarith [(abs_lt.1 hr'.2).2]⟩, ht⟩
  have h2 : (r0, t) ∈ K := ⟨⟨by linarith, by linarith⟩, ht⟩
  have := h _ h1 _ h2 (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    exact max_lt hr'.1 hδ)
  rwa [dist_eq_norm] at this

section Cauchy

variable {F Fp : ℂ → ℂ}

/-- ORACLE: spectral-theory/CCauchyFormula.v : Fdphi_unif. The uniform first-order estimate
(the hypothesis `Unif` of `CLeibniz`). -/
theorem Fdphi_unif (HFp : CcontC Fp) (HFhol : ∀ z, HasDerivAt F (Fp z) z)
    (Harc_uc : ArcUC Fp) (r0 eps : ℝ) (heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ r t : ℝ, 0 ≤ t ∧ t ≤ 2 * Real.pi → |r - r0| < del →
      ‖Fphi F r t - Fphi F r0 t - Fdphi Fp r0 t * ((r - r0 : ℝ) : ℂ)‖ ≤ eps * |r - r0| := by
  obtain ⟨del, hdel, huc⟩ := Harc_uc r0 (eps / 2) (by linarith)
  refine ⟨del, hdel, fun r t ht hr => ?_⟩
  set a := arc r0 t
  set b := arc r t
  have hFTC : F b - F a = edge Fp a b := (CGoursatFTC.seg_FTC F Fp a b HFhol).symm
  have hlin : Fdphi Fp r0 t * ((r - r0 : ℝ) : ℂ) = Fp a * (b - a) := by
    simp only [Fdphi, a, b, arc_diff]; ring
  have hc := continuous_seg_of_CcontC HFp a b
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
      _ < del := by simpa using hr
  · simp only [a, b]
    rw [arc_diff, norm_mul, Cmod_cossin, norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg (r - r0)]

/-- ORACLE: spectral-theory/CCauchyFormula.v : M_deriv. `M` is differentiable with
derivative `Mder`, componentwise. -/
theorem M_deriv (HF : CcontC F) (HFp : CcontC Fp) (HFhol : ∀ z, HasDerivAt F (Fp z) z)
    (Harc_uc : ArcUC Fp) (r0 : ℝ) :
    HasDerivAt (fun r => (M F r).re) (Mder Fp r0).re r0 ∧
      HasDerivAt (fun r => (M F r).im) (Mder Fp r0).im r0 := by
  have hM : (fun r => M F r) = Ig (Fphi F) 0 (2 * Real.pi) := funext fun r => M_eq HF r
  have hJ : Mder Fp r0 = Jg (Fdphi Fp) 0 (2 * Real.pi) r0 := Mder_eq HFp r0
  have h := leibniz_deriv (phi := Fphi F) (dphi := Fdphi Fp) (a := 0) (b := 2 * Real.pi)
    (r0 := r0) Real.two_pi_pos.le
    (fun r => continuous_comp_arc HF r) (Hdphi_cont HFp r0)
    (fun eps heps => by
      obtain ⟨del, hdel, h⟩ := Fdphi_unif HFp HFhol Harc_uc r0 eps heps
      exact ⟨del, hdel, fun r t h1 h2 hr => h r t ⟨h1, h2⟩ hr⟩)
  rw [hJ]
  exact ⟨by simpa [← hM] using h.1, by simpa [← hM] using h.2⟩

/-- `M` is differentiable over `ℂ`-values with derivative `Mder`. -/
theorem hasDerivAt_M (HF : CcontC F) (HFp : CcontC Fp) (HFhol : ∀ z, HasDerivAt F (Fp z) z)
    (Harc_uc : ArcUC Fp) (r0 : ℝ) : HasDerivAt (M F) (Mder Fp r0) r0 :=
  (CPathFTC.hasDerivAt_iff_re_im _ _ _).2 (M_deriv HF HFp HFhol Harc_uc r0)

/-- ORACLE: spectral-theory/CCauchyFormula.v : Mder_zero. -/
theorem Mder_zero (HFp : CcontC Fp) (HFhol : ∀ z, HasDerivAt F (Fp z) z) (r : ℝ)
    (hr : 0 < r) : Mder Fp r = 0 := by
  have hcont : Continuous fun u => Fp (arc r u) * arc' r u := by
    simp only [arc'_eq]
    exact (continuous_comp_arc HFp r).mul (continuous_const.mul Ccont_cossin)
  have h0 := CMeanValue.circint_Fp_zero F Fp HFhol r hcont
  rw [pathint_eq ((Ccont_iff _).2 hcont)] at h0
  have e : (fun u => Fp (arc r u) * arc' r u) = fun u => ((r : ℂ) * I) * Fdphi Fp r u := by
    funext u; simp only [arc'_eq, Fdphi]; ring
  rw [e, Cintf_cmul_l ((r : ℂ) * I) (Fdphi Fp r),
    show (∫ u in (0 : ℝ)..2 * Real.pi, Fdphi Fp r u) = Mder Fp r from (Mder_eq HFp r).symm] at h0
  exact Cmul_eq0_l _ _ (mul_ne_zero (RtoC_neq0 r hr.ne') Ci_neq0) h0

/-- ORACLE: spectral-theory/CCauchyFormula.v : M_const. -/
theorem M_const (HF : CcontC F) (HFp : CcontC Fp) (HFhol : ∀ z, HasDerivAt F (Fp z) z)
    (Harc_uc : ArcUC Fp) (R : ℝ) (hR : 0 < R) : M F R = M F 0 := by
  have hd := M_deriv HF HFp HFhol Harc_uc
  apply Complex.ext
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => (M F r).re)
      (fun r => (Mder Fp r).re) hR
      (fun r _ => (hd r).1.continuousAt.continuousWithinAt) fun r _ => (hd r).1
    rw [Mder_zero HFp HFhol c hc.1, zero_re, eq_comm, div_eq_zero_iff] at hslope
    rcases hslope with h | h
    · linarith
    · exact absurd h (by linarith)
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => (M F r).im)
      (fun r => (Mder Fp r).im) hR
      (fun r _ => (hd r).2.continuousAt.continuousWithinAt) fun r _ => (hd r).2
    rw [Mder_zero HFp HFhol c hc.1, zero_im, eq_comm, div_eq_zero_iff] at hslope
    rcases hslope with h | h
    · linarith
    · exact absurd h (by linarith)

/-- ORACLE: spectral-theory/CCauchyFormula.v : meanval0. -/
theorem meanval0 : M F 0 = ((2 * Real.pi : ℝ) : ℂ) * F 0 := by
  have e : Fphi F 0 = fun _ => F 0 := funext fun u => by simp [Fphi, arc_zero]
  rw [M, e, CWinding.Cintf_const_ab_Cintf, sub_zero]

/-- The mean value property: `∫₀^{2π} F(Re^{iθ}) dθ = 2π F(0)`. -/
theorem M_eq_two_pi_mul (HF : CcontC F) (HFp : CcontC Fp) (HFhol : ∀ z, HasDerivAt F (Fp z) z)
    (Harc_uc : ArcUC Fp) (R : ℝ) (hR : 0 < R) : M F R = ((2 * Real.pi : ℝ) : ℂ) * F 0 := by
  rw [M_const HF HFp HFhol Harc_uc R hR, meanval0]

/-- ORACLE: spectral-theory/CCauchyFormula.v : winding_F_over_z. -/
theorem winding_F_over_z (HF : CcontC F) (R : ℝ) (hR : 0 < R)
    (_Hpf : Ccont fun u => F (arc R u) * (arc R u)⁻¹ * arc' R u) :
    pathint (arc R) (arc' R) (fun z => F z * z⁻¹) 0 (2 * Real.pi) = I * M F R := by
  have e : (fun u => F (arc R u) * (arc R u)⁻¹ * arc' R u) = fun u => I * Fphi F R u := by
    funext u
    rw [mul_assoc, CWinding.arc_over_id R u hR, Fphi, mul_comm]
  have hc : Continuous fun u => I * Fphi F R u := continuous_const.mul (continuous_comp_arc HF R)
  rw [pathint, e, Cintf_eq ((Ccont_iff _).2 hc), Cintf_cmul_l I (Fphi F R),
    M_eq HF]
  rfl

/-- ORACLE: spectral-theory/CCauchyFormula.v : cauchy_integral_formula.
`∫₀^{2π} F(arc R u) (arc R u)⁻¹ arc' R u du = 2πi · F(0)` (Rocq `mkC 0 (2π)`). -/
theorem cauchy_integral_formula (HF : CcontC F) (HFp : CcontC Fp)
    (HFhol : ∀ z, HasDerivAt F (Fp z) z) (Harc_uc : ArcUC Fp) (R : ℝ) (hR : 0 < R)
    (Hpf : Ccont fun u => F (arc R u) * (arc R u)⁻¹ * arc' R u) :
    pathint (arc R) (arc' R) (fun z => F z * z⁻¹) 0 (2 * Real.pi) = ⟨0, 2 * Real.pi⟩ * F 0 := by
  rw [winding_F_over_z HF R hR Hpf, M_const HF HFp HFhol Harc_uc R hR, meanval0, ← mul_assoc]
  congr 1
  apply Complex.ext <;> simp

end Cauchy

/-! ## Without the redundant hypotheses; mathlib's form -/

/-- `cauchy_integral_formula` for every entire `F`: `HF`, `HFp`, `Harc_uc` and `Hpf` are
consequences of `Differentiable ℂ F`. -/
theorem cauchy_integral_formula_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (R : ℝ) (hR : 0 < R) :
    pathint (arc R) (arc' R) (fun z => F z * z⁻¹) 0 (2 * Real.pi) = ⟨0, 2 * Real.pi⟩ * F 0 := by
  have hd : Continuous (deriv F) :=
    (differentiableOn_univ.1 (hF.differentiableOn.deriv isOpen_univ)).continuous
  have hpf : Continuous fun u => F (arc R u) * (arc R u)⁻¹ * arc' R u := by
    have e : (fun u => F (arc R u) * (arc R u)⁻¹ * arc' R u) = fun u => I * F (arc R u) := by
      funext u; rw [mul_assoc, CWinding.arc_over_id R u hR, mul_comm]
    rw [e]; exact continuous_const.mul (hF.continuous.comp (continuous_arc R))
  exact cauchy_integral_formula (CcontC_of_continuous hF.continuous) (CcontC_of_continuous hd)
    (fun z => (hF z).hasDerivAt) (Harc_uc_of_continuous hd) R hR ((Ccont_iff _).2 hpf)

/-- The Rocq route in mathlib's notation: `∮ z in C(0, R), F z * z⁻¹ = 2πi F(0)`. -/
theorem cauchy_integral_formula_circleIntegral {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (R : ℝ) (hR : 0 < R) : (∮ z in C(0, R), F z * z⁻¹) = 2 * Real.pi * I * F 0 := by
  have hpf : Continuous fun u => F (arc R u) * (arc R u)⁻¹ * arc' R u := by
    have e : (fun u => F (arc R u) * (arc R u)⁻¹ * arc' R u) = fun u => I * F (arc R u) := by
      funext u; rw [mul_assoc, CWinding.arc_over_id R u hR, mul_comm]
    rw [e]; exact continuous_const.mul (hF.continuous.comp (continuous_arc R))
  rw [← pathint_arc_eq_circleIntegral R _ hpf, cauchy_integral_formula_of_differentiable hF R hR]
  congr 1
  apply Complex.ext <;> simp

/-- mathlib's Cauchy integral formula (`DiffContOnCl.circleIntegral_sub_inv_smul`) at the
centre gives the same value. -/
theorem cauchy_integral_formula_mathlib {F : ℂ → ℂ} (hF : Differentiable ℂ F) (R : ℝ)
    (hR : 0 < R) : (∮ z in C(0, R), F z * z⁻¹) = 2 * Real.pi * I * F 0 := by
  have := hF.diffContOnCl.circleIntegral_sub_inv_smul (c := 0) (R := R) (w := 0)
    (Metric.mem_ball_self hR)
  simpa [smul_eq_mul, mul_comm] using this

end TDLean.Spectral.CCauchyFormula
