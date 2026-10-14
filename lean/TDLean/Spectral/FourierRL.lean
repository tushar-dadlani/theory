/-
  TDLean.Spectral.FourierRL

  ORACLE: spectral-theory/FourierRL.v

  WHAT IS PROVED. The Riemann–Lebesgue lemma for C¹ functions on a compact interval, by
  integration by parts. For `g` with a continuous derivative (`C1_fun`) and `λ ≠ 0`, with
  `H(t) = -λ⁻¹ g(t) cos(λt)`:
  * `H_deriv`: `H' = g · sin(λ·) - λ⁻¹ g' · cos(λ·)`; `RL_ibp`: the FTC identity for it;
  * `RL_bound`: `|∫_a^b g(t) sin(λt) dt| ≤ (|g a| + |g b| + ∫_a^b |g'|) / |λ|` for `a ≤ b`;
  * `RL_cv`: `∫_a^b g(t) sin((n + ½) t) dt → 0` as `n → ∞` (`n : ℕ`);
  * `RL_tendsto_atTop` (added): the same along real `λ → +∞`.

  IDENTIFICATIONS WITH MATHLIB. The Coq record `C1_fun` (differentiable everywhere with
  continuous derivative) is `ContDiff ℝ 1` (`C1_fun.contDiff`, `C1_fun.ofContDiff`). Coq
  `RiemannInt` over `[a, b]` is `∫ t in a..b`; the Coq integrability lemmas `ri_*` become
  `IntervalIntegrable` facts. Mathlib's general Riemann–Lebesgue lemma
  (`tendsto_integral_exp_inner_smul_cocompact`, for L¹ functions and the complex exponential)
  subsumes `RL_cv`; the proof here is the elementary C¹ one of the Coq file.

  FINDINGS. All 16 Coq results are true and are ported with the same statements. The Coq
  hypothesis `prd` (Riemann integrability of `|g'|`) of `RL_cv` is automatic (`g'` is
  continuous) and is dropped; `Hab : a ≤ b` is kept (it is used only to fix the orientation
  of the bound — `RL_cv` itself holds for any `a, b` by symmetry).
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace TDLean.Spectral.FourierRL

open Real Filter Topology MeasureTheory intervalIntegral

/-- The Coq stdlib record `C1_fun`: a function differentiable everywhere whose derivative is
continuous. -/
structure C1_fun where
  c1 : ℝ → ℝ
  diff0 : Differentiable ℝ c1
  cont1 : Continuous (deriv c1)

/-- `C1_fun` is exactly a `ContDiff ℝ 1` function. -/
theorem C1_fun.contDiff (g : C1_fun) : ContDiff ℝ 1 g.c1 :=
  contDiff_one_iff_deriv.mpr ⟨g.diff0, g.cont1⟩

/-- Every `ContDiff ℝ 1` function is a `C1_fun`. -/
def C1_fun.ofContDiff (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) : C1_fun :=
  ⟨f, (contDiff_one_iff_deriv.mp hf).1, (contDiff_one_iff_deriv.mp hf).2⟩

/-- ORACLE: spectral-theory/FourierRL.v : lam_mult_deriv. -/
theorem lam_mult_deriv (lam t : ℝ) : HasDerivAt (fun x => lam * x) lam t := by
  simpa using (hasDerivAt_id t).const_mul lam

/-- ORACLE: spectral-theory/FourierRL.v : cos_lam_deriv. -/
theorem cos_lam_deriv (lam t : ℝ) :
    HasDerivAt (fun x => cos (lam * x)) (-sin (lam * t) * lam) t :=
  (lam_mult_deriv lam t).cos

/-- ORACLE: spectral-theory/FourierRL.v : H_deriv.
`d/dt [-λ⁻¹ g(t) cos(λt)] = g(t) sin(λt) - λ⁻¹ g'(t) cos(λt)`. -/
theorem H_deriv (g : C1_fun) (lam t : ℝ) (hlam : lam ≠ 0) :
    HasDerivAt (fun x => -lam⁻¹ * (g.c1 x * cos (lam * x)))
      (g.c1 t * sin (lam * t) - lam⁻¹ * (deriv g.c1 t * cos (lam * t))) t := by
  have h := (((g.diff0 t).hasDerivAt).mul (cos_lam_deriv lam t)).const_mul (-lam⁻¹)
  convert h using 1
  field_simp
  ring

/-- ORACLE: spectral-theory/FourierRL.v : lam_mult_cont. -/
theorem lam_mult_cont (lam : ℝ) : Continuous fun t : ℝ => lam * t := by fun_prop

/-- ORACLE: spectral-theory/FourierRL.v : sin_lam_cont. -/
theorem sin_lam_cont (lam : ℝ) : Continuous fun t : ℝ => sin (lam * t) := by fun_prop

/-- ORACLE: spectral-theory/FourierRL.v : cos_lam_cont. -/
theorem cos_lam_cont (lam : ℝ) : Continuous fun t : ℝ => cos (lam * t) := by fun_prop

/-- ORACLE: spectral-theory/FourierRL.v : Hval_cont. -/
theorem Hval_cont (g : C1_fun) (lam : ℝ) :
    Continuous fun t => g.c1 t * sin (lam * t) - lam⁻¹ * (deriv g.c1 t * cos (lam * t)) := by
  have := g.diff0.continuous
  have := g.cont1
  fun_prop

/-- ORACLE: spectral-theory/FourierRL.v : Hc1.
The bundled C¹ function `H = -λ⁻¹ g cos(λ·)`. -/
noncomputable def Hc1 (g : C1_fun) (lam : ℝ) (hlam : lam ≠ 0) : C1_fun where
  c1 := fun t => -lam⁻¹ * (g.c1 t * cos (lam * t))
  diff0 := fun t => (H_deriv g lam t hlam).differentiableAt
  cont1 := by
    have : deriv (fun t => -lam⁻¹ * (g.c1 t * cos (lam * t))) =
        fun t => g.c1 t * sin (lam * t) - lam⁻¹ * (deriv g.c1 t * cos (lam * t)) :=
      funext fun t => (H_deriv g lam t hlam).deriv
    rw [this]; exact Hval_cont g lam

/-- ORACLE: spectral-theory/FourierRL.v : RL_ibp.
The integration-by-parts identity
`∫_a^b (g sin(λ·) - λ⁻¹ g' cos(λ·)) = H(b) - H(a)`. -/
theorem RL_ibp (g : C1_fun) (lam a b : ℝ) (hlam : lam ≠ 0) :
    ∫ t in a..b, (g.c1 t * sin (lam * t) - lam⁻¹ * (deriv g.c1 t * cos (lam * t))) =
      -lam⁻¹ * (g.c1 b * cos (lam * b)) - -lam⁻¹ * (g.c1 a * cos (lam * a)) :=
  integral_eq_sub_of_hasDerivAt (fun t _ => H_deriv g lam t hlam)
    ((Hval_cont g lam).intervalIntegrable a b)

/-- ORACLE: spectral-theory/FourierRL.v : ri_gdcos. -/
theorem ri_gdcos (g : C1_fun) (lam a b : ℝ) (_hab : a ≤ b) :
    IntervalIntegrable (fun t => deriv g.c1 t * cos (lam * t)) volume a b :=
  (g.cont1.mul (cos_lam_cont lam)).intervalIntegrable a b

/-- ORACLE: spectral-theory/FourierRL.v : ri_Hplus. -/
theorem ri_Hplus (g : C1_fun) (lam a b : ℝ) (_hab : a ≤ b) :
    IntervalIntegrable
      (fun x => g.c1 x * sin (lam * x) + (-lam⁻¹) * (deriv g.c1 x * cos (lam * x))) volume a b := by
  have := g.diff0.continuous
  have := g.cont1
  exact Continuous.intervalIntegrable (by fun_prop) a b

/-- ORACLE: spectral-theory/FourierRL.v : ri_Hminus. -/
theorem ri_Hminus (g : C1_fun) (lam a b : ℝ) (_hab : a ≤ b) :
    IntervalIntegrable
      (fun t => g.c1 t * sin (lam * t) - lam⁻¹ * (deriv g.c1 t * cos (lam * t))) volume a b :=
  (Hval_cont g lam).intervalIntegrable a b

/-- ORACLE: spectral-theory/FourierRL.v : ri_absgdcos. -/
theorem ri_absgdcos (g : C1_fun) (lam a b : ℝ) (_hab : a ≤ b) :
    IntervalIntegrable (fun t => |deriv g.c1 t * cos (lam * t)|) volume a b :=
  ((g.cont1.mul (cos_lam_cont lam)).abs).intervalIntegrable a b

/-- ORACLE: spectral-theory/FourierRL.v : Hbody_bound.
`|-λ⁻¹ g(x) cos(λx)| ≤ |g(x)| / |λ|`. -/
theorem Hbody_bound (g : C1_fun) (lam x : ℝ) (hlam : lam ≠ 0) :
    |-lam⁻¹ * (g.c1 x * cos (lam * x))| ≤ |g.c1 x| / |lam| := by
  rw [abs_mul, abs_neg, abs_inv, abs_mul, div_eq_inv_mul]
  have : 0 < |lam|⁻¹ := inv_pos.mpr (abs_pos.mpr hlam)
  gcongr
  calc |g.c1 x| * |cos (lam * x)| ≤ |g.c1 x| * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
    _ = |g.c1 x| := mul_one _

/-- ORACLE: spectral-theory/FourierRL.v : RL_bound.
`|∫_a^b g(t) sin(λt) dt| ≤ (|g a| + |g b| + ∫_a^b |g'|) / |λ|` for `λ ≠ 0`, `a ≤ b`. -/
theorem RL_bound (g : C1_fun) (lam a b : ℝ) (hlam : lam ≠ 0) (hab : a ≤ b) :
    |∫ t in a..b, g.c1 t * sin (lam * t)| ≤
      (|g.c1 a| + |g.c1 b| + ∫ t in a..b, |deriv g.c1 t|) / |lam| := by
  have hgc := g.diff0.continuous
  have hla : 0 < |lam| := abs_pos.mpr hlam
  have i1 : IntervalIntegrable (fun t => g.c1 t * sin (lam * t)) volume a b :=
    (hgc.mul (sin_lam_cont lam)).intervalIntegrable a b
  have i2 := ri_gdcos g lam a b hab
  have hibp := RL_ibp g lam a b hlam
  rw [integral_sub i1 (i2.const_mul _), intervalIntegral.integral_const_mul] at hibp
  have hval : ∫ t in a..b, g.c1 t * sin (lam * t) =
      (-lam⁻¹ * (g.c1 b * cos (lam * b)) - -lam⁻¹ * (g.c1 a * cos (lam * a))) +
        lam⁻¹ * ∫ t in a..b, deriv g.c1 t * cos (lam * t) := by
    rw [← hibp]; ring
  have hint : |∫ t in a..b, deriv g.c1 t * cos (lam * t)| ≤ ∫ t in a..b, |deriv g.c1 t| := by
    refine (abs_integral_le_integral_abs hab).trans ?_
    refine integral_mono_on hab (ri_absgdcos g lam a b hab)
      (g.cont1.abs.intervalIntegrable a b) fun x _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  rw [hval]
  calc _ ≤ |-lam⁻¹ * (g.c1 b * cos (lam * b))| + |-lam⁻¹ * (g.c1 a * cos (lam * a))| +
          |lam⁻¹ * ∫ t in a..b, deriv g.c1 t * cos (lam * t)| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ |g.c1 b| / |lam| + |g.c1 a| / |lam| + |lam|⁻¹ * ∫ t in a..b, |deriv g.c1 t| := by
        gcongr
        · exact Hbody_bound g lam b hlam
        · exact Hbody_bound g lam a hlam
        · rw [abs_mul, abs_inv]
          exact mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (abs_nonneg _))
    _ = _ := by field_simp; ring

/-- ORACLE: spectral-theory/FourierRL.v : ri_gsin. -/
theorem ri_gsin (g : C1_fun) (lam a b : ℝ) (_hab : a ≤ b) :
    IntervalIntegrable (fun t => g.c1 t * sin (lam * t)) volume a b :=
  (g.diff0.continuous.mul (sin_lam_cont lam)).intervalIntegrable a b

/-- ORACLE: spectral-theory/FourierRL.v : RL_cv.
Riemann–Lebesgue (C¹ form): `∫_a^b g(t) sin((n + ½) t) dt → 0` as `n → ∞`. The Coq
hypothesis that `|g'|` is Riemann-integrable is automatic and omitted. -/
theorem RL_cv (g : C1_fun) (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun n : ℕ => ∫ t in a..b, g.c1 t * sin (((n : ℝ) + 2⁻¹) * t)) atTop (𝓝 0) := by
  set C := |g.c1 a| + |g.c1 b| + ∫ t in a..b, |deriv g.c1 t|
  have hlim : Tendsto (fun n : ℕ => C / ((n : ℝ) + 2⁻¹)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm (fun n => ?_) hlim
  have hpos : (0 : ℝ) < (n : ℝ) + 2⁻¹ := by positivity
  have := RL_bound g ((n : ℝ) + 2⁻¹) a b hpos.ne' hab
  rwa [abs_of_pos hpos] at this

/-- Riemann–Lebesgue along real frequencies: `∫_a^b g(t) sin(λt) dt → 0` as `λ → +∞`. -/
theorem RL_tendsto_atTop (g : C1_fun) (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun lam : ℝ => ∫ t in a..b, g.c1 t * sin (lam * t)) atTop (𝓝 0) := by
  set C := |g.c1 a| + |g.c1 b| + ∫ t in a..b, |deriv g.c1 t|
  have hlim : Tendsto (fun lam : ℝ => C / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  have := RL_bound g lam a b hlam.ne' hab
  rwa [abs_of_pos hlam] at this

end TDLean.Spectral.FourierRL
