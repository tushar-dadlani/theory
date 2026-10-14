/-
  TDLean.Spectral.FourierRLcos

  ORACLE: spectral-theory/FourierRLcos.v

  WHAT IS PROVED. The cosine half of the C¹ Riemann–Lebesgue lemma, by integration by parts
  with `H(t) = λ⁻¹ g(t) sin(λt)`:
  * `H_deriv_c`: `H' = g · cos(λ·) + λ⁻¹ g' · sin(λ·)`; `RL_ibp_c`: the FTC identity for it;
  * `RL_bound_c`: `|∫_a^b g(t) cos(λt) dt| ≤ (|g a| + |g b| + ∫_a^b |g'|) / |λ|` for `a ≤ b`;
  * `RL_cos_cv`: `∫_a^b g(t) cos((n + ½) t) dt → 0` as `n → ∞` (`n : ℕ`);
  * `RL_cos_tendsto_atTop` (added): the same along real `λ → +∞`.

  IDENTIFICATIONS WITH MATHLIB. `C1_fun` is `FourierRL.C1_fun` (`= ContDiff ℝ 1`, see
  `FourierRL.C1_fun.contDiff`); Coq `derive (c1 g) (diff0 g)` is `deriv g.c1`; Coq
  `RiemannInt` over `[a, b]` is `∫ t in a..b` (`RiemannInt.RiemannInt_eq`), and the
  integrability lemmas `ri_*` become `IntervalIntegrable` facts; `derivable_pt_lim` is
  `HasDerivAt` (`CoqReals.derivable_pt_lim_iff`); `Un_cv` is `Tendsto … atTop (𝓝 ·)`.

  FINDINGS. All 11 Coq results are true and ported with the same statements (and the
  definition `Hc1_c`). As in `FourierRL.RL_cv`, the hypothesis `prd` of `RL_cos_cv`
  (Riemann integrability of `|g'|`) is automatic and dropped. Axioms: L1.
-/
import TDLean.Spectral.FourierRL

namespace TDLean.Spectral.FourierRLcos

open Real Filter Topology MeasureTheory intervalIntegral
open TDLean.Spectral.FourierRL

/-- ORACLE: spectral-theory/FourierRLcos.v : sin_lam_deriv.
`d/dt sin(λt) = cos(λt)·λ`. -/
theorem sin_lam_deriv (lam t : ℝ) :
    HasDerivAt (fun x => sin (lam * x)) (cos (lam * t) * lam) t :=
  (lam_mult_deriv lam t).sin

/-- ORACLE: spectral-theory/FourierRLcos.v : H_deriv_c.
`d/dt [λ⁻¹ g(t) sin(λt)] = g(t) cos(λt) + λ⁻¹ g'(t) sin(λt)`. -/
theorem H_deriv_c (g : C1_fun) (lam t : ℝ) (hlam : lam ≠ 0) :
    HasDerivAt (fun x => lam⁻¹ * (g.c1 x * sin (lam * x)))
      (g.c1 t * cos (lam * t) + lam⁻¹ * (deriv g.c1 t * sin (lam * t))) t := by
  have h := (((g.diff0 t).hasDerivAt).mul (sin_lam_deriv lam t)).const_mul lam⁻¹
  convert h using 1
  field_simp
  ring

/-- ORACLE: spectral-theory/FourierRLcos.v : Hval_cont_c. -/
theorem Hval_cont_c (g : C1_fun) (lam : ℝ) :
    Continuous fun t => g.c1 t * cos (lam * t) + lam⁻¹ * (deriv g.c1 t * sin (lam * t)) := by
  have := g.diff0.continuous
  have := g.cont1
  fun_prop

/-- ORACLE: spectral-theory/FourierRLcos.v : Hc1_c.
The bundled C¹ function `H = λ⁻¹ g sin(λ·)`. -/
noncomputable def Hc1_c (g : C1_fun) (lam : ℝ) (hlam : lam ≠ 0) : C1_fun where
  c1 := fun t => lam⁻¹ * (g.c1 t * sin (lam * t))
  diff0 := fun t => (H_deriv_c g lam t hlam).differentiableAt
  cont1 := by
    have : deriv (fun t => lam⁻¹ * (g.c1 t * sin (lam * t))) =
        fun t => g.c1 t * cos (lam * t) + lam⁻¹ * (deriv g.c1 t * sin (lam * t)) :=
      funext fun t => (H_deriv_c g lam t hlam).deriv
    rw [this]; exact Hval_cont_c g lam

/-- ORACLE: spectral-theory/FourierRLcos.v : RL_ibp_c.
`∫_a^b (g cos(λ·) + λ⁻¹ g' sin(λ·)) = H(b) - H(a)`. -/
theorem RL_ibp_c (g : C1_fun) (lam a b : ℝ) (hlam : lam ≠ 0) :
    ∫ t in a..b, (g.c1 t * cos (lam * t) + lam⁻¹ * (deriv g.c1 t * sin (lam * t))) =
      lam⁻¹ * (g.c1 b * sin (lam * b)) - lam⁻¹ * (g.c1 a * sin (lam * a)) :=
  integral_eq_sub_of_hasDerivAt (fun t _ => H_deriv_c g lam t hlam)
    ((Hval_cont_c g lam).intervalIntegrable a b)

/-- ORACLE: spectral-theory/FourierRLcos.v : ri_gdsin. -/
theorem ri_gdsin (g : C1_fun) (lam a b : ℝ) (_hab : a ≤ b) :
    IntervalIntegrable (fun t => deriv g.c1 t * sin (lam * t)) volume a b :=
  (g.cont1.mul (sin_lam_cont lam)).intervalIntegrable a b

/-- ORACLE: spectral-theory/FourierRLcos.v : ri_gcos. -/
theorem ri_gcos (g : C1_fun) (lam a b : ℝ) (_hab : a ≤ b) :
    IntervalIntegrable (fun t => g.c1 t * cos (lam * t)) volume a b :=
  (g.diff0.continuous.mul (cos_lam_cont lam)).intervalIntegrable a b

/-- ORACLE: spectral-theory/FourierRLcos.v : ri_Hbody_c. -/
theorem ri_Hbody_c (g : C1_fun) (lam a b : ℝ) (_hab : a ≤ b) :
    IntervalIntegrable
      (fun t => g.c1 t * cos (lam * t) + lam⁻¹ * (deriv g.c1 t * sin (lam * t))) volume a b :=
  (Hval_cont_c g lam).intervalIntegrable a b

/-- ORACLE: spectral-theory/FourierRLcos.v : ri_absgdsin. -/
theorem ri_absgdsin (g : C1_fun) (lam a b : ℝ) (_hab : a ≤ b) :
    IntervalIntegrable (fun t => |deriv g.c1 t * sin (lam * t)|) volume a b :=
  ((g.cont1.mul (sin_lam_cont lam)).abs).intervalIntegrable a b

/-- ORACLE: spectral-theory/FourierRLcos.v : Hbody_bound_c.
`|λ⁻¹ g(x) sin(λx)| ≤ |g(x)| / |λ|`. -/
theorem Hbody_bound_c (g : C1_fun) (lam x : ℝ) (hlam : lam ≠ 0) :
    |lam⁻¹ * (g.c1 x * sin (lam * x))| ≤ |g.c1 x| / |lam| := by
  rw [abs_mul, abs_inv, abs_mul, div_eq_inv_mul]
  have : 0 < |lam|⁻¹ := inv_pos.mpr (abs_pos.mpr hlam)
  gcongr
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

/-- ORACLE: spectral-theory/FourierRLcos.v : RL_bound_c.
`|∫_a^b g(t) cos(λt) dt| ≤ (|g a| + |g b| + ∫_a^b |g'|) / |λ|` for `λ ≠ 0`, `a ≤ b`. -/
theorem RL_bound_c (g : C1_fun) (lam a b : ℝ) (hlam : lam ≠ 0) (hab : a ≤ b) :
    |∫ t in a..b, g.c1 t * cos (lam * t)| ≤
      (|g.c1 a| + |g.c1 b| + ∫ t in a..b, |deriv g.c1 t|) / |lam| := by
  have i1 := ri_gcos g lam a b hab
  have i2 := ri_gdsin g lam a b hab
  have hibp := RL_ibp_c g lam a b hlam
  rw [integral_add i1 (i2.const_mul _), intervalIntegral.integral_const_mul] at hibp
  have hval : ∫ t in a..b, g.c1 t * cos (lam * t) =
      (lam⁻¹ * (g.c1 b * sin (lam * b)) - lam⁻¹ * (g.c1 a * sin (lam * a))) -
        lam⁻¹ * ∫ t in a..b, deriv g.c1 t * sin (lam * t) := by
    rw [← hibp]; ring
  have hint : |∫ t in a..b, deriv g.c1 t * sin (lam * t)| ≤ ∫ t in a..b, |deriv g.c1 t| := by
    refine (abs_integral_le_integral_abs hab).trans ?_
    refine integral_mono_on hab (ri_absgdsin g lam a b hab)
      (g.cont1.abs.intervalIntegrable a b) fun x _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  rw [hval]
  calc _ ≤ |lam⁻¹ * (g.c1 b * sin (lam * b))| + |lam⁻¹ * (g.c1 a * sin (lam * a))| +
          |lam⁻¹ * ∫ t in a..b, deriv g.c1 t * sin (lam * t)| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ |g.c1 b| / |lam| + |g.c1 a| / |lam| + |lam|⁻¹ * ∫ t in a..b, |deriv g.c1 t| := by
        gcongr
        · exact Hbody_bound_c g lam b hlam
        · exact Hbody_bound_c g lam a hlam
        · rw [abs_mul, abs_inv]
          exact mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (abs_nonneg _))
    _ = _ := by field_simp; ring

/-- ORACLE: spectral-theory/FourierRLcos.v : RL_cos_cv.
Riemann–Lebesgue (C¹, cosine): `∫_a^b g(t) cos((n + ½) t) dt → 0` as `n → ∞`. The Coq
hypothesis that `|g'|` is Riemann-integrable is automatic and omitted. -/
theorem RL_cos_cv (g : C1_fun) (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun n : ℕ => ∫ t in a..b, g.c1 t * cos (((n : ℝ) + 2⁻¹) * t)) atTop (𝓝 0) := by
  set C := |g.c1 a| + |g.c1 b| + ∫ t in a..b, |deriv g.c1 t|
  have hlim : Tendsto (fun n : ℕ => C / ((n : ℝ) + 2⁻¹)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm (fun n => ?_) hlim
  have hpos : (0 : ℝ) < (n : ℝ) + 2⁻¹ := by positivity
  have := RL_bound_c g ((n : ℝ) + 2⁻¹) a b hpos.ne' hab
  rwa [abs_of_pos hpos] at this

/-- Riemann–Lebesgue (cosine) along real frequencies: `∫_a^b g cos(λ·) → 0` as `λ → +∞`. -/
theorem RL_cos_tendsto_atTop (g : C1_fun) (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun lam : ℝ => ∫ t in a..b, g.c1 t * cos (lam * t)) atTop (𝓝 0) := by
  set C := |g.c1 a| + |g.c1 b| + ∫ t in a..b, |deriv g.c1 t|
  have hlim : Tendsto (fun lam : ℝ => C / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  have := RL_bound_c g lam a b hlam.ne' hab
  rwa [abs_of_pos hlam] at this

end TDLean.Spectral.FourierRLcos
