/-
  TDLean.Spectral.JensenIntegral

  ORACLE: spectral-theory/JensenIntegral.v

  WHAT IS PROVED. For `0 ≤ r < 1`, `∫_0^{2π} −½ ln(1 − 2r cos θ + r²) dθ = 0`
  (`jensen_log_kernel_integral`, the "kernel form"). Rocq route: the partial sums
  `lsum θ N r = Σ_{k=1}^{N+1} r^k cos(kθ)/k` (`LogGeomSeries`) each have zero mean over
  `[0, 2π]` (`int_lsum_zero`, via the antiderivative `Gfun` vanishing at both ends), converge to
  the kernel uniformly in `θ` with the explicit tail `r^{N+2}/(1 − r)` (`lsum_tail_bound`,
  `lsum_unif`, the majorant `msum`), and `UniformIntegralSwap.RiemannInt_unif_limit` swaps the
  limit and the integral. All 20 Rocq results and the definitions `gterm`, `Gfun`, `msum`,
  `logker_int`, `lsum_int` are ported.

  TRANSCRIPTION. `ln` is `Real.log` (the argument is `> 0`, `kernel_pos`; `CoqReals.ln_of_pos`);
  `- (/2) * ln …` is `-2⁻¹ * Real.log …` as in `LogGeomSeries.log_geom_series`;
  `sum_f_R0 f N` is `Σ_{k ∈ range (N+1)}`; `derivable_pt_lim` is `HasDerivAt`, `continuity_pt` is
  `ContinuousAt`, `Un_cv` is `Tendsto · atTop (𝓝 ·)`; `RiemannInt pr` is `∫ θ in 0..2π`
  (`RiemannInt.RiemannInt_eq`, every witness); `Unif_conv` is `UniformIntegralSwap.Unif_conv`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `jensen_integral`: the header's statement `∫_0^{2π} log|1 − r e^{iθ}| dθ = 0`, from the Rocq
    theorem and `log_norm_one_sub` (`log|1 − r e^{iθ}| = ½ log(1 − 2r cos θ + r²)`).
  * `jensen_integral_complex`: the same for every `a ∈ ℂ` with `‖a‖ < 1`, from mathlib's
    `circleAverage_log_norm_sub_const₀` (`circleAverage (log ‖· − a‖) 0 1 = 0`), with
    `jensen_integral_eq_circleAverage` the bridge `∫_0^{2π} log‖1 − a e^{iθ}‖ = 2π ·
    circleAverage (log ‖· − ā‖) 0 1`.
  * `lsum_unif_tendstoUniformlyOn`: `lsum_unif` as `TendstoUniformlyOn` on `[0, 2π]`.

  FINDINGS. True as stated, not vacuous. The header announces
  `∫ ln|1 − r e^{iθ}| = 0`; the theorem is the kernel form `∫ −½ ln(1 − 2r cos θ + r²) = 0`,
  i.e. `−∫ ln|1 − r e^{iθ}|` — equivalent (`jensen_integral`). The hypothesis `0 ≤ r` is not
  needed: the result holds for every complex `a` with `‖a‖ < 1` (`jensen_integral_complex`).
  Nothing about Jensen's formula for zeros, `n(r) = O(r)` or the Hadamard product is proved.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.UniformIntegralSwap
import TDLean.Spectral.LogGeomSeries
import TDLean.Spectral.JensenOrthogonality
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.RiemannSumGeneral
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

namespace TDLean.Spectral.JensenIntegral

open Real Filter Topology Finset
open TDLean.Spectral.LogGeomSeries (lterm lsum log_geom_series quad_pos)
open TDLean.Spectral.UniformIntegralSwap (Unif_conv RiemannInt_unif_limit
  Unif_conv_iff_tendstoUniformlyOn)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)
open TDLean.Spectral.RiemannSumGeneral (riemann_integrable_of_continuousOn)

/-- ORACLE: spectral-theory/JensenIntegral.v : CV_const. -/
theorem CV_const (a : ℝ) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds

theorem twoPI_nonneg : (0 : ℝ) ≤ 2 * π := by positivity

/-! ## 1. Each partial sum has zero mean over `[0, 2π]` -/

/-- ORACLE (definition): spectral-theory/JensenIntegral.v : gterm.
`r^{k+1}/(k+1)² · sin((k+1)θ)`. -/
noncomputable def gterm (r : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 2 * sin (((k + 1 : ℕ) : ℝ) * θ)

/-- ORACLE (definition): spectral-theory/JensenIntegral.v : Gfun. The antiderivative of `lsum`. -/
noncomputable def Gfun (r : ℝ) (N : ℕ) (θ : ℝ) : ℝ := ∑ k ∈ range (N + 1), gterm r k θ

/-- ORACLE: spectral-theory/JensenIntegral.v : gterm_deriv. -/
theorem gterm_deriv (r : ℝ) (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun t => gterm r k t) (lterm θ k r) θ := by
  have hc : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine ((JensenOrthogonality.dsin_scaled (((k + 1 : ℕ) : ℝ)) θ).const_mul
    (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ 2)).congr_deriv ?_
  rw [lterm]; field_simp

/-- ORACLE: spectral-theory/JensenIntegral.v : Gfun_deriv. -/
theorem Gfun_deriv (r : ℝ) (N : ℕ) (θ : ℝ) :
    HasDerivAt (fun t => Gfun r N t) (lsum θ N r) θ :=
  HasDerivAt.fun_sum fun k _ => gterm_deriv r k θ

/-- ORACLE: spectral-theory/JensenIntegral.v : Gfun_0. -/
theorem Gfun_0 (r : ℝ) (N : ℕ) : Gfun r N 0 = 0 := by
  simp [Gfun, gterm]

/-- ORACLE: spectral-theory/JensenIntegral.v : Gfun_2PI. -/
theorem Gfun_2PI (r : ℝ) (N : ℕ) : Gfun r N (2 * π) = 0 := by
  refine sum_eq_zero fun k _ => ?_
  rw [gterm, show ((k + 1 : ℕ) : ℝ) * (2 * π) = ((2 * (k + 1) : ℕ) : ℝ) * π by push_cast; ring,
    sin_nat_mul_pi, mul_zero]

/-- ORACLE: spectral-theory/JensenIntegral.v : lterm_cont. -/
theorem lterm_cont (r : ℝ) (k : ℕ) (θ : ℝ) : ContinuousAt (fun t => lterm t k r) θ := by
  unfold lterm; fun_prop

/-- ORACLE: spectral-theory/JensenIntegral.v : cont_sum. -/
theorem cont_sum (g : ℕ → ℝ → ℝ) (N : ℕ) (θ : ℝ) (Hg : ∀ k, ContinuousAt (fun t => g k t) θ) :
    ContinuousAt (fun t => ∑ k ∈ range (N + 1), g k t) θ :=
  tendsto_finset_sum _ fun k _ => Hg k

/-- ORACLE: spectral-theory/JensenIntegral.v : lsum_cont. -/
theorem lsum_cont (r : ℝ) (N : ℕ) (θ : ℝ) : ContinuousAt (fun t => lsum t N r) θ :=
  cont_sum (fun k t => lterm t k r) N θ fun k => lterm_cont r k θ

theorem lsum_continuous (r : ℝ) (N : ℕ) : Continuous fun t => lsum t N r :=
  continuous_iff_continuousAt.2 fun θ => lsum_cont r N θ

/-- ORACLE: spectral-theory/JensenIntegral.v : int_lsum_zero.
`∫_0^{2π} lsum θ N r dθ = 0`, for every integrability witness. -/
theorem int_lsum_zero (r : ℝ) (N : ℕ)
    (pr : Riemann_integrable (fun θ => lsum θ N r) 0 (2 * π)) : RiemannInt pr = 0 := by
  rw [RiemannInt_eq, ContinuousCoV.FTC_antideriv _ (Gfun r N) 0 (2 * π) twoPI_nonneg
    (fun x _ _ => lsum_cont r N x) (fun x _ => Gfun_deriv r N x), Gfun_2PI, Gfun_0, sub_zero]

/-! ## 2. Uniform convergence in `θ` (Weierstrass M-test) -/

/-- ORACLE (definition): spectral-theory/JensenIntegral.v : msum. `Σ_{k=1}^{N+1} r^k`. -/
noncomputable def msum (r : ℝ) (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), r ^ (k + 1)

/-- ORACLE: spectral-theory/JensenIntegral.v : lterm_abs_le. -/
theorem lterm_abs_le (θ r : ℝ) (k : ℕ) (hr : 0 ≤ r) : |lterm θ k r| ≤ r ^ (k + 1) := by
  have hc : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  rw [lterm, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hr _),
    abs_of_pos (by linarith : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
  refine mul_le_of_le_one_left (pow_nonneg hr _) ?_
  rw [div_le_one (by linarith)]
  exact (abs_cos_le_one _).trans hc

/-- ORACLE: spectral-theory/JensenIntegral.v : msum_closed. -/
theorem msum_closed (r : ℝ) (N : ℕ) (hr : r ≠ 1) :
    msum r N = r * (1 - r ^ (N + 1)) / (1 - r) := by
  have h1 : 1 - r ≠ 0 := sub_ne_zero.2 (Ne.symm hr)
  have h2 : r - 1 ≠ 0 := sub_ne_zero.2 hr
  rw [msum, show (fun k => r ^ (k + 1)) = fun k => r * r ^ k from funext fun k => by ring,
    ← mul_sum, geom_sum_eq hr]
  field_simp
  ring

/-- ORACLE: spectral-theory/JensenIntegral.v : lsum_S. -/
theorem lsum_S (θ r : ℝ) (n : ℕ) : lsum θ (n + 1) r = lsum θ n r + lterm θ (n + 1) r := by
  rw [lsum, sum_range_succ]; rfl

/-- ORACLE: spectral-theory/JensenIntegral.v : msum_S. -/
theorem msum_S (r : ℝ) (n : ℕ) : msum r (n + 1) = msum r n + r ^ (n + 2) := by
  rw [msum, sum_range_succ]; rfl

/-- ORACLE: spectral-theory/JensenIntegral.v : shifted_diff_le.
The `θ`-independent Cauchy increment bound. -/
theorem shifted_diff_le (θ r : ℝ) (N M : ℕ) (hr : 0 ≤ r) :
    |lsum θ (M + N) r - lsum θ N r| ≤ msum r (M + N) - msum r N := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show M + 1 + N = (M + N) + 1 by omega, lsum_S, msum_S]
    calc |lsum θ (M + N) r + lterm θ (M + N + 1) r - lsum θ N r|
        ≤ |lsum θ (M + N) r - lsum θ N r| + |lterm θ (M + N + 1) r| := by
          rw [show lsum θ (M + N) r + lterm θ (M + N + 1) r - lsum θ N r
            = (lsum θ (M + N) r - lsum θ N r) + lterm θ (M + N + 1) r by ring]
          exact abs_add_le _ _
      _ ≤ (msum r (M + N) - msum r N) + r ^ (M + N + 2) :=
          add_le_add ih (lterm_abs_le θ r (M + N + 1) hr)
      _ = msum r (M + N) + r ^ (M + N + 2) - msum r N := by ring

/-- ORACLE: spectral-theory/JensenIntegral.v : lsum_tail_bound.
`|−½ ln(1 − 2r cos θ + r²) − lsum θ N r| ≤ r^{N+2}/(1 − r)`, uniformly in `θ`. -/
theorem lsum_tail_bound (θ r : ℝ) (N : ℕ) (hr : 0 ≤ r ∧ r < 1) :
    |-2⁻¹ * Real.log (1 - 2 * r * cos θ + r ^ 2) - lsum θ N r| ≤ r ^ (N + 2) / (1 - r) := by
  obtain ⟨hr0, hr1⟩ := hr
  have hL := (log_geom_series θ r ⟨hr0, hr1⟩).comp (tendsto_add_atTop_nat N)
  have hU : Tendsto (fun M => |lsum θ (M + N) r - lsum θ N r|) atTop
      (𝓝 |-2⁻¹ * Real.log (1 - 2 * r * cos θ + r ^ 2) - lsum θ N r|) :=
    (hL.sub_const _).abs
  refine le_of_tendsto' hU fun M => (shifted_diff_le θ r N M hr0).trans ?_
  have h1 : 0 < 1 - r := by linarith
  rw [msum_closed r _ hr1.ne, msum_closed r _ hr1.ne, ← sub_div,
    div_le_div_iff_of_pos_right h1]
  have : 0 ≤ r * r ^ (M + N + 1) := mul_nonneg hr0 (pow_nonneg hr0 _)
  nlinarith [pow_succ r (N + 1), pow_succ r (M + N + 1)]

/-- ORACLE: spectral-theory/JensenIntegral.v : pow_tail_cv0. -/
theorem pow_tail_cv0 (r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    Tendsto (fun N : ℕ => r ^ (N + 2) / (1 - r)) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2).comp (tendsto_add_atTop_nat 2)
  simpa using h.div_const (1 - r)

/-- ORACLE: spectral-theory/JensenIntegral.v : lsum_unif.
`lsum · N r → −½ ln(1 − 2r cos · + r²)` uniformly on `[0, 2π]`. -/
theorem lsum_unif (r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    Unif_conv (fun N θ => lsum θ N r)
      (fun θ => -2⁻¹ * Real.log (1 - 2 * r * cos θ + r ^ 2)) 0 (2 * π) := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((pow_tail_cv0 r hr).eventually (ge_mem_nhds hε))
  exact ⟨N0, fun N hN θ _ => by
    rw [abs_sub_comm]; exact (lsum_tail_bound θ r N hr).trans (hN0 N hN)⟩

/-- `lsum_unif` as mathlib's `TendstoUniformlyOn`. -/
theorem lsum_unif_tendstoUniformlyOn (r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    TendstoUniformlyOn (fun N θ => lsum θ N r)
      (fun θ => -2⁻¹ * Real.log (1 - 2 * r * cos θ + r ^ 2)) atTop (Set.Icc 0 (2 * π)) :=
  (Unif_conv_iff_tendstoUniformlyOn _ _ _ _).1 (lsum_unif r hr)

/-! ## 3. Integrability of the log kernel and the assembly -/

/-- ORACLE: spectral-theory/JensenIntegral.v : kernel_pos. -/
theorem kernel_pos (r θ : ℝ) (hr : 0 ≤ r ∧ r < 1) : 0 < 1 - 2 * r * cos θ + r ^ 2 :=
  quad_pos r θ (by rw [abs_of_nonneg hr.1]; exact hr.2)

/-- ORACLE: spectral-theory/JensenIntegral.v : logker_cont. -/
theorem logker_cont (r θ : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    ContinuousAt (fun t => -2⁻¹ * Real.log (1 - 2 * r * cos t + r ^ 2)) θ :=
  continuousAt_const.mul (ContinuousAt.log (by fun_prop) (kernel_pos r θ hr).ne')

theorem logker_continuous (r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    Continuous fun t => -2⁻¹ * Real.log (1 - 2 * r * cos t + r ^ 2) :=
  continuous_iff_continuousAt.2 fun θ => logker_cont r θ hr

/-- ORACLE (definition): spectral-theory/JensenIntegral.v : logker_int. -/
noncomputable def logker_int (r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    Riemann_integrable (fun θ => -2⁻¹ * Real.log (1 - 2 * r * cos θ + r ^ 2)) 0 (2 * π) :=
  riemann_integrable_of_continuousOn twoPI_nonneg (logker_continuous r hr).continuousOn

/-- ORACLE (definition): spectral-theory/JensenIntegral.v : lsum_int. -/
noncomputable def lsum_int (r : ℝ) (N : ℕ) :
    Riemann_integrable (fun θ => lsum θ N r) 0 (2 * π) :=
  riemann_integrable_of_continuousOn twoPI_nonneg (lsum_continuous r N).continuousOn

/-- `∫_0^{2π} −½ log(1 − 2r cos θ + r²) dθ = 0` over mathlib's integral (`0 ≤ r < 1`). -/
theorem jensen_log_kernel_integral' (r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    ∫ θ in (0 : ℝ)..2 * π, -2⁻¹ * Real.log (1 - 2 * r * cos θ + r ^ 2) = 0 := by
  have hcv := RiemannInt_unif_limit (fun N θ => lsum θ N r)
    (fun θ => -2⁻¹ * Real.log (1 - 2 * r * cos θ + r ^ 2)) 0 (2 * π) twoPI_nonneg
    (fun N => (lsum_continuous r N).intervalIntegrable _ _)
    ((logker_continuous r hr).intervalIntegrable _ _) (lsum_unif r hr)
  have hz : ∀ N, ∫ θ in (0 : ℝ)..2 * π, lsum θ N r = 0 := fun N => by
    rw [← RiemannInt_eq (lsum_int r N)]; exact int_lsum_zero r N _
  simp only [hz] at hcv
  exact tendsto_nhds_unique hcv tendsto_const_nhds

/-- ORACLE: spectral-theory/JensenIntegral.v : jensen_log_kernel_integral.
**`∫_0^{2π} −½ ln(1 − 2r cos θ + r²) dθ = 0`** for `0 ≤ r < 1`. -/
theorem jensen_log_kernel_integral (r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    RiemannInt (logker_int r hr) = 0 := by
  rw [RiemannInt_eq]; exact jensen_log_kernel_integral' r hr

/-! ## Beyond Rocq: the Jensen integral itself, and mathlib's circle average -/

/-- `log|1 − r e^{iθ}| = ½ log(1 − 2r cos θ + r²)` for every real `r`. -/
theorem log_norm_one_sub (r θ : ℝ) :
    Real.log ‖1 - (r : ℂ) * Complex.exp (θ * Complex.I)‖
      = 2⁻¹ * Real.log (1 - 2 * r * cos θ + r ^ 2) := by
  have h := LogGeomSeries.neg_log_re r θ
  rw [Complex.neg_re, Complex.log_re] at h
  simp only [LogGeomSeries.cw] at h
  linarith

/-- **The Jensen integral** (the header's statement):
`∫_0^{2π} log|1 − r e^{iθ}| dθ = 0` for `0 ≤ r < 1`. -/
theorem jensen_integral (r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    ∫ θ in (0 : ℝ)..2 * π, Real.log ‖1 - (r : ℂ) * Complex.exp (θ * Complex.I)‖ = 0 := by
  have h := jensen_log_kernel_integral' r hr
  simp_rw [log_norm_one_sub]
  rw [intervalIntegral.integral_const_mul] at h ⊢
  linarith

/-- `‖1 − a e^{iθ}‖ = ‖e^{iθ} − ā‖`. -/
theorem norm_one_sub_eq (a : ℂ) (θ : ℝ) :
    ‖1 - a * Complex.exp (θ * Complex.I)‖ = ‖circleMap 0 1 θ - (starRingEnd ℂ) a‖ := by
  have hu : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hc : Complex.exp (θ * Complex.I) * (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  rw [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.norm_conj, ← one_mul ‖_‖,
    ← hu, ← norm_mul, map_sub, map_one, map_mul, mul_sub, mul_one, ← mul_assoc,
    mul_comm (Complex.exp _) ((starRingEnd ℂ) a), mul_assoc, hc, mul_one]

/-- The bridge to mathlib's circle average:
`∫_0^{2π} log‖1 − a e^{iθ}‖ dθ = 2π · circleAverage (log ‖· − ā‖) 0 1`. -/
theorem jensen_integral_eq_circleAverage (a : ℂ) :
    ∫ θ in (0 : ℝ)..2 * π, Real.log ‖1 - a * Complex.exp (θ * Complex.I)‖
      = 2 * π * circleAverage (fun z => Real.log ‖z - (starRingEnd ℂ) a‖) 0 1 := by
  rw [circleAverage_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  simp_rw [norm_one_sub_eq]

/-- **The Jensen integral for complex `a`**: `∫_0^{2π} log‖1 − a e^{iθ}‖ dθ = 0` for
`‖a‖ < 1` (mathlib's `circleAverage_log_norm_sub_const₀`). -/
theorem jensen_integral_complex (a : ℂ) (ha : ‖a‖ < 1) :
    ∫ θ in (0 : ℝ)..2 * π, Real.log ‖1 - a * Complex.exp (θ * Complex.I)‖ = 0 := by
  rw [jensen_integral_eq_circleAverage,
    circleAverage_log_norm_sub_const₀ (by rwa [Complex.norm_conj]), mul_zero]

end TDLean.Spectral.JensenIntegral
