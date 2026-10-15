/-
  TDLean.Spectral.GammaGaussLimit

  ORACLE: spectral-theory/GammaGaussLimit.v

  WHAT THE ROCQ FILE PROVES (all 39 results, 4 definitions ported; same statements).
  * Content A, the Beta integral. `bnk s N u = u^{s−1}(1−u)^N`; `betaI s N = ∫₀¹ bnk s N`
    (improper at `0`, `betaI_spec`, bounded by `1/s`, `bnk_bound`); integration by parts
    (`Fanti_deriv`) gives `betaI s (N+1) = (N+1)/s · betaI (s+1) N` (`betaI_recur`) and so the
    closed form **`betaI_eq`: `betaI s N = N! / (s(s+1)⋯(s+N))`** (`= N!/prodshift s (N+1)`).
  * Content A2, the change of variables `t = N u` (`cov_partial`, `cov_general`):
    `∫ₐᵇ (1 − t/N)^N t^{s−1} dt = N^s ∫_{a/N}^{b/N} bnk s N`.
  * Content B, the limit. `(1 − t/N)^N → e^{−t}` (`Nln_cv`, `one_minus_pow_cv`), the uniform
    bound `e^{−t} − (1 − t/N)^N ≤ t²/(N − t)` (`exp_sub_pow_bound`), convergence on compacts
    (`compact_cv`), the sandwich `∫ₐᵇ tnk ≤ N^s betaI s N ≤ Γ(s)` (`lower_bound`,
    `upper_bound`), and **`gauss_limit`: `N^s · betaI s N → Γ(s)`** and
    **`gauss_limit_fact`: `N^s N!/(s(s+1)⋯(s+N)) → Γ(s)`** for `s > 0`.

  TRANSCRIPTION (`DICTIONARY.md`). `Rpower x y` is `x ^ y` (rpow; equal for `x > 0`, the only
  case used, except `Rpower (INR 0) s = 1 ≠ 0 = 0 ^ s` at the single index `N = 0` of the two
  limits, which does not affect them); `ln` is `Real.log` (equal on `(0, ∞)`; `Nln_cv` uses
  `Real.log`, `Nln_cv_coq` the literal Rocq `ln`); `INR` is the cast, `fact` is `Nat.factorial`;
  `Un_cv` is `Tendsto · atTop (𝓝 ·)`; `Riemann_integrable`/`RiemannInt` witnesses become
  interval integrals (`RiemannInt.RiemannInt_eq`); `rint01`, `ImproperCv0` are
  `ImproperCv0`'s; `gnk`, `Hf_near`, `Gam` are `GammaReal`'s and `prodshift` is
  `GammaExtend`'s. Rocq's `betaI := proj1_sig betaI_sig` is here `∫₀¹ bnk s N` (the improper
  limit is unique, so it is the same number); the proof arguments `Hs` are dropped.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `betaI_eq_GammaSeq`: `N^s · betaI s N = Real.GammaSeq s N` (every `N`, `s > 0`);
  * `gauss_limit_Gamma`: the limit is `Real.Gamma s` (`GammaReal.Gam_eq_Gamma`), i.e.
    `gauss_limit` is mathlib's `Real.GammaSeq_tendsto_Gamma` on `s > 0`;
  * `betaI_eq_ascPochhammer`: the denominator is `(ascPochhammer ℝ (N+1)).eval s`.

  FINDINGS. All true as stated, none vacuous. Superfluous hypotheses (kept, unused):
  `one_minus_pow_cv`'s `0 ≤ t` (true for every real `t`), `cov_general`'s `b ≤ N` and `s > 0`,
  `cov_partial`'s `s > 0`, `RiemannInt_scal_cont`'s continuity, `lower_bound`'s `1 ≤ N`.
  `Rpower_pos` is true only for Rocq's `Rpower` (`= 1` at base `0`); for `rpow` it needs a
  positive base (`rpow_pos`). `RiemannInt_endpoint` is proof irrelevance (here `rfl`-trivial).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaReal
import TDLean.Spectral.GammaExtend
import TDLean.Spectral.GammaGaussBounds
import TDLean.Spectral.LocalCoV
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace TDLean.Spectral.GammaGaussLimit

open Real Filter Topology MeasureTheory Set
open TDLean.Spectral.ImproperCv0 (ImproperCv0 ImproperCv0_iff ImproperCv0_of_integrableOn rint01
  rint01_of_mem)
open TDLean.Spectral.GammaReal (gnk Hf_near Gam Gam_eq_Gamma gnk_nonneg')
open TDLean.Spectral.GammaExtend (prodshift prodshift_shift prodshift_eq_prod)

/-! ## A. The Beta integral -/

/-- ORACLE: spectral-theory/GammaGaussLimit.v : bnk. The Beta integrand `u^{s−1} (1−u)^N`. -/
noncomputable def bnk (s : ℝ) (N : ℕ) (u : ℝ) : ℝ := u ^ (s - 1) * (1 - u) ^ N

/-- ORACLE: spectral-theory/GammaGaussLimit.v : cont_bnk. -/
theorem cont_bnk (s : ℝ) (N : ℕ) (u : ℝ) (hu : 0 < u) : ContinuousAt (bnk s N) u :=
  (Real.continuousAt_rpow_const u (s - 1) (Or.inl hu.ne')).mul
    ((continuous_const.sub continuous_id).pow N).continuousAt

/-- ORACLE: spectral-theory/GammaGaussLimit.v : Hf_bnk.
(Rocq: `Riemann_integrable` on `[x, y]`; here interval integrability.) -/
theorem Hf_bnk (s : ℝ) (N : ℕ) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (bnk s N) volume x y := by
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  rw [uIcc_of_le hxy] at ht
  exact (cont_bnk s N t (hx.trans_le ht.1)).continuousWithinAt

/-- ORACLE: spectral-theory/GammaGaussLimit.v : bnk_nonneg. -/
theorem bnk_nonneg (s : ℝ) (N : ℕ) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) : 0 ≤ bnk s N u :=
  mul_nonneg (rpow_nonneg hu.le _) (pow_nonneg (by linarith) _)

/-- `bnk s N` is integrable on `[0, 1]` for `s > 0`. -/
theorem bnk_int01 (s : ℝ) (N : ℕ) (hs : 0 < s) : IntervalIntegrable (bnk s N) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s - 1)).mul_continuousOn
    ((continuous_const.sub continuous_id).pow N).continuousOn

/-- ORACLE: spectral-theory/GammaGaussLimit.v : bnk_bound.
The partial integral `∫ₓ¹ bnk s N` is at most `1/s`. -/
theorem bnk_bound (s : ℝ) (N : ℕ) (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) (hs : 0 < s) :
    rint01 (bnk s N) x ≤ s⁻¹ := by
  rw [rint01_of_mem _ hx hx1]
  calc ∫ t in x..1, bnk s N t ≤ ∫ t in x..1, t ^ (s - 1) := by
        refine intervalIntegral.integral_mono_on hx1 (Hf_bnk s N x 1 hx hx1)
          (GammaReal.rpow_ri s x 1 hx hx1) fun t ht => ?_
        have ht0 : 0 < t := hx.trans_le ht.1
        rw [bnk]
        refine mul_le_of_le_one_right (rpow_nonneg ht0.le _) ?_
        exact pow_le_one₀ (by linarith [ht.2]) (by linarith)
    _ = s⁻¹ * (1 : ℝ) ^ s - s⁻¹ * x ^ s := GammaReal.rpow_pint s x hx hx1 hs.ne'
    _ ≤ s⁻¹ := by
        rw [one_rpow, mul_one]
        have : 0 ≤ s⁻¹ * x ^ s := mul_nonneg (inv_nonneg.2 hs.le) (rpow_nonneg hx.le _)
        linarith

/-- ORACLE: spectral-theory/GammaGaussLimit.v : betaI.
`∫₀¹ u^{s−1}(1−u)^N du` (Rocq: the improper limit `proj1_sig betaI_sig`; `betaI_spec`). -/
noncomputable def betaI (s : ℝ) (N : ℕ) : ℝ := ∫ u in (0 : ℝ)..1, bnk s N u

/-- ORACLE: spectral-theory/GammaGaussLimit.v : betaI_spec.
`betaI s N` is the improper integral `lim_{ε→0⁺} ∫_ε¹ bnk s N`. -/
theorem betaI_spec (s : ℝ) (N : ℕ) (hs : 0 < s) : ImproperCv0 (bnk s N) (betaI s N) := by
  rw [ImproperCv0_iff, betaI, intervalIntegral.integral_of_le zero_le_one]
  exact ImproperCv0_of_integrableOn (bnk_int01 s N hs).1

/-- ORACLE: spectral-theory/GammaGaussLimit.v : betaI_sig.
The improper integral `∫₀¹ bnk s N` exists (Rocq: a `{I | …}`; here an existence theorem). -/
theorem betaI_sig (s : ℝ) (N : ℕ) (hs : 0 < s) : ∃ I, ImproperCv0 (bnk s N) I :=
  ⟨_, betaI_spec s N hs⟩

/-- ORACLE: spectral-theory/GammaGaussLimit.v : Fanti_deriv.
`d/du [s⁻¹ u^s (1−u)^{N+1}] = bnk s (N+1) u − (N+1)/s · bnk (s+1) N u` for `u > 0`. -/
theorem Fanti_deriv (s : ℝ) (N : ℕ) (u : ℝ) (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (fun w => s⁻¹ * (w ^ s * (1 - w) ^ (N + 1)))
      (bnk s (N + 1) u - ((N + 1 : ℕ) : ℝ) / s * bnk (s + 1) N u) u := by
  have hA := Real.hasDerivAt_rpow_const (p := s) (Or.inl hu.ne')
  have hB : HasDerivAt (fun w : ℝ => (1 - w) ^ (N + 1))
      (((N + 1 : ℕ) : ℝ) * (1 - u) ^ N * (-1)) u := by
    have := (hasDerivAt_pow (N + 1) (1 - u)).comp u ((hasDerivAt_id u).const_sub 1)
    convert this using 1
  convert (hA.mul hB).const_mul s⁻¹ using 1
  simp only [bnk, add_sub_cancel_right]
  rw [rpow_sub_one hu.ne']
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/GammaGaussLimit.v : betaI_recur.
Integration by parts: `betaI s (N+1) = (N+1)/s · betaI (s+1) N`. -/
theorem betaI_recur (s : ℝ) (N : ℕ) (hs : 0 < s) (_hs1 : 0 < s + 1) :
    betaI s (N + 1) = ((N + 1 : ℕ) : ℝ) / s * betaI (s + 1) N := by
  set c : ℝ := ((N + 1 : ℕ) : ℝ) / s
  have hcont : ContinuousOn (fun w : ℝ => s⁻¹ * (w ^ s * (1 - w) ^ (N + 1))) (Icc 0 1) :=
    (continuous_const.mul ((continuous_rpow_const hs.le).mul
      ((continuous_const.sub continuous_id).pow _))).continuousOn
  have hint := (bnk_int01 s (N + 1) hs).sub ((bnk_int01 (s + 1) N (by linarith)).const_mul c)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcont
    (fun x hx => (Fanti_deriv s N x hs hx.1).hasDerivWithinAt) hint
  rw [intervalIntegral.integral_sub (bnk_int01 s (N + 1) hs)
    ((bnk_int01 (s + 1) N (by linarith)).const_mul c), intervalIntegral.integral_const_mul]
    at hFTC
  simp only [sub_self, zero_pow (Nat.succ_ne_zero N), mul_zero, zero_rpow hs.ne', zero_mul]
    at hFTC
  unfold betaI
  linarith

/-- ORACLE: spectral-theory/GammaGaussLimit.v : prodshift_pos. -/
theorem prodshift_pos (s : ℝ) (N : ℕ) (hs : 0 < s) : 0 < prodshift s N := by
  induction N with
  | zero => simp [prodshift]
  | succ N ih => exact mul_pos (by positivity) ih

/-- ORACLE: spectral-theory/GammaGaussLimit.v : betaI_eq.
The closed form `betaI s N = N! / (s(s+1)⋯(s+N))`. -/
theorem betaI_eq (N : ℕ) (s : ℝ) (hs : 0 < s) :
    betaI s N = (N.factorial : ℝ) / prodshift s (N + 1) := by
  induction N generalizing s with
  | zero =>
    have h := integral_rpow (a := 0) (b := 1) (r := s - 1) (Or.inl (by linarith))
    rw [sub_add_cancel, one_rpow, zero_rpow hs.ne'] at h
    simp only [betaI, bnk, pow_zero, mul_one, h, prodshift]
    simp
  | succ N ih =>
    have hs1 : 0 < s + 1 := by linarith
    rw [betaI_recur s N hs hs1, ih (s + 1) hs1, ← prodshift_shift s (N + 1),
      Nat.factorial_succ]
    have := prodshift_pos (s + 1) (N + 1) hs1
    push_cast
    field_simp

/-- **mathlib identification.** The denominator is the rising factorial:
`betaI s N = N! / (ascPochhammer ℝ (N+1)).eval s`. -/
theorem betaI_eq_ascPochhammer (N : ℕ) (s : ℝ) (hs : 0 < s) :
    betaI s N = (N.factorial : ℝ) / (ascPochhammer ℝ (N + 1)).eval s := by
  rw [betaI_eq N s hs, GammaExtend.prodshift_eq_ascPochhammer]

/-! ## A2. The truncated Gauss integrand and the change of variables -/

/-- ORACLE: spectral-theory/GammaGaussLimit.v : tnk. `(1 − t/N)^N t^{s−1}`. -/
noncomputable def tnk (s : ℝ) (N : ℕ) (t : ℝ) : ℝ := (1 - t / N) ^ N * t ^ (s - 1)

/-- ORACLE: spectral-theory/GammaGaussLimit.v : cont_tnk. -/
theorem cont_tnk (s : ℝ) (N : ℕ) (t : ℝ) (ht : 0 < t) : ContinuousAt (tnk s N) t :=
  ((continuous_const.sub (continuous_id.div_const _)).pow N).continuousAt.mul
    (Real.continuousAt_rpow_const t (s - 1) (Or.inl ht.ne'))

/-- ORACLE: spectral-theory/GammaGaussLimit.v : Hf_tnk. -/
theorem Hf_tnk (s : ℝ) (N : ℕ) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (tnk s N) volume x y := by
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  rw [uIcc_of_le hxy] at ht
  exact (cont_tnk s N t (hx.trans_le ht.1)).continuousWithinAt

/-- ORACLE: spectral-theory/GammaGaussLimit.v : rpow_rescale.
`N^s (t/N)^{s−1} / N = t^{s−1}` for `N, t > 0`. -/
theorem rpow_rescale (s NN t : ℝ) (hNN : 0 < NN) (ht : 0 < t) :
    NN ^ s * (t / NN) ^ (s - 1) * NN⁻¹ = t ^ (s - 1) := by
  rw [div_rpow ht.le hNN.le, rpow_sub_one hNN.ne' s]
  have : 0 < NN ^ s := rpow_pos_of_pos hNN s
  field_simp

/-- ORACLE: spectral-theory/GammaGaussLimit.v : RiemannInt_endpoint.
(Rocq: proof irrelevance of `RiemannInt` in the endpoint; trivial for interval integrals.) -/
theorem RiemannInt_endpoint (f : ℝ → ℝ) (a b b' : ℝ) (h : b = b') :
    ∫ x in a..b, f x = ∫ x in a..b', f x := by rw [h]

/-- ORACLE: spectral-theory/GammaGaussLimit.v : RiemannInt_scal_cont.
`∫ c f = c ∫ f` (the continuity hypothesis is not needed: `integral_const_mul`). -/
theorem RiemannInt_scal_cont (f : ℝ → ℝ) (c a b : ℝ) (_hab : a ≤ b)
    (_hc : ∀ x, a ≤ x → x ≤ b → ContinuousAt f x) :
    ∫ x in a..b, c * f x = c * ∫ x in a..b, f x :=
  intervalIntegral.integral_const_mul c f

/-- Pointwise: `tnk s N t = N^s N⁻¹ bnk s N (t/N)` for `t > 0`, `N ≥ 1`. -/
theorem tnk_eq_bnk (s : ℝ) (N : ℕ) (t : ℝ) (hN : (0 : ℝ) < N) (ht : 0 < t) :
    tnk s N t = (N : ℝ) ^ s * (N : ℝ)⁻¹ * bnk s N (t / N) := by
  rw [tnk, bnk, ← rpow_rescale s N t hN ht]; ring

/-- ORACLE: spectral-theory/GammaGaussLimit.v : cov_general.
`∫ₐᵇ tnk s N = N^s ∫_{a/N}^{b/N} bnk s N` for `0 < a ≤ b` (`b ≤ N` is not needed). -/
theorem cov_general (s : ℝ) (N : ℕ) (a b : ℝ) (_hs : 0 < s) (hN : 1 ≤ N) (ha : 0 < a)
    (hab : a ≤ b) (_hbN : b ≤ N) :
    ∫ t in a..b, tnk s N t = (N : ℝ) ^ s * ∫ u in a / N..b / N, bnk s N u := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [intervalIntegral.integral_congr (g := fun t => (N : ℝ) ^ s * (N : ℝ)⁻¹ * bnk s N (t / N))
    fun t ht => tnk_eq_bnk s N t hNr (ha.trans_le (by rw [uIcc_of_le hab] at ht; exact ht.1)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hNr.ne',
    smul_eq_mul]
  field_simp

/-- ORACLE: spectral-theory/GammaGaussLimit.v : cov_partial.
`∫ₓᴺ tnk s N = N^s ∫_{x/N}^1 bnk s N`. -/
theorem cov_partial (s : ℝ) (N : ℕ) (x : ℝ) (hs : 0 < s) (hN : 1 ≤ N) (hx : 0 < x)
    (hxN : x ≤ N) (_hxN0 : 0 < x / N) (_hxN1 : x / N ≤ 1) :
    ∫ t in x..(N : ℝ), tnk s N t = (N : ℝ) ^ s * ∫ u in x / N..1, bnk s N u := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [cov_general s N x N hs hN hx hxN le_rfl, div_self hNr.ne']

/-! ## B, sub-lemma: `(1 − t/N)^N → e^{−t}` -/

/-- ORACLE: spectral-theory/GammaGaussLimit.v : ln_le_x1. -/
theorem ln_le_x1 (x : ℝ) (hx : 0 < x) : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx

/-- ORACLE: spectral-theory/GammaGaussLimit.v : one_minus_pow_cv.
`(1 − t/N)^N → e^{−t}` (the hypothesis `0 ≤ t` is superfluous: `one_minus_pow_cv'`). -/
theorem one_minus_pow_cv (t : ℝ) (_ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => (1 - t / N) ^ N) atTop (𝓝 (exp (-t))) := by
  simpa [neg_div, ← sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-t)

/-- `(1 − t/N)^N → e^{−t}` for every real `t`. -/
theorem one_minus_pow_cv' (t : ℝ) :
    Tendsto (fun N : ℕ => (1 - t / N) ^ N) atTop (𝓝 (exp (-t))) := by
  simpa [neg_div, ← sub_eq_add_neg] using Real.tendsto_one_add_div_pow_exp (-t)

/-- ORACLE: spectral-theory/GammaGaussLimit.v : Nln_cv.
`N log(1 − t/N) → −t` (with mathlib's `Real.log`; Rocq's `ln` version: `Nln_cv_coq`). -/
theorem Nln_cv (t : ℝ) (_ht : 0 < t) :
    Tendsto (fun N : ℕ => (N : ℝ) * Real.log (1 - t / N)) atTop (𝓝 (-t)) := by
  have h := ((Real.continuousAt_log (exp_pos (-t)).ne').tendsto).comp (one_minus_pow_cv' t)
  rw [Real.log_exp] at h
  exact h.congr fun N => by simp [Function.comp, Real.log_pow]

/-- The literal Rocq form of `Nln_cv`, with Rocq's `ln` (`= 0` on `(−∞, 0]`). -/
theorem Nln_cv_coq (t : ℝ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => (N : ℝ) * CoqReals.ln (1 - t / N)) atTop (𝓝 (-t)) := by
  refine (Nln_cv t ht).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop t] with N hN
  have hN0 : (0 : ℝ) < N := ht.trans hN
  rw [CoqReals.ln_of_pos (by rw [sub_pos, div_lt_one hN0]; exact hN)]

/-! ## B. The convergence interchange -/

/-- ORACLE: spectral-theory/GammaGaussLimit.v : exp_le. -/
theorem exp_le (x y : ℝ) (h : x ≤ y) : exp x ≤ exp y := exp_le_exp.2 h

/-- ORACLE: spectral-theory/GammaGaussLimit.v : exp_sub_pow_bound.
`e^{−t} − (1 − t/N)^N ≤ t²/(N − t)` for `0 < t < N`. -/
theorem exp_sub_pow_bound (t : ℝ) (N : ℕ) (ht : 0 < t) (htN : t < N) :
    exp (-t) - (1 - t / N) ^ N ≤ t * t / (N - t) := by
  have hN : (0 : ℝ) < N := ht.trans htN
  have hNt : 0 < (N : ℝ) - t := by linarith
  have hy : 0 < 1 - t / N := by rw [sub_pos, div_lt_one hN]; exact htN
  have hyeq : 1 - t / N = (N - t) / N := by field_simp
  set q := t * t / (N - t) with hq
  have hq0 : 0 ≤ q := div_nonneg (mul_self_nonneg t) hNt.le
  have hlog : -t - q ≤ N * Real.log (1 - t / N) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hy
    have h2 : (N : ℝ) * (1 - (1 - t / N)⁻¹) = -t - q := by
      rw [hyeq, inv_div, hq]; field_simp; ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h1 hN.le
  have hpow : (1 - t / N) ^ N = exp (N * Real.log (1 - t / N)) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hy N)]
  have h1 : exp (-t) * exp (-q) ≤ (1 - t / N) ^ N := by
    rw [hpow, ← exp_add]; exact exp_le_exp.2 (by linarith)
  have h3 : 1 - q ≤ exp (-q) := by linarith [add_one_le_exp (-q)]
  have h4 : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h5 : 0 < exp (-t) := exp_pos _
  nlinarith

/-- ORACLE: spectral-theory/GammaGaussLimit.v : ln_le. -/
theorem ln_le (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log hx hxy

/-- ORACLE: spectral-theory/GammaGaussLimit.v : Rpower_pos.
True for Rocq's `Rpower` (`exp (y ln x)`) at every base; for `rpow` it needs `x > 0`
(`Rpower_pos_rpow`; `0 ^ 1 = 0`). -/
theorem Rpower_pos (x y : ℝ) : 0 < CoqReals.Rpower x y := exp_pos _

/-- `Rpower_pos` for mathlib's `rpow`: positive base needed. -/
theorem Rpower_pos_rpow (x y : ℝ) (hx : 0 < x) : 0 < x ^ y := rpow_pos_of_pos hx y

/-- ORACLE: spectral-theory/GammaGaussLimit.v : Rpower_bound_compact.
`t^p ≤ a^p + b^p` for `0 < a ≤ t ≤ b`. -/
theorem Rpower_bound_compact (a b t p : ℝ) (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
    t ^ p ≤ a ^ p + b ^ p := by
  rcases le_total 0 p with hp | hp
  · have := rpow_le_rpow (ha.le.trans hat) htb hp
    linarith [rpow_nonneg ha.le p]
  · have := rpow_le_rpow_of_nonpos ha hat hp
    linarith [rpow_nonneg (ha.le.trans (hat.trans htb)) p]

/-- ORACLE: spectral-theory/GammaGaussLimit.v : recip_lin_cv0. `C/(N − b) → 0`. -/
theorem recip_lin_cv0 (C b : ℝ) :
    Tendsto (fun N : ℕ => C * ((N : ℝ) - b)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (N : ℝ) - b) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right _ (-b) tendsto_natCast_atTop_atTop
  simpa using (tendsto_inv_atTop_zero.comp h).const_mul C

/-- ORACLE: spectral-theory/GammaGaussLimit.v : Un_cv_const_minus. -/
theorem Un_cv_const_minus (w : ℕ → ℝ) (c : ℝ) (h : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun N => c - w N) atTop (𝓝 c) := by
  simpa using tendsto_const_nhds.sub h

/-- ORACLE: spectral-theory/GammaGaussLimit.v : gnk_sub_tnk_bounds.
`0 ≤ gnk s 1 t − tnk s N t ≤ (a^{s−1} + b^{s−1}) · b²/(N − b)` on `[a, b]`, `b < N`. -/
theorem gnk_sub_tnk_bounds (s a b : ℝ) (N : ℕ) (t : ℝ) (ha : 0 < a) (hat : a ≤ t)
    (htb : t ≤ b) (hbN : b < N) :
    0 ≤ gnk s 1 t - tnk s N t ∧
      gnk s 1 t - tnk s N t ≤ (a ^ (s - 1) + b ^ (s - 1)) * (b * b / (N - b)) := by
  have ht : 0 < t := ha.trans_le hat
  have hdiff : gnk s 1 t - tnk s N t = t ^ (s - 1) * (exp (-t) - (1 - t / N) ^ N) := by
    simp only [gnk, tnk, one_mul]; ring
  have hlow := GammaGaussBounds.one_minus_pow_le_exp t N ht.le (by linarith)
  have hp : 0 ≤ t ^ (s - 1) := rpow_nonneg ht.le _
  rw [hdiff]
  refine ⟨mul_nonneg hp (by linarith), ?_⟩
  have hup := exp_sub_pow_bound t N ht (by linarith)
  have hmono : t * t / (N - t) ≤ b * b / (N - b) :=
    div_le_div₀ (mul_self_nonneg b) (mul_self_le_mul_self ht.le htb) (by linarith)
      (by linarith)
  exact mul_le_mul (Rpower_bound_compact a b t (s - 1) ha hat htb) (hup.trans hmono)
    (by linarith) (by linarith [rpow_nonneg ha.le (s - 1), rpow_nonneg (ha.le.trans
      (hat.trans htb)) (s - 1)])

/-- ORACLE: spectral-theory/GammaGaussLimit.v : int_diff_bound.
`0 ≤ ∫ₐᵇ gnk s 1 − ∫ₐᵇ tnk s N ≤ (b − a)(a^{s−1} + b^{s−1}) b² /(N − b)`. -/
theorem int_diff_bound (s a b : ℝ) (N : ℕ) (ha : 0 < a) (hab : a ≤ b) (hbN : b < N) :
    0 ≤ (∫ t in a..b, gnk s 1 t) - ∫ t in a..b, tnk s N t ∧
      (∫ t in a..b, gnk s 1 t) - (∫ t in a..b, tnk s N t) ≤
        (b - a) * (a ^ (s - 1) + b ^ (s - 1)) * (b * b) * ((N : ℝ) - b)⁻¹ := by
  rw [← intervalIntegral.integral_sub (Hf_near s 1 a b ha hab) (Hf_tnk s N a b ha hab)]
  refine ⟨intervalIntegral.integral_nonneg hab fun t ht =>
    (gnk_sub_tnk_bounds s a b N t ha ht.1 ht.2 hbN).1, ?_⟩
  have hm := intervalIntegral.integral_mono_on hab
    ((Hf_near s 1 a b ha hab).sub (Hf_tnk s N a b ha hab)) intervalIntegrable_const
    fun t ht => (gnk_sub_tnk_bounds s a b N t ha ht.1 ht.2 hbN).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  calc _ ≤ _ := hm
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- ORACLE: spectral-theory/GammaGaussLimit.v : compact_cv.
`∫ₐᵇ tnk s N → ∫ₐᵇ gnk s 1` on every compact `[a, b] ⊂ (0, ∞)`. -/
theorem compact_cv (s a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun N : ℕ => ∫ t in a..b, tnk s N t) atTop (𝓝 (∫ t in a..b, gnk s 1 t)) := by
  set G := ∫ t in a..b, gnk s 1 t
  have hev := tendsto_natCast_atTop_atTop.eventually_gt_atTop b
  have hsq : Tendsto (fun N : ℕ => G - ∫ t in a..b, tnk s N t) atTop (𝓝 0) :=
    squeeze_zero' (hev.mono fun N hN => (int_diff_bound s a b N ha hab hN).1)
      (hev.mono fun N hN => (int_diff_bound s a b N ha hab hN).2)
      (recip_lin_cv0 _ b)
  exact (Un_cv_const_minus _ G hsq).congr fun N => by ring

/-- ORACLE: spectral-theory/GammaGaussLimit.v : gnk_int_nonneg. -/
theorem gnk_int_nonneg (s a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ ∫ t in a..b, gnk s 1 t :=
  intervalIntegral.integral_nonneg hab fun _ ht => gnk_nonneg' s 1 (ha.le.trans ht.1)

/-- ORACLE: spectral-theory/GammaGaussLimit.v : betaI_sub_le.
`∫ₐᵇ bnk s N ≤ betaI s N` for `0 < a ≤ b ≤ 1`. -/
theorem betaI_sub_le (s : ℝ) (N : ℕ) (hs : 0 < s) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hb1 : b ≤ 1) : ∫ u in a..b, bnk s N u ≤ betaI s N :=
  intervalIntegral.integral_mono_interval ha.le hab hb1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => bnk_nonneg s N u hu.1 hu.2)
    (bnk_int01 s N hs)

theorem gnk_one_eq (s : ℝ) : gnk s 1 = fun x => exp (-x) * x ^ (s - 1) := by
  funext x; simp only [gnk, one_mul]; ring

/-- `∫ₐᵇ gnk s 1 ≤ Γ(s)` for `0 ≤ a ≤ b`. -/
theorem gnk_int_le_Gam (s : ℝ) (hs : 0 < s) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, gnk s 1 t ≤ Gam s := by
  rw [Gam_eq_Gamma s hs, Real.Gamma_eq_integral hs, intervalIntegral.integral_of_le hab,
    gnk_one_eq]
  refine setIntegral_mono_set (Real.GammaIntegral_convergent hs)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt hx) _)) ?_
  exact Eventually.of_forall fun x hx => (lt_of_le_of_lt ha hx.1 : (0 : ℝ) < x)

/-- ORACLE: spectral-theory/GammaGaussLimit.v : gnk_sub_le_Gam.
`∫ₐᵇ gnk s 1 ≤ Γ(s)` for `0 < a ≤ b`. -/
theorem gnk_sub_le_Gam (s : ℝ) (hs : 0 < s) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, gnk s 1 t ≤ Gam s :=
  gnk_int_le_Gam s hs a b ha.le hab

/-- ORACLE: spectral-theory/GammaGaussLimit.v : Un_cv_le_const. -/
theorem Un_cv_le_const (U : ℕ → ℝ) (l B : ℝ) (h : ∀ n, U n ≤ B)
    (hU : Tendsto U atTop (𝓝 l)) : l ≤ B :=
  le_of_tendsto' hU h

/-- ORACLE: spectral-theory/GammaGaussLimit.v : tnk_le_gnk_int.
`∫ₐᵇ tnk s N ≤ ∫ₐᵇ gnk s 1` for `0 < a ≤ b ≤ N`. -/
theorem tnk_le_gnk_int (s : ℝ) (N : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbN : b ≤ N) :
    ∫ t in a..b, tnk s N t ≤ ∫ t in a..b, gnk s 1 t := by
  refine intervalIntegral.integral_mono_on hab (Hf_tnk s N a b ha hab) (Hf_near s 1 a b ha hab)
    fun t ht => ?_
  have ht0 : 0 < t := ha.trans_le ht.1
  have := GammaGaussBounds.one_minus_pow_le_exp t N ht0.le (ht.2.trans hbN)
  simp only [tnk, gnk, one_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left this (rpow_nonneg ht0.le _)

/-- ORACLE: spectral-theory/GammaGaussLimit.v : lower_bound.
`∫ₐᵇ tnk s N ≤ N^s · betaI s N` for `0 < a ≤ b ≤ N`. -/
theorem lower_bound (s : ℝ) (N : ℕ) (hs : 0 < s) (hN : 1 ≤ N) (a b : ℝ) (ha : 0 < a)
    (hab : a ≤ b) (hbN : b ≤ N) : ∫ t in a..b, tnk s N t ≤ (N : ℝ) ^ s * betaI s N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [cov_general s N a b hs hN ha hab hbN]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hNr.le _)
  exact betaI_sub_le s N hs _ _ (div_pos ha hNr) (div_le_div_of_nonneg_right hab hNr.le)
    ((div_le_one hNr).2 hbN)

/-- `N^s · betaI s N = ∫₀ᴺ (1 − t/N)^N t^{s−1} dt` (`N ≥ 1`). -/
theorem betaI_scaled_eq (s : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ s * betaI s N = ∫ t in (0 : ℝ)..N, tnk s N t := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [intervalIntegral.integral_congr_ae (g := fun t => (N : ℝ) ^ s * (N : ℝ)⁻¹ *
      bnk s N (t / N)) (Eventually.of_forall fun t ht => by
        rw [uIoc_of_le hNr.le] at ht; exact tnk_eq_bnk s N t hNr ht.1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hNr.ne',
    smul_eq_mul, zero_div, div_self hNr.ne', betaI]
  field_simp

/-- ORACLE: spectral-theory/GammaGaussLimit.v : upper_bound. `N^s · betaI s N ≤ Γ(s)`. -/
theorem upper_bound (s : ℝ) (N : ℕ) (hs : 0 < s) (hN : 1 ≤ N) :
    (N : ℝ) ^ s * betaI s N ≤ Gam s := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [betaI_scaled_eq s N hN]
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (s - 1)) volume 0 N :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (tnk s N) volume 0 N :=
    hr.continuousOn_mul ((continuous_const.sub (continuous_id.div_const _)).pow N).continuousOn
  have h2 : IntervalIntegrable (gnk s 1) volume 0 N :=
    hr.mul_continuousOn (continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  refine le_trans (intervalIntegral.integral_mono_on hNr.le h1 h2 fun t ht => ?_)
    (gnk_int_le_Gam s hs 0 N le_rfl hNr.le)
  have := GammaGaussBounds.one_minus_pow_le_exp t N ht.1 ht.2
  simp only [tnk, gnk, one_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left this (rpow_nonneg ht.1 _)

/-- ORACLE: spectral-theory/GammaGaussLimit.v : Gam_approx.
`∫_d^A gnk s 1` is within `ε` of `Γ(s)` for suitable `0 < d ≤ A`. -/
theorem Gam_approx (s : ℝ) (hs : 0 < s) (eps : ℝ) (heps : 0 < eps) :
    ∃ d A : ℝ, 0 < d ∧ d ≤ A ∧ Gam s - ∫ t in d..A, gnk s 1 t < eps := by
  have hI : IntegrableOn (gnk s 1) (Ioi 0) := by
    rw [gnk_one_eq]; exact Real.GammaIntegral_convergent hs
  have hGam : Gam s = ∫ x in Ioi (0 : ℝ), gnk s 1 x := by
    rw [Gam_eq_Gamma s hs, Real.Gamma_eq_integral hs, gnk_one_eq]
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hI tendsto_id
  rw [← hGam] at h1
  obtain ⟨A, hA1, hA⟩ := ((tendsto_id.eventually_ge_atTop (1 : ℝ)).and
    (h1.eventually (lt_mem_nhds (by linarith : Gam s - eps / 2 < Gam s)))).exists
  simp only [id] at hA1 hA
  have hIA : IntegrableOn (gnk s 1) (uIcc 0 A) := by
    rw [uIcc_of_le (by linarith)]
    exact hI.mono_set Ioc_subset_Ioi_self |>.congr_set_ae Ioc_ae_eq_Icc.symm
  have hc := intervalIntegral.continuousOn_primitive_interval hIA
  have h0 : (0 : ℝ) ∈ uIcc 0 A := by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 (hc 0 h0) (eps / 2) (by linarith)
  set d := min (δ / 2) A
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  have hdA : d ≤ A := min_le_right _ _
  have hdmem : d ∈ uIcc 0 A := by rw [uIcc_of_le (by linarith)]; exact ⟨hd0.le, hdA⟩
  have hdist : dist d 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hd0]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hsmall := hδc hdmem hdist
  simp only [intervalIntegral.integral_same, Real.dist_eq, sub_zero] at hsmall
  have hiA : IntervalIntegrable (gnk s 1) volume 0 A :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
      (by rwa [uIcc_of_le (by linarith)] at hIA)
  have hid : IntervalIntegrable (gnk s 1) volume 0 d := hiA.mono_set (by
    rw [uIcc_of_le hd0.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hdA)
  refine ⟨d, A, hd0, hdA, ?_⟩
  rw [← intervalIntegral.integral_interval_sub_left hiA hid]
  have := (abs_lt.1 hsmall).2
  linarith

/-- **mathlib identification.** `N^s · betaI s N = Real.GammaSeq s N` for every `N`, `s > 0`
(`GammaSeq s N = N^s N! / ∏_{j ≤ N} (s + j)`). -/
theorem betaI_eq_GammaSeq (s : ℝ) (hs : 0 < s) (N : ℕ) :
    (N : ℝ) ^ s * betaI s N = Real.GammaSeq s N := by
  rw [betaI_eq N s hs, Real.GammaSeq, prodshift_eq_prod, mul_div_assoc]

/-- ORACLE: spectral-theory/GammaGaussLimit.v : gauss_limit.
`N^s · betaI s N → Γ(s)` for `s > 0` (`Gam s = Real.Gamma s`: `gauss_limit_Gamma`). -/
theorem gauss_limit (s : ℝ) (hs : 0 < s) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ s * betaI s N) atTop (𝓝 (Gam s)) := by
  rw [Gam_eq_Gamma s hs]
  exact (Real.GammaSeq_tendsto_Gamma s).congr fun N => (betaI_eq_GammaSeq s hs N).symm

/-- **mathlib identification.** `gauss_limit` with the limit `Real.Gamma s`. -/
theorem gauss_limit_Gamma (s : ℝ) (hs : 0 < s) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ s * betaI s N) atTop (𝓝 (Real.Gamma s)) := by
  simpa [Gam_eq_Gamma s hs] using gauss_limit s hs

/-- ORACLE: spectral-theory/GammaGaussLimit.v : gauss_limit_fact.
The Gauss limit in closed form: `N^s N! / (s(s+1)⋯(s+N)) → Γ(s)` for `s > 0`. -/
theorem gauss_limit_fact (s : ℝ) (hs : 0 < s) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ s * ((N.factorial : ℝ) / prodshift s (N + 1))) atTop
      (𝓝 (Gam s)) :=
  (gauss_limit s hs).congr fun N => by rw [betaI_eq N s hs]

end TDLean.Spectral.GammaGaussLimit
