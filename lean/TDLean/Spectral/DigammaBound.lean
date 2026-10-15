/-
  TDLean.Spectral.DigammaBound

  ORACLE: spectral-theory/DigammaBound.v

  WHAT THE ROCQ FILE PROVES. A one-sided logarithmic bound for the real part of digamma on the
  strip `0 < Re z ≤ 1`:
      `Re ψ(z) ≤ 3 + ½ log (1 + (Im z)²)`            (`digamma_Re_bound`),
  and its half-argument form `Re ψ(s/2) ≤ 3 + log (1 + |Im s|)` for `0 < Re s ≤ 2`
  (`digamma_half_log_bound`). Method: from `DigammaSeries.digamma_series`,
  `−Re(gterm k z) = a/(k(k+a)) + b²/((k+a)((k+a)²+b²))` (`z = a + ib`, `k = n+1`), the first
  piece `≤ 1/k²` (sums to `≤ 2`, `GammaCWeierstrass.invsq_bound`), the second
  `≤ fk b k = b²/(k(k²+b²))`, and `Σ fk b k ≤ 1 + ½ log(1+b²)` by telescoping against the
  primitive `Gk b x = log x − ½ log(x²+b²)` (`dGk`, `fk_dec`, `fk_step` by the MVT,
  `fk_sum_tel`, `Gk_le0`, `fk_sum_bound`). All 19 Rocq results are ported with their names;
  `fk`, `Gk` are definitions.

  TRANSCRIPTION. `sum_f_R0 f N` is `∑ n ∈ range (N+1), f n`; `INR (S n)` is `(n : ℝ) + 1`;
  `Un_cv` is `Tendsto … atTop (𝓝 ·)`; `derivable_pt_lim` is `HasDerivAt`; `mkC a b` is
  `(⟨a, b⟩ : ℂ)`. Rocq's `ln` is `Real.log`: every argument is positive (`fk`, `Gk` are only
  used at `x > 0`, where `x² + b² > 0`).

  MATHLIB IDENTIFICATIONS (beyond Rocq). `re_logDeriv_Gamma_le`: the bound for
  `logDeriv Complex.Gamma` (mathlib's `Γ'/Γ`, witness-free), and `re_logDeriv_Gamma_half_le`:
  `Re (Γ'/Γ)(s/2) ≤ 3 + log (1 + |Im s|)` on `0 < Re s ≤ 2` — the form used with
  `ExplicitFormulaDigamma.logDeriv_Gamma_half` in `ζ'/ζ`.

  FINDINGS. All true as stated, none vacuous. The bound is one-sided (an upper bound on `Re ψ`;
  `Re ψ(z) → −∞` as `z → 0`), and the constant `3` drops `−γ − Re(1/z) ≤ 0`. As in
  `DigammaSeries`, `digamma z dG` is `Γ'/Γ` only through the hypothesis that `dG` is a
  derivative of `GammaC` at `z`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DigammaSeries
import TDLean.Spectral.GammaCWeierstrass
import TDLean.Spectral.CSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TDLean.Spectral.DigammaBound

open Finset Filter Topology Complex
open TDLean.Spectral.GammaC (GammaC)
open TDLean.Spectral.GammaCLogSum (Sderiv hasSum_Sderiv)
open TDLean.Spectral.GammaCLogTerm (gterm)
open TDLean.Spectral.EulerMascheroni (gamma gamma_nonneg)
open TDLean.Spectral.ExplicitFormulaDigamma (digamma digamma_GammaC hasDerivAt_GammaC_deriv)
open TDLean.Spectral.CZetaXiComplex (halfz halfz_eq)

/-! ## A. The telescoping majorant -/

/-- ORACLE (definition): spectral-theory/DigammaBound.v : fk. `b²/(x(x² + b²))`. -/
noncomputable def fk (b x : ℝ) : ℝ := b ^ 2 / (x * (x ^ 2 + b ^ 2))

/-- ORACLE (definition): spectral-theory/DigammaBound.v : Gk.
`log x − ½ log (x² + b²)`, a primitive of `fk b` on `x > 0`. -/
noncomputable def Gk (b x : ℝ) : ℝ := Real.log x - 2⁻¹ * Real.log (x ^ 2 + b ^ 2)

/-- ORACLE: spectral-theory/DigammaBound.v : sq_pos. -/
theorem sq_pos (b x : ℝ) (Hx : 0 < x) : 0 < x ^ 2 + b ^ 2 := by positivity

/-- ORACLE: spectral-theory/DigammaBound.v : dGk. `Gk' = fk` on `x > 0`. -/
theorem dGk (b x : ℝ) (Hx : 0 < x) : HasDerivAt (Gk b) (fk b x) x := by
  have Hq := sq_pos b x Hx
  have h1 := Real.hasDerivAt_log Hx.ne'
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 + b ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (b ^ 2)
  have h3 := (h2.log Hq.ne').const_mul (2⁻¹ : ℝ)
  have h := h1.sub h3
  convert h using 1
  unfold fk
  field_simp
  ring

/-- ORACLE: spectral-theory/DigammaBound.v : fk_dec. `fk b` is antitone on `x > 0`. -/
theorem fk_dec (b u v : ℝ) (Hu : 0 < u) (Huv : u ≤ v) : fk b v ≤ fk b u := by
  have Hv : 0 < v := Hu.trans_le Huv
  have Hdu : 0 < u * (u ^ 2 + b ^ 2) := mul_pos Hu (sq_pos b u Hu)
  have Hle : u * (u ^ 2 + b ^ 2) ≤ v * (v ^ 2 + b ^ 2) := by
    have : v * (v ^ 2 + b ^ 2) - u * (u ^ 2 + b ^ 2)
        = (v - u) * (v ^ 2 + u * v + u ^ 2 + b ^ 2) := by ring
    have h2 : 0 ≤ v ^ 2 + u * v + u ^ 2 + b ^ 2 := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 Huv) h2]
  unfold fk
  exact div_le_div_of_nonneg_left (by positivity) Hdu Hle

/-- ORACLE: spectral-theory/DigammaBound.v : fk_step.
The MVT step: `fk b (n+1) ≤ Gk b (n+1) − Gk b n` for `n ≥ 1`. -/
theorem fk_step (b : ℝ) (n : ℕ) (Hn : 1 ≤ n) :
    fk b ((n : ℝ) + 1) ≤ Gk b ((n : ℝ) + 1) - Gk b n := by
  have Hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Hn
  have Hlt : (n : ℝ) < n + 1 := by linarith
  have Hc : ContinuousOn (Gk b) (Set.Icc (n : ℝ) (n + 1)) := fun x hx =>
    (dGk b x (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (Gk b) (fk b) Hlt Hc
    (fun x hx => dGk b x (by linarith [hx.1]))
  rw [show (n : ℝ) + 1 - n = 1 by ring, div_one] at hcs
  rw [← hcs]
  exact fk_dec b c _ (by linarith [hc.1]) hc.2.le

/-- ORACLE: spectral-theory/DigammaBound.v : fk_sum_tel.
`Σ_{n ≤ M} fk b (n+1) ≤ fk b 1 + Gk b (M+1) − Gk b 1`. -/
theorem fk_sum_tel (b : ℝ) (M : ℕ) :
    ∑ n ∈ range (M + 1), fk b ((n : ℝ) + 1) ≤ fk b 1 + Gk b ((M : ℝ) + 1) - Gk b 1 := by
  induction M with
  | zero => simp
  | succ M IH =>
    rw [sum_range_succ]
    have Hs := fk_step b (M + 1) (by omega)
    push_cast at Hs ⊢
    linarith

/-- ORACLE: spectral-theory/DigammaBound.v : Gk_le0. `Gk b x ≤ 0` for `x ≥ 1`. -/
theorem Gk_le0 (b x : ℝ) (Hx : 1 ≤ x) : Gk b x ≤ 0 := by
  have Hx0 : 0 < x := by linarith
  have Hsq : Real.log (x ^ 2) ≤ Real.log (x ^ 2 + b ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith [sq_nonneg b])
  have Hln : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [Real.log_pow]; norm_num
  unfold Gk; linarith

/-- ORACLE: spectral-theory/DigammaBound.v : fk_sum_bound.
`Σ_{n ≤ M} fk b (n+1) ≤ 1 + ½ log (1 + b²)`, uniformly in `M`. -/
theorem fk_sum_bound (b : ℝ) (M : ℕ) :
    ∑ n ∈ range (M + 1), fk b ((n : ℝ) + 1) ≤ 1 + 2⁻¹ * Real.log (1 + b ^ 2) := by
  have H := fk_sum_tel b M
  have H1 : fk b 1 ≤ 1 := by
    unfold fk
    rw [div_le_one (by positivity)]
    linarith
  have H2 : Gk b ((M : ℝ) + 1) ≤ 0 := Gk_le0 b _ (by linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
  have H3 : Gk b 1 = -(2⁻¹ * Real.log (1 + b ^ 2)) := by
    simp [Gk]
  linarith

/-! ## B. The termwise split -/

/-- ORACLE: spectral-theory/DigammaBound.v : Re_gterm_val.
`Re gterm n (a + ib) = (k+a)/((k+a)² + b²) − 1/k`, `k = n + 1`. -/
theorem Re_gterm_val (n : ℕ) (a b : ℝ) :
    (gterm n ⟨a, b⟩).re
      = ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) * ((n : ℝ) + 1 + a) + b * b)
        - ((n : ℝ) + 1)⁻¹ := by
  have e1 : ((n : ℂ) + 1 + ⟨a, b⟩) = ⟨(n : ℝ) + 1 + a, b⟩ := by
    apply Complex.ext <;> simp
  have e2 : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [gterm, Complex.sub_re, e1, e2, ← Complex.ofReal_inv, Complex.ofReal_re,
    Complex.inv_re, Complex.normSq_mk]

/-- ORACLE: spectral-theory/DigammaBound.v : neg_Re_gterm_le.
For `0 < a ≤ 1`: `−Re gterm n (a + ib) ≤ 1/k² + fk b k`, `k = n + 1`. -/
theorem neg_Re_gterm_le (n : ℕ) (a b : ℝ) (Ha : 0 < a) (Ha1 : a ≤ 1) :
    -(gterm n ⟨a, b⟩).re ≤ (((n : ℝ) + 1) ^ 2)⁻¹ + fk b ((n : ℝ) + 1) := by
  set k : ℝ := (n : ℝ) + 1 with hk
  have Hk : 1 ≤ k := by rw [hk]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have Hk0 : 0 < k := by linarith
  have Hka : 0 < k + a := by linarith
  have Hq : 0 < (k + a) * (k + a) + b * b := by nlinarith [mul_pos Hka Hka, sq_nonneg b]
  rw [Re_gterm_val]
  have Hsplit : -((k + a) / ((k + a) * (k + a) + b * b) - k⁻¹)
      = a / (k * (k + a)) + b ^ 2 / ((k + a) * ((k + a) ^ 2 + b ^ 2)) := by
    field_simp; ring
  rw [Hsplit]
  apply add_le_add
  · rw [div_le_iff₀ (by positivity)]
    have : (k ^ 2)⁻¹ * (k * (k + a)) = (k + a) / k := by field_simp
    rw [this, le_div_iff₀ Hk0]
    nlinarith
  · unfold fk
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have h1 : k ≤ k + a := by linarith
    have h2 : k ^ 2 + b ^ 2 ≤ (k + a) ^ 2 + b ^ 2 := by nlinarith
    exact mul_le_mul h1 h2 (by positivity) Hka.le

/-! ## C. Summing, and passing to the limit -/

/-- ORACLE: spectral-theory/DigammaBound.v : sum_f_R0_opp. -/
theorem sum_f_R0_opp (f : ℕ → ℝ) (N : ℕ) :
    -∑ k ∈ range (N + 1), f k = ∑ k ∈ range (N + 1), -f k := by
  rw [sum_neg_distrib]

/-- ORACLE: spectral-theory/DigammaBound.v : sum_f_R0_split2. -/
theorem sum_f_R0_split2 (f g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), (f k + g k) = ∑ k ∈ range (N + 1), f k + ∑ k ∈ range (N + 1), g k :=
  sum_add_distrib

/-- ORACLE: spectral-theory/DigammaBound.v : Un_cv_opp. -/
theorem Un_cv_opp (u : ℕ → ℝ) (l : ℝ) (H : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => -u n) atTop (𝓝 (-l)) := H.neg

/-- ORACLE: spectral-theory/DigammaBound.v : Un_cv_cst. -/
theorem Un_cv_cst (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/DigammaBound.v : mkC_eta. -/
theorem mkC_eta (z : ℂ) : (⟨z.re, z.im⟩ : ℂ) = z := rfl

/-- ORACLE: spectral-theory/DigammaBound.v : Sderiv_Re_bound.
For `0 < Re z ≤ 1`: `−Re (Σ_k gterm k z) ≤ 3 + ½ log (1 + (Im z)²)`. -/
theorem Sderiv_Re_bound (z : ℂ) (Ha : 0 < z.re) (Ha1 : z.re ≤ 1) :
    -(Sderiv z).re ≤ 3 + 2⁻¹ * Real.log (1 + z.im ^ 2) := by
  have HS := (Complex.hasSum_re (hasSum_Sderiv z Ha)).tendsto_sum_nat
  have HP : Tendsto (fun N => -∑ k ∈ range (N + 1), (gterm k z).re) atTop
      (𝓝 (-(Sderiv z).re)) :=
    Un_cv_opp _ _ (HS.comp (tendsto_add_atTop_nat 1))
  refine le_of_tendsto' HP fun N => ?_
  rw [sum_f_R0_opp]
  calc ∑ k ∈ range (N + 1), -(gterm k z).re
      ≤ ∑ k ∈ range (N + 1), ((((k : ℝ) + 1) ^ 2)⁻¹ + fk z.im ((k : ℝ) + 1)) :=
        sum_le_sum fun k _ => by
          have := neg_Re_gterm_le k z.re z.im Ha Ha1
          rwa [mkC_eta] at this
    _ ≤ 3 + 2⁻¹ * Real.log (1 + z.im ^ 2) := by
      rw [sum_f_R0_split2]
      have H1 : ∑ k ∈ range (N + 1), (((k : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
        have h := GammaCWeierstrass.invsq_bound (N + 1)
        rw [sum_range_succ'] at h
        push_cast at h
        simpa using h
      have H2 := fk_sum_bound z.im N
      linarith

/-! ## D. The digamma bound -/

/-- ORACLE: spectral-theory/DigammaBound.v : digamma_Re_bound.
For `0 < Re z ≤ 1` and `dG` a derivative of `GammaC` at `z`:
`Re ψ(z) ≤ 3 + ½ log (1 + (Im z)²)`. -/
theorem digamma_Re_bound (z dG : ℂ) (Ha : 0 < z.re) (Ha1 : z.re ≤ 1)
    (HdG : HasDerivAt GammaC dG z) :
    (digamma z dG).re ≤ 3 + 2⁻¹ * Real.log (1 + z.im ^ 2) := by
  rw [DigammaSeries.digamma_series z dG Ha HdG]
  have Hval : (-(z⁻¹ + (gamma : ℂ) + Sderiv z)).re = -(z⁻¹).re - gamma - (Sderiv z).re := by
    simp; ring
  rw [Hval]
  have Hinv : 0 ≤ (z⁻¹).re := by
    rw [Complex.inv_re]; exact div_nonneg Ha.le (Complex.normSq_nonneg z)
  have Hg := gamma_nonneg
  have HS := Sderiv_Re_bound z Ha Ha1
  linarith

/-! ## E. `ψ(s/2)` on `0 < Re s ≤ 2` -/

/-- ORACLE: spectral-theory/DigammaBound.v : halfz_Re. -/
theorem halfz_Re (s : ℂ) : (halfz s).re = 2⁻¹ * s.re := by simp [halfz]

/-- ORACLE: spectral-theory/DigammaBound.v : halfz_Im. -/
theorem halfz_Im (s : ℂ) : (halfz s).im = 2⁻¹ * s.im := by simp [halfz]

/-- `½ log (1 + (t/2)²) ≤ log (1 + |t|)`. -/
theorem half_log_le (t : ℝ) : 2⁻¹ * Real.log (1 + (2⁻¹ * t) ^ 2) ≤ Real.log (1 + |t|) := by
  have Hb : 0 ≤ |t| := abs_nonneg t
  have Hle : 1 + (2⁻¹ * t) ^ 2 ≤ (1 + |t|) ^ 2 := by
    have : (2⁻¹ * t) ^ 2 = 4⁻¹ * |t| ^ 2 := by rw [sq_abs]; ring
    rw [this]; nlinarith
  have Hln := Real.log_le_log (by positivity) Hle
  rw [Real.log_pow] at Hln
  push_cast at Hln
  linarith

/-- ORACLE: spectral-theory/DigammaBound.v : digamma_half_log_bound.
For `0 < Re s ≤ 2` and `dG` a derivative of `GammaC` at `s/2`:
`Re ψ(s/2) ≤ 3 + log (1 + |Im s|)`. -/
theorem digamma_half_log_bound (s dG : ℂ) (Hs : 0 < s.re) (Hs2 : s.re ≤ 2)
    (HdG : HasDerivAt GammaC dG (halfz s)) :
    (digamma (halfz s) dG).re ≤ 3 + Real.log (1 + |s.im|) := by
  have Ha : 0 < (halfz s).re := by rw [halfz_Re]; linarith
  have Ha1 : (halfz s).re ≤ 1 := by rw [halfz_Re]; linarith
  have H := digamma_Re_bound (halfz s) dG Ha Ha1 HdG
  rw [halfz_Im] at H
  linarith [half_log_le s.im]

/-! ## Beyond Rocq: mathlib's `Γ'/Γ` -/

/-- **`Re (Γ'/Γ)(z) ≤ 3 + ½ log (1 + (Im z)²)`** on `0 < Re z ≤ 1`, witness-free
(mathlib's `logDeriv Complex.Gamma`). -/
theorem re_logDeriv_Gamma_le (z : ℂ) (Ha : 0 < z.re) (Ha1 : z.re ≤ 1) :
    (logDeriv Complex.Gamma z).re ≤ 3 + 2⁻¹ * Real.log (1 + z.im ^ 2) := by
  rw [← digamma_GammaC z Ha]
  exact digamma_Re_bound z _ Ha Ha1 (hasDerivAt_GammaC_deriv z Ha)

/-- **`Re (Γ'/Γ)(s/2) ≤ 3 + log (1 + |Im s|)`** on `0 < Re s ≤ 2` (mathlib's
`logDeriv Complex.Gamma`). -/
theorem re_logDeriv_Gamma_half_le (s : ℂ) (Hs : 0 < s.re) (Hs2 : s.re ≤ 2) :
    (logDeriv Complex.Gamma (s / 2)).re ≤ 3 + Real.log (1 + |s.im|) := by
  have Ha : 0 < (halfz s).re := by rw [halfz_Re]; linarith
  have H := digamma_half_log_bound s _ Hs Hs2 (hasDerivAt_GammaC_deriv _ Ha)
  rwa [digamma_GammaC _ Ha, halfz_eq] at H

/-- The `Γ`-half term of `ζ'/ζ`: `Re logDeriv (w ↦ Γ(w/2)) s ≤ (3 + log (1 + |Im s|))/2`
on `0 < Re s ≤ 2`. -/
theorem re_logDeriv_Gamma_half_term_le (s : ℂ) (Hs : 0 < s.re) (Hs2 : s.re ≤ 2) :
    (logDeriv (fun w => Complex.Gamma (w / 2)) s).re ≤ (3 + Real.log (1 + |s.im|)) / 2 := by
  rw [ExplicitFormulaDigamma.logDeriv_Gamma_half s Hs]
  have H := re_logDeriv_Gamma_half_le s Hs Hs2
  have : (1 / 2 * logDeriv Complex.Gamma (s / 2)).re
      = 1 / 2 * (logDeriv Complex.Gamma (s / 2)).re := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [this]; linarith

end TDLean.Spectral.DigammaBound
