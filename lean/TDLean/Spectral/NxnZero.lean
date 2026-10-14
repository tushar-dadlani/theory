/-
  TDLean.Spectral.NxnZero

  ORACLE: spectral-theory/NxnZero.v

  What the Rocq file proves (over the classical `Reals`). Eight results:
  * `ber2`: second-order Bernoulli, `h ≥ 0 → 1 + n h + n(n-1)/2 · h² ≤ (1 + h)^n`;
  * `squeeze0`, `Un_cv_const`, `Un_cv_shift`, `sum_rec`: convergence/sum bookkeeping;
  * `nxn_zero`: `0 ≤ x < 1 → n · x^n → 0`;
  * `key`: `(1 - x) · ∑_{k≤N} k x^k = ∑_{k≤N+1} x^k - 1 - (N+1) x^{N+1}`;
  * `number_series`: `0 ≤ x < 1 → ∑_{k≤N} k x^k → x / (1 - x)²`.

  Transcription. `Un_cv u l` is `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`); `sum_f_R0 f N`
  is `∑ i ∈ range (N + 1), f i` (`CoqReals.sum_f_R0_eq`); `nsumR`, `geomR` are defined with
  `CoqReals.sum_f_R0` as in Rocq, with `nsumR_eq`, `geomR_eq` giving the `Finset` form.

  mathlib identifications. `nxn_zero` is `tendsto_self_mul_const_pow_of_lt_one`;
  `number_series` is `hasSum_coe_mul_geometric_of_norm_lt_one` read through partial sums
  (the proof below follows the Rocq route through `key` instead). `ber2` is not in mathlib
  in this form (mathlib has the first-order `one_add_mul_le_pow`). `squeeze0` is
  `squeeze_zero'`, `Un_cv_const` is `tendsto_const_nhds`, `Un_cv_shift` is
  `Tendsto.comp (tendsto_add_atTop_nat 1)`.

  Findings. All 8 statements are correct. The hypothesis `0 ≤ x` in `nxn_zero` and
  `number_series` is unnecessary: both hold for `|x| < 1` (`nxn_zero_abs`,
  `number_series_abs`, and `number_series_hasSum`, the unconditional sum). The comment
  "the lemma LadderDerivR flagged as missing (not in stdlib)" refers to Rocq's stdlib; it
  is in mathlib. Axioms: tier L1, as the Rocq file's classical `Reals`.
-/
import TDLean.Spectral.EulerFactorR
import TDLean.Spectral.CoqReals
import Mathlib.Analysis.SpecificLimits.Normed

namespace TDLean.Spectral.NxnZero

open Filter Topology Finset TDLean.Spectral.EulerFactorR TDLean.Spectral.CoqReals

/-- ORACLE: spectral-theory/NxnZero.v : ber2. Second-order Bernoulli inequality. -/
theorem ber2 (n : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    1 + n * h + n * (n - 1) / 2 * h ^ 2 ≤ (1 + h) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hq : (0 : ℝ) ≤ n * (n - 1) := by
      rcases n with _ | n
      · simp
      · push_cast; nlinarith
    have h3 : 0 ≤ n * (n - 1) * h ^ 3 := mul_nonneg hq (pow_nonneg hh 3)
    have := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + h)
    have e : (1 + h) ^ (n + 1) = (1 + h) * (1 + h) ^ n := by ring
    push_cast
    rw [e]
    nlinarith

/-- ORACLE: spectral-theory/NxnZero.v : squeeze0. (mathlib `squeeze_zero'`.) -/
theorem squeeze0 (u w : ℕ → ℝ) (N0 : ℕ) (hb : ∀ n, N0 ≤ n → 0 ≤ u n ∧ u n ≤ w n)
    (hw : Tendsto w atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) :=
  squeeze_zero' (eventually_atTop.2 ⟨N0, fun n hn => (hb n hn).1⟩)
    (eventually_atTop.2 ⟨N0, fun n hn => (hb n hn).2⟩) hw

/-- ORACLE: spectral-theory/NxnZero.v : Un_cv_const. -/
theorem Un_cv_const (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/NxnZero.v : nxn_zero. `n xⁿ → 0` for `0 ≤ x < 1`
(Rocq proof via `ber2`; here mathlib's `tendsto_self_mul_const_pow_of_lt_one`). -/
theorem nxn_zero (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * x ^ n) atTop (𝓝 0) :=
  tendsto_self_mul_const_pow_of_lt_one hx0 hx1

/-- `nxn_zero` in Rocq's own vocabulary (`Un_cv`). -/
theorem nxn_zero_Un_cv (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Un_cv (fun n : ℕ => (n : ℝ) * x ^ n) 0 :=
  (Un_cv_iff _ _).2 (nxn_zero x hx0 hx1)

/-- `nxn_zero` without `0 ≤ x`. -/
theorem nxn_zero_abs (x : ℝ) (hx : |x| < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * x ^ n) atTop (𝓝 0) :=
  tendsto_self_mul_const_pow_of_abs_lt_one hx

/-- ORACLE: spectral-theory/NxnZero.v : nsumR. `∑_{k≤N} k x^k`. -/
noncomputable def nsumR (x : ℝ) (N : ℕ) : ℝ := sum_f_R0 (fun k => (k : ℝ) * x ^ k) N

/-- ORACLE: spectral-theory/NxnZero.v : geomR. `∑_{k≤N} x^k`. -/
noncomputable def geomR (x : ℝ) (N : ℕ) : ℝ := sum_f_R0 (fun k => x ^ k) N

theorem nsumR_eq (x : ℝ) (N : ℕ) : nsumR x N = ∑ k ∈ range (N + 1), (k : ℝ) * x ^ k :=
  sum_f_R0_eq _ _

theorem geomR_eq (x : ℝ) (N : ℕ) : geomR x N = ∑ k ∈ range (N + 1), x ^ k :=
  sum_f_R0_eq _ _

/-- ORACLE: spectral-theory/NxnZero.v : sum_rec. -/
theorem sum_rec (f : ℕ → ℝ) (N : ℕ) : sum_f_R0 f (N + 1) = sum_f_R0 f N + f (N + 1) := rfl

/-- ORACLE: spectral-theory/NxnZero.v : Un_cv_shift. -/
theorem Un_cv_shift (u : ℕ → ℝ) (l : ℝ) (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => u (n + 1)) atTop (𝓝 l) :=
  h.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/NxnZero.v : key.
`(1 - x) ∑_{k≤N} k x^k = ∑_{k≤N+1} x^k - 1 - (N+1) x^{N+1}`. -/
theorem key (x : ℝ) (N : ℕ) :
    (1 - x) * nsumR x N = geomR x (N + 1) - 1 - ((N + 1 : ℕ) : ℝ) * x ^ (N + 1) := by
  induction N with
  | zero => simp [nsumR, geomR, sum_f_R0]
  | succ N ih =>
    have e1 : nsumR x (N + 1) = nsumR x N + ((N + 1 : ℕ) : ℝ) * x ^ (N + 1) := rfl
    have e2 : geomR x (N + 1 + 1) = geomR x (N + 1) + x ^ (N + 1 + 1) := rfl
    rw [e1, mul_add, ih, e2]
    push_cast; ring

/-- ORACLE: spectral-theory/NxnZero.v : number_series.
`∑_{k≤N} k x^k → x / (1 - x)²` for `0 ≤ x < 1`. -/
theorem number_series (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (nsumR x) atTop (𝓝 (x / (1 - x) ^ 2)) := by
  have hne : 1 - x ≠ 0 := by linarith
  have hG : Tendsto (fun N => geomR x (N + 1)) atTop (𝓝 (1 - x)⁻¹) := by
    have h := geom_limit x (by rw [abs_of_nonneg hx0]; exact hx1)
    refine Un_cv_shift _ _ ?_
    rw [show geomR x = fun n => ∑ k ∈ range (n + 1), x ^ k from funext (geomR_eq x)]
    exact h
  have hNz : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * x ^ (N + 1)) atTop (𝓝 0) :=
    Un_cv_shift (fun n : ℕ => (n : ℝ) * x ^ n) 0 (nxn_zero x hx0 hx1)
  have hlim : Tendsto (fun N => (1 - x) * nsumR x N) atTop (𝓝 ((1 - x)⁻¹ - 1 - 0)) := by
    simp_rw [key]
    exact (hG.sub tendsto_const_nhds).sub hNz
  have := hlim.const_mul (1 - x)⁻¹
  convert this using 1
  · funext N; field_simp
  · congr 1; field_simp; ring

/-- `number_series` for every `|x| < 1`, as an unconditional sum (mathlib
`hasSum_coe_mul_geometric_of_norm_lt_one`). -/
theorem number_series_hasSum (x : ℝ) (hx : |x| < 1) :
    HasSum (fun k : ℕ => (k : ℝ) * x ^ k) (x / (1 - x) ^ 2) :=
  hasSum_coe_mul_geometric_of_norm_lt_one (by simpa using hx)

/-- `number_series` without `0 ≤ x`. -/
theorem number_series_abs (x : ℝ) (hx : |x| < 1) :
    Tendsto (nsumR x) atTop (𝓝 (x / (1 - x) ^ 2)) := by
  have := (tendsto_add_atTop_iff_nat 1).2 (number_series_hasSum x hx).tendsto_sum_nat
  rw [show nsumR x = fun n => ∑ k ∈ range (n + 1), (k : ℝ) * x ^ k from funext (nsumR_eq x)]
  exact this

end TDLean.Spectral.NxnZero
