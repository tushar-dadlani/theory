/-
  TDLean.Spectral.EulerFactorR

  ORACLE: spectral-theory/EulerFactorR.v

  What the Rocq file proves (over the classical `Reals`). Four results:
  * `psumR_closed`: `x ≠ 1 → Σ_{k≤N} x^k = (1 − x^{N+1})/(1 − x)` (stdlib `tech3`);
  * `geom_limit`: `|x| < 1 → infinite_sum (k ↦ x^k) (1/(1 − x))` (stdlib `GP_infinite`);
  * `euler_factor`: `p > 1, s > 0 → infinite_sum (k ↦ (p^{−s})^k) (1/(1 − p^{−s}))`;
  * `euler_factor_analytic`: the conjunction of the three.

  Transcription. Coq `infinite_sum u l` is convergence of the inclusive partial sums
  `Σ_{k≤n} u k → l` (`infinite_sum` below, a `Tendsto`). Coq `Rpower p s = exp (s ln p)` is
  `Real.rpow` for `p > 0` (`Rpower_eq_rpow`); it is used here as `p ^ (-s)` directly.

  mathlib identification. `psumR_closed` is `geom_sum_eq`; `geom_limit` is
  `hasSum_geometric_of_abs_lt_one`, transported to Coq's partial-sum convergence by
  `infinite_sum_of_hasSum`. The `HasSum` (unconditional) forms are also given
  (`geom_hasSum`, `euler_factor_hasSum`): for these nonnegative/absolutely convergent series
  they are the stronger statement.

  Findings. All statements are correct as stated. "Euler factor" is the name; the content is
  the geometric series at ratio `p^{−s} ∈ (0,1)`. `p` is any real `> 1`, not a prime, and no
  Euler *product* is formed. No `Admitted`.
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TDLean.Spectral.EulerFactorR

open Filter Topology Finset

/-- Coq `infinite_sum u l`: the inclusive partial sums `Σ_{k≤n} u k` tend to `l`. -/
def infinite_sum (u : ℕ → ℝ) (l : ℝ) : Prop :=
  Tendsto (fun n => ∑ k ∈ range (n + 1), u k) atTop (𝓝 l)

theorem infinite_sum_of_hasSum {u : ℕ → ℝ} {l : ℝ} (h : HasSum u l) : infinite_sum u l :=
  (tendsto_add_atTop_iff_nat 1).mpr h.tendsto_sum_nat

/-- Coq `Rpower p s = exp (s · ln p)`. -/
noncomputable def Rpower (p s : ℝ) : ℝ := Real.exp (s * Real.log p)

theorem Rpower_eq_rpow {p : ℝ} (hp : 0 < p) (s : ℝ) : Rpower p s = p ^ s := by
  rw [Rpower, Real.rpow_def_of_pos hp, mul_comm]

/-- ORACLE: spectral-theory/EulerFactorR.v : psumR_closed.
    `Σ_{k≤N} x^k = (1 − x^{N+1}) / (1 − x)` for `x ≠ 1` (mathlib `geom_sum_eq`). -/
theorem psumR_closed (x : ℝ) (N : ℕ) (hx : x ≠ 1) :
    ∑ k ∈ range (N + 1), x ^ k = (1 - x ^ (N + 1)) / (1 - x) := by
  rw [geom_sum_eq hx, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- The geometric series as an unconditional sum (mathlib `hasSum_geometric_of_abs_lt_one`). -/
theorem geom_hasSum (x : ℝ) (hx : |x| < 1) : HasSum (fun k => x ^ k) (1 - x)⁻¹ :=
  hasSum_geometric_of_abs_lt_one hx

/-- ORACLE: spectral-theory/EulerFactorR.v : geom_limit.
    For `|x| < 1`, `Σ_{k≤n} x^k → 1/(1 − x)`. -/
theorem geom_limit (x : ℝ) (hx : |x| < 1) : infinite_sum (fun k => x ^ k) (1 - x)⁻¹ :=
  infinite_sum_of_hasSum (geom_hasSum x hx)

theorem rpow_neg_mem_Ioo {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    0 < p ^ (-s) ∧ p ^ (-s) < 1 :=
  ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)⟩

/-- The Euler factor as an unconditional sum. -/
theorem euler_factor_hasSum (p s : ℝ) (hp : 1 < p) (hs : 0 < s) :
    HasSum (fun k => (p ^ (-s)) ^ k) (1 - p ^ (-s))⁻¹ := by
  obtain ⟨h0, h1⟩ := rpow_neg_mem_Ioo hp hs
  exact geom_hasSum _ (by rw [abs_of_pos h0]; exact h1)

/-- ORACLE: spectral-theory/EulerFactorR.v : euler_factor.
    For `p > 1`, `s > 0`: `Σ_{k≤n} (p^{−s})^k → 1/(1 − p^{−s})`. -/
theorem euler_factor (p s : ℝ) (hp : 1 < p) (hs : 0 < s) :
    infinite_sum (fun k => (Rpower p (-s)) ^ k) (1 - Rpower p (-s))⁻¹ := by
  rw [Rpower_eq_rpow (by linarith)]
  exact infinite_sum_of_hasSum (euler_factor_hasSum p s hp hs)

/-- ORACLE: spectral-theory/EulerFactorR.v : euler_factor_analytic.
    The conjunction of `psumR_closed`, `geom_limit` and `euler_factor`. -/
theorem euler_factor_analytic :
    (∀ (x : ℝ) (N : ℕ), x ≠ 1 → ∑ k ∈ range (N + 1), x ^ k = (1 - x ^ (N + 1)) / (1 - x)) ∧
    (∀ x : ℝ, |x| < 1 → infinite_sum (fun k => x ^ k) (1 - x)⁻¹) ∧
    (∀ p s : ℝ, 1 < p → 0 < s →
      infinite_sum (fun k => (Rpower p (-s)) ^ k) (1 - Rpower p (-s))⁻¹) :=
  ⟨fun x N hx => psumR_closed x N hx, geom_limit, euler_factor⟩

end TDLean.Spectral.EulerFactorR
