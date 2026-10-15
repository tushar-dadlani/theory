/-
  TDLean.Spectral.RatioLimit

  ORACLE: spectral-theory/RatioLimit.v

  WHAT THE ROCQ FILE PROVES. One theorem: along `N : ℕ → ∞`,
    `log N / (log N − 2 log log N) → 1`                                       (`ratio_cv1`),
  by squeezing `R(N) − 1 = 2 s/(1 − 2 s)`, `s = log log N / log N → 0`
  (`LnLnLimits.lnln_over_ln_cv0`), between `0` and `4 s` once `s ≤ 1/4` and `log N > 1`.
  Ported with its name.

  TRANSCRIPTION. `Un_cv u l` is `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`), `INR N` is
  `(N : ℝ)`, `ln` is `Real.log`. Rocq's `ln` differs from `Real.log` only on `x ≤ 0`, i.e. at
  finitely many `N`, which does not affect a limit.

  MATHLIB IDENTIFICATIONS AND BEYOND ROCQ.
  * `ratio_cv1` is proved as continuity of `s ↦ 1/(1 − 2s)` at `0`, composed with
    `lnln_over_ln_cv0` (`Tendsto.inv₀`); `ratio_cv1_coq` gives the Rocq `Un_cv` form.
  * `ratio_sub_one_bounds`: the Rocq squeeze as a stand-alone inequality,
    `0 ≤ R − 1 ≤ 4 s` whenever `log N > 0`, `log log N ≥ 0` and `4 log log N ≤ log N`.
  * `ratio_tendsto_real`: the same limit for a real variable `x → ∞`.

  FINDINGS. True as stated, not vacuous. The header's "sharp upper bound of PNT" is not in this
  file: no statement about primes is made or used (the `Require`s of `ChebyshevBound`,
  `ChebyshevPrime`, `GammaFunction`, `ZetaZero` are unused by the proof).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CoqReals
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.ChebyshevPrime
import TDLean.Spectral.GammaFunction
import TDLean.Spectral.ZetaZero
import TDLean.Spectral.LnLimits
import TDLean.Spectral.LnLnLimits

namespace TDLean.Spectral.RatioLimit

open Filter Topology

/-- `1/(1 − 2s) → 1` as `s → 0`, along any filter. -/
theorem inv_one_sub_two_tendsto {α : Type*} {l : Filter α} (s : α → ℝ)
    (hs : Tendsto s l (𝓝 0)) : Tendsto (fun a => (1 - 2 * s a)⁻¹) l (𝓝 1) := by
  have h : Tendsto (fun a => 1 - 2 * s a) l (𝓝 (1 - 2 * 0)) :=
    tendsto_const_nhds.sub (hs.const_mul 2)
  simpa using h.inv₀ (by norm_num)

/-- The ratio is `1/(1 − 2s)`, `s = log log x / log x`, wherever `log x ≠ 0`. -/
theorem ratio_eq (L LL : ℝ) (hL : L ≠ 0) : L / (L - 2 * LL) = (1 - 2 * (LL / L))⁻¹ := by
  rw [show 1 - 2 * (LL / L) = (L - 2 * LL) / L by field_simp, inv_div]

/-- ORACLE: spectral-theory/RatioLimit.v : ratio_cv1.
`log N / (log N − 2 log log N) → 1` as `N → ∞`. -/
theorem ratio_cv1 :
    Tendsto (fun N : ℕ => Real.log N / (Real.log N - 2 * Real.log (Real.log N))) atTop
      (𝓝 1) := by
  have H := inv_one_sub_two_tendsto _ LnLnLimits.lnln_over_ln_cv0
  refine H.congr' ?_
  filter_upwards [LnLimits.cv_infty_ln.eventually_gt_atTop 0] with N hN
  exact (ratio_eq _ _ hN.ne').symm

/-- `ratio_cv1` in Rocq's `Un_cv` form. -/
theorem ratio_cv1_coq :
    CoqReals.Un_cv (fun N : ℕ => Real.log N / (Real.log N - 2 * Real.log (Real.log N))) 1 :=
  (CoqReals.Un_cv_iff _ _).2 ratio_cv1

/-- The Rocq squeeze: `0 ≤ L/(L − 2M) − 1 ≤ 4 M/L` for `L > 0`, `M ≥ 0`, `4M ≤ L`
(`L = log N`, `M = log log N`). -/
theorem ratio_sub_one_bounds (L M : ℝ) (hL : 0 < L) (hM : 0 ≤ M) (h4 : 4 * M ≤ L) :
    0 ≤ L / (L - 2 * M) - 1 ∧ L / (L - 2 * M) - 1 ≤ 4 * M / L := by
  have hD : 0 < L - 2 * M := by linarith
  have e : L / (L - 2 * M) - 1 = 2 * M / (L - 2 * M) := by field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hD hL]
  nlinarith

/-- Real variable: `log x / (log x − 2 log log x) → 1` as `x → ∞`. -/
theorem ratio_tendsto_real :
    Tendsto (fun x : ℝ => Real.log x / (Real.log x - 2 * Real.log (Real.log x))) atTop
      (𝓝 1) := by
  have H := inv_one_sub_two_tendsto _ LnLnLimits.loglog_div_log_tendsto
  refine H.congr' ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx
  exact (ratio_eq _ _ hx.ne').symm

end TDLean.Spectral.RatioLimit
