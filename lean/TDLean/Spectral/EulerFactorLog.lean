/-
  TDLean.Spectral.EulerFactorLog

  ORACLE: spectral-theory/EulerFactorLog.v

  WHAT IS PROVED. The per-prime 3-4-1 inequality in logarithmic form: for `0 ≤ r < 1` and any
  `φ`, `3 L(0,r) + 4 L(φ,r) + L(2φ,r) ≥ 0` with `L(θ,r) = −½ log(1 − 2r cos θ + r²)`
  (`per_prime_log`). Route as in Rocq: `3 + 4 cos x + cos 2x = 2(1 + cos x)²`
  (`three_four_one`), so the combined log-series terms `ct` are `≥ 0` (`ct_nonneg`), and the
  partial sums converge to the combination (`LogGeomSeries.log_geom_series`). All 7 Rocq
  results and the definitions `L`, `ct` are ported.

  MATHLIB IDENTIFICATION. `L θ r = −log ‖1 − r e^{iθ}‖ = (−Complex.log (1 − r e^{iθ})).re`
  (`L_eq_neg_log_norm`, `L_eq_re_neg_log`). Rocq's `ln` agrees with `Real.log` here for every
  `θ, r` because the argument is `≥ 0` and both logs vanish at `0` (`L_eq_coq`).

  BEYOND ROCQ. The multiplicative (Euler-factor) form
  `‖1 − r‖³ ‖1 − r e^{iφ}‖⁴ ‖1 − r e^{2iφ}‖ ≤ 1` for `0 ≤ r < 1` (`euler_factor_341`), i.e.
  `|1 − p^{−σ}|^{−3} |1 − p^{−σ−it}|^{−4} |1 − p^{−σ−2it}|^{−1} ≥ 1` at `r = p^{−σ}`.

  FINDINGS. True as stated, not vacuous. The hypothesis `0 ≤ r` is necessary, unlike in
  `LogGeomSeries.log_geom_series`: at `r = −½`, `φ = 0` the combination is
  `−4 log(9/4) < 0` (`per_prime_log_neg_r`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.LogGeomSeries

namespace TDLean.Spectral.EulerFactorLog

open Real Filter Topology Finset
open TDLean.Spectral.LogGeomSeries (lterm lsum cw normSq_one_sub_cw quad_pos neg_log_re
  log_geom_series)

/-- ORACLE: spectral-theory/EulerFactorLog.v : three_four_one.
`3 + 4 cos x + cos 2x = 2(1 + cos x)²`. -/
theorem three_four_one (x : ℝ) :
    3 + 4 * Real.cos x + Real.cos (2 * x) = 2 * (1 + Real.cos x) ^ 2 := by
  rw [Real.cos_two_mul]; ring

/-- ORACLE (definition): spectral-theory/EulerFactorLog.v : L.
`L θ r = −½ log(1 − 2r cos θ + r²)`. -/
noncomputable def L (θ r : ℝ) : ℝ := -2⁻¹ * Real.log (1 - 2 * r * Real.cos θ + r ^ 2)

/-- The argument of the logarithm is `≥ 0` for every `θ, r`. -/
theorem quad_nonneg (θ r : ℝ) : 0 ≤ 1 - 2 * r * Real.cos θ + r ^ 2 := by
  rw [← normSq_one_sub_cw]; exact Complex.normSq_nonneg _

/-- The Rocq `L` (with Rocq's `ln`, `0` on `(−∞, 0]`) is this `L`, for every `θ, r`. -/
theorem L_eq_coq (θ r : ℝ) :
    -2⁻¹ * CoqReals.ln (1 - 2 * r * Real.cos θ + r ^ 2) = L θ r := by
  rcases (quad_nonneg θ r).lt_or_eq with h | h
  · rw [CoqReals.ln_of_pos h, L]
  · rw [CoqReals.ln_of_nonpos h.symm.le, L, ← h, Real.log_zero]

/-- `L θ r = −log ‖1 − r e^{iθ}‖`. -/
theorem L_eq_neg_log_norm (θ r : ℝ) : L θ r = -Real.log ‖1 - cw r θ‖ := by
  rw [L, Complex.norm_def, normSq_one_sub_cw, Real.log_sqrt (quad_nonneg θ r)]; ring

/-- `L θ r = (−log (1 − r e^{iθ})).re`. -/
theorem L_eq_re_neg_log (θ r : ℝ) : L θ r = (-Complex.log (1 - cw r θ)).re := by
  rw [neg_log_re, L]

/-- ORACLE: spectral-theory/EulerFactorLog.v : L_cv.
The log-series partial sums converge to `L θ r` for `0 ≤ r < 1`. -/
theorem L_cv (θ r : ℝ) (h : 0 ≤ r ∧ r < 1) :
    Tendsto (fun N => lsum θ N r) atTop (𝓝 (L θ r)) :=
  log_geom_series θ r h

/-- ORACLE (definition): spectral-theory/EulerFactorLog.v : ct.
The combined 3-4-1 term `r^{k+1}/(k+1) · (3 + 4 cos((k+1)φ) + cos((k+1)·2φ))`. -/
noncomputable def ct (φ r : ℝ) (k : ℕ) : ℝ :=
  r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
    (3 + 4 * Real.cos (((k + 1 : ℕ) : ℝ) * φ) + Real.cos (((k + 1 : ℕ) : ℝ) * (2 * φ)))

/-- ORACLE: spectral-theory/EulerFactorLog.v : term_eq. -/
theorem term_eq (φ r : ℝ) (k : ℕ) :
    3 * lterm 0 k r + 4 * lterm φ k r + lterm (2 * φ) k r = ct φ r k := by
  simp only [lterm, ct, mul_zero, Real.cos_zero]
  ring

/-- ORACLE: spectral-theory/EulerFactorLog.v : combo_eq. -/
theorem combo_eq (φ r : ℝ) (N : ℕ) :
    3 * lsum 0 N r + 4 * lsum φ N r + lsum (2 * φ) N r = ∑ k ∈ range (N + 1), ct φ r k := by
  simp only [lsum, mul_sum, ← sum_add_distrib, term_eq]

/-- ORACLE: spectral-theory/EulerFactorLog.v : ct_nonneg. -/
theorem ct_nonneg (φ r : ℝ) (k : ℕ) (hr : 0 ≤ r) : 0 ≤ ct φ r k := by
  unfold ct
  refine mul_nonneg (div_nonneg (pow_nonneg hr _) (Nat.cast_nonneg _)) ?_
  rw [show ((k + 1 : ℕ) : ℝ) * (2 * φ) = 2 * (((k + 1 : ℕ) : ℝ) * φ) by ring, three_four_one]
  positivity

/-- ORACLE: spectral-theory/EulerFactorLog.v : combo_partial_nonneg. -/
theorem combo_partial_nonneg (φ r : ℝ) (N : ℕ) (hr : 0 ≤ r) :
    0 ≤ 3 * lsum 0 N r + 4 * lsum φ N r + lsum (2 * φ) N r := by
  rw [combo_eq]; exact sum_nonneg fun k _ => ct_nonneg φ r k hr

/-- ORACLE: spectral-theory/EulerFactorLog.v : per_prime_log.
**The per-prime 3-4-1 inequality**: `3 L(0,r) + 4 L(φ,r) + L(2φ,r) ≥ 0` for `0 ≤ r < 1`. -/
theorem per_prime_log (φ r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    0 ≤ 3 * L 0 r + 4 * L φ r + L (2 * φ) r := by
  have h := (((L_cv 0 r hr).const_mul 3).add ((L_cv φ r hr).const_mul 4)).add
    (L_cv (2 * φ) r hr)
  exact ge_of_tendsto h (Eventually.of_forall fun N => combo_partial_nonneg φ r N hr.1)

/-- **The Euler-factor form**: `‖1 − r‖³ ‖1 − r e^{iφ}‖⁴ ‖1 − r e^{2iφ}‖ ≤ 1` for
`0 ≤ r < 1`. -/
theorem euler_factor_341 (φ r : ℝ) (hr : 0 ≤ r ∧ r < 1) :
    ‖1 - cw r 0‖ ^ 3 * ‖1 - cw r φ‖ ^ 4 * ‖1 - cw r (2 * φ)‖ ≤ 1 := by
  have habs : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have hpos : ∀ θ, 0 < ‖1 - cw r θ‖ := fun θ => by
    rw [Complex.norm_def, normSq_one_sub_cw]; exact Real.sqrt_pos.2 (quad_pos r θ habs)
  have h := per_prime_log φ r hr
  simp only [L_eq_neg_log_norm] at h
  have hP : 0 < ‖1 - cw r 0‖ ^ 3 * ‖1 - cw r φ‖ ^ 4 * ‖1 - cw r (2 * φ)‖ := by
    have := hpos 0; have := hpos φ; have := hpos (2 * φ); positivity
  have hlog : Real.log (‖1 - cw r 0‖ ^ 3 * ‖1 - cw r φ‖ ^ 4 * ‖1 - cw r (2 * φ)‖) ≤ 0 := by
    rw [Real.log_mul (by have := hpos 0; have := hpos φ; positivity) (hpos _).ne',
      Real.log_mul (pow_pos (hpos 0) 3).ne' (pow_pos (hpos φ) 4).ne', Real.log_pow,
      Real.log_pow]
    push_cast; linarith
  exact (Real.log_nonpos_iff hP.le).1 hlog

/-- **Finding**: `0 ≤ r` cannot be dropped. At `r = −½`, `φ = 0` the combination is
`8 L(0, −½) = −4 log(9/4) < 0`. -/
theorem per_prime_log_neg_r : 3 * L 0 (-2⁻¹) + 4 * L 0 (-2⁻¹) + L (2 * 0) (-2⁻¹) < 0 := by
  simp only [L, mul_zero, Real.cos_zero]
  have : Real.log (1 - 2 * (-2⁻¹) * 1 + (-2⁻¹ : ℝ) ^ 2) > 0 :=
    Real.log_pos (by norm_num)
  linarith

end TDLean.Spectral.EulerFactorLog
