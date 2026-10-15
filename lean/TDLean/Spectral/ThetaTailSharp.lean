/-
  TDLean.Spectral.ThetaTailSharp

  ORACLE: spectral-theory/ThetaTailSharp.v

  WHAT IS PROVED. A two-term enclosure of `ψ(t) = Σ_{n≥1} e^{−πn²t}` (`RiemannPsi.Psi`): for
  `t > 0`,
    `e^{−πt} + e^{−4πt} ≤ ψ(t) ≤ e^{−πt} + e^{−4πt} + e^{−9πt}/(1 − e^{−πt})`  (`Psi_sharp`).
  The tail terms satisfy `e^{−π(k+3)²t} ≤ e^{−9πt}·(e^{−πt})^k` (`theta_term_tail_le`, from
  `(k+3)² ≥ 9 + k`), so every partial sum is at most the first two terms plus the geometric
  tail (`theta_partial_sharp`). Plus `Un_cv_const'` (a constant sequence converges). All 4
  Rocq results are ported with their names.

  TRANSCRIPTION. `theta_term t n = e^{−π(n+1)²t}` and `theta_partial t N = Σ_{i ≤ N}` are
  `JacobiTheta`'s; Rocq's `Un_cv` is `CoqReals.Un_cv` (`↔ Tendsto`, exact).

  BEYOND ROCQ.
  * `Psi_sharp_abs`: `|ψ(t) − e^{−πt} − e^{−4πt}| ≤ e^{−9πt}/(1 − e^{−πt})`.
  * `Psi_sharp_numeric`: for `t ≥ 1` the remainder is `≤ (20/19) e^{−9πt}`.
  * `tendsto_Psi_sub_mul_exp`: `(ψ(t) − e^{−πt}) e^{4πt} → 1` as `t → ∞`, i.e.
    `ψ(t) = e^{−πt} + e^{−4πt}(1 + o(1))` (second-order asymptotic).

  FINDINGS. All true as stated, none vacuous. The header's numerics (relative width
  `1.3·10⁻¹¹` at `t = 1`) and its motivation (pinning the sign change of `xir` through the
  `1/4 + t²` amplification of `XirIntegralReduction`) are commentary: the file proves bounds on
  `ψ` only, nothing about `xir` or zeros of ζ. Axioms: Rocq classical `Reals`; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ThetaTailBounds

namespace TDLean.Spectral.ThetaTailSharp

open Real Filter Topology Finset TDLean.Spectral.JacobiTheta TDLean.Spectral.RiemannPsi

/-- ORACLE: spectral-theory/ThetaTailSharp.v : Un_cv_const'. -/
theorem Un_cv_const' (c : ℝ) : CoqReals.Un_cv (fun _ => c) c :=
  (CoqReals.Un_cv_iff _ _).2 tendsto_const_nhds

/-- ORACLE: spectral-theory/ThetaTailSharp.v : theta_term_tail_le.
`e^{−π(k+3)²t} ≤ e^{−9πt} · (e^{−πt})^k` for `t > 0`. -/
theorem theta_term_tail_le (t : ℝ) (Ht : 0 < t) (k : ℕ) :
    theta_term t (2 + k) ≤ Real.exp (-(9 * (π * t))) * Real.exp (-(π * t)) ^ k := by
  rw [JacobiTheta.exp_INR_pow, ← Real.exp_add, theta_term]
  apply Real.exp_le_exp.2
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hπt : 0 < π * t := mul_pos Real.pi_pos Ht
  have : (0 : ℝ) ≤ (k ^ 2 + 5 * k) * (π * t) := mul_nonneg (by positivity) hπt.le
  push_cast
  nlinarith

/-- `theta_partial t 1 = e^{−πt} + e^{−4πt}`. -/
theorem theta_partial_one (t : ℝ) :
    theta_partial t 1 = Real.exp (-(π * t)) + Real.exp (-(π * 4 * t)) := by
  simp only [theta_partial, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    theta_term]
  congr 2 <;> push_cast <;> ring

/-- ORACLE: spectral-theory/ThetaTailSharp.v : theta_partial_sharp.
Every partial sum is at most the first two terms plus `e^{−9πt}/(1 − e^{−πt})`. -/
theorem theta_partial_sharp (t : ℝ) (Ht : 0 < t) (N : ℕ) :
    theta_partial t N ≤
      theta_partial t 1 + Real.exp (-(9 * (π * t))) / (1 - Real.exp (-(π * t))) := by
  have hq1 := theta_ratio_lt1 t Ht
  have hq0 := (Real.exp_pos (-(π * t))).le
  refine (theta_partial_growing t (show N ≤ N + 2 by omega)).trans ?_
  have hsplit : theta_partial t (N + 2) =
      theta_partial t 1 + ∑ k ∈ range (N + 1), theta_term t (2 + k) := by
    simp only [theta_partial]
    rw [show N + 2 + 1 = 2 + (N + 1) by omega, Finset.sum_range_add]
  rw [hsplit]
  refine add_le_add_right ?_ (theta_partial t 1)
  refine (JacobiTheta.sum_f_R0_le _ _ N (theta_term_tail_le t Ht)).trans ?_
  rw [JacobiTheta.sum_f_R0_scal, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (JacobiTheta.geom_partial_bound _ N hq0 hq1)
    (Real.exp_pos _).le

/-- ORACLE: spectral-theory/ThetaTailSharp.v : Psi_sharp.
`e^{−πt} + e^{−4πt} ≤ ψ(t) ≤ e^{−πt} + e^{−4πt} + e^{−9πt}/(1 − e^{−πt})` for `t > 0`. -/
theorem Psi_sharp (t : ℝ) (Ht : 0 < t) :
    Real.exp (-(π * t)) + Real.exp (-(π * 4 * t)) ≤ Psi t ∧
      Psi t ≤ Real.exp (-(π * t)) + Real.exp (-(π * 4 * t)) +
        Real.exp (-(9 * (π * t))) / (1 - Real.exp (-(π * t))) := by
  rw [← theta_partial_one, Psi_eq_tsum]
  have hL := tendsto_theta_partial t Ht
  refine ⟨?_, ?_⟩
  · exact Monotone.ge_of_tendsto (theta_partial_growing t) hL 1
  · exact le_of_tendsto' hL (theta_partial_sharp t Ht)

/-! ## Beyond Rocq -/

/-- The remainder after two terms: `|ψ(t) − e^{−πt} − e^{−4πt}| ≤ e^{−9πt}/(1 − e^{−πt})`. -/
theorem Psi_sharp_abs (t : ℝ) (Ht : 0 < t) :
    |Psi t - Real.exp (-(π * t)) - Real.exp (-(π * 4 * t))| ≤
      Real.exp (-(9 * (π * t))) / (1 - Real.exp (-(π * t))) := by
  obtain ⟨h1, h2⟩ := Psi_sharp t Ht
  rw [abs_of_nonneg (by linarith)]; linarith

/-- For `t ≥ 1` the two-term remainder is at most `(20/19) e^{−9πt}`. -/
theorem Psi_sharp_numeric (t : ℝ) (Ht1 : 1 ≤ t) :
    |Psi t - Real.exp (-(π * t)) - Real.exp (-(π * 4 * t))| ≤
      20 / 19 * Real.exp (-(9 * (π * t))) := by
  refine (Psi_sharp_abs t (by linarith)).trans ?_
  have hq : Real.exp (-(π * t)) ≤ Real.exp (-π) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have hden : 0 < 1 - Real.exp (-π) := by linarith [ThetaTailBounds.exp_neg_pi_lt_one]
  calc Real.exp (-(9 * (π * t))) / (1 - Real.exp (-(π * t)))
      ≤ Real.exp (-(9 * (π * t))) / (1 - Real.exp (-π)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hden (by linarith)
    _ = 1 / (1 - Real.exp (-π)) * Real.exp (-(9 * (π * t))) := by ring
    _ ≤ 20 / 19 * Real.exp (-(9 * (π * t))) :=
        mul_le_mul_of_nonneg_right ThetaTailBounds.one_div_one_sub_exp_neg_pi_lt.le
          (Real.exp_pos _).le

/-- **Second-order asymptotic**: `(ψ(t) − e^{−πt}) e^{4πt} → 1` as `t → ∞`. -/
theorem tendsto_Psi_sub_mul_exp :
    Tendsto (fun t => (Psi t - Real.exp (-(π * t))) * Real.exp (4 * (π * t))) atTop
      (𝓝 1) := by
  have hlin : Tendsto (fun t : ℝ => π * t) atTop atTop :=
    tendsto_id.const_mul_atTop Real.pi_pos
  have hq : Tendsto (fun t => Real.exp (-(π * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  have hq5 : Tendsto (fun t => Real.exp (-(5 * (π * t)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hlin.const_mul_atTop (by norm_num)))
  have hup : Tendsto (fun t => 1 + Real.exp (-(5 * (π * t))) / (1 - Real.exp (-(π * t))))
      atTop (𝓝 1) := by
    have := tendsto_const_nhds (x := (1 : ℝ)).add (hq5.div (hq.const_sub 1) (by norm_num))
    simpa using this
  have e4 : ∀ t : ℝ, Real.exp (-(π * 4 * t)) * Real.exp (4 * (π * t)) = 1 := fun t => by
    rw [← Real.exp_add, show -(π * 4 * t) + 4 * (π * t) = 0 by ring, Real.exp_zero]
  have e9 : ∀ t : ℝ, Real.exp (-(9 * (π * t))) * Real.exp (4 * (π * t)) =
      Real.exp (-(5 * (π * t))) := fun t => by
    rw [← Real.exp_add]; ring_nf
  have hE := fun t => (Real.exp_pos (4 * (π * t))).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h := mul_le_mul_of_nonneg_right
      (show Real.exp (-(π * 4 * t)) ≤ Psi t - Real.exp (-(π * t)) by
        linarith [(Psi_sharp t ht).1]) (hE t)
    rwa [e4] at h
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have h := mul_le_mul_of_nonneg_right
      (show Psi t - Real.exp (-(π * t)) ≤ Real.exp (-(π * 4 * t)) +
          Real.exp (-(9 * (π * t))) / (1 - Real.exp (-(π * t))) by
        linarith [(Psi_sharp t ht).2]) (hE t)
    refine h.trans (le_of_eq ?_)
    rw [add_mul, e4, div_mul_eq_mul_div, e9]

end TDLean.Spectral.ThetaTailSharp
