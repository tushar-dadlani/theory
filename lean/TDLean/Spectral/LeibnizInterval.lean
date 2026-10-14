/-
  TDLean.Spectral.LeibnizInterval

  ORACLE: spectral-theory/LeibnizInterval.v

  WHAT IS PROVED. Differentiation under a compact integral, from a second-order remainder
  bound: if `phi v`, `dphi w`, `B` are continuous, `a ≤ b`, and
  `|phi (w+h) x − phi w x − h·dphi w x| ≤ h²·B x` on `[a,b]`, then
  `d/dv ∫_a^b phi v = ∫_a^b dphi w` at `v = w`:
  * `leibniz_interval`: the bound for every `h`;
  * `leibniz_interval_local`: the bound only for `|h| < r` (Rocq adds `B ≥ 0` on `[a,b]`).
  Both Rocq results are ported.

  TRANSCRIPTION. `RiemannInt pr` is `∫ x in a..b` for every witness (`RiemannInt.RiemannInt_eq`;
  the witness families `prP`, `prD` are kept), `derivable_pt_lim` is `HasDerivAt`
  (`CoqReals.derivable_pt_lim_iff`), `continuity` is `Continuous`, `posreal r` is `0 < r`.

  MATHLIB IDENTIFICATIONS. Both are instances of `leibniz_eventually`, stated over interval
  integrals with the remainder bound only eventually near `h = 0`; its proof is
  `hasDerivAt_iff_isLittleO_nhds_zero` with the `O(h²)` estimate
  `intervalIntegral.norm_integral_le_of_norm_le` and `Asymptotics.isLittleO_pow_id`.
  (mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le` is the dominated-convergence
  form; the hypotheses here are different and elementary.)

  FINDINGS. True as stated. The hypothesis `B ≥ 0` of `leibniz_interval_local` is not needed
  (`leibniz_eventually` uses `|∫ B|`). Rocq "no new axioms (classical Reals)"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussFull
import TDLean.Spectral.GaussPiValue
import Mathlib.Analysis.Asymptotics.Lemmas

namespace TDLean.Spectral.LeibnizInterval

open Real Filter Topology MeasureTheory Asymptotics

/-- The parameter-Leibniz rule over interval integrals, with the remainder bound required
only for `h` near `0`. -/
theorem leibniz_eventually (phi dphi : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (a b w : ℝ) (hab : a ≤ b)
    (hphi : ∀ v, Continuous (phi v)) (hdphi : Continuous (dphi w)) (hB : Continuous B)
    (hrem : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x, a ≤ x → x ≤ b →
      |phi (w + h) x - phi w x - h * dphi w x| ≤ h ^ 2 * B x) :
    HasDerivAt (fun v => ∫ x in a..b, phi v x) (∫ x in a..b, dphi w x) w := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_id (n := 2) one_lt_two)
  refine IsBigO.of_bound |∫ x in a..b, B x| ?_
  filter_upwards [hrem] with h hh
  have hdq : (∫ x in a..b, phi (w + h) x) - (∫ x in a..b, phi w x) -
      h • ∫ x in a..b, dphi w x = ∫ x in a..b, (phi (w + h) x - phi w x - h * dphi w x) := by
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, smul_eq_mul]
    · exact (hphi _).intervalIntegrable _ _
    · exact (hphi _).intervalIntegrable _ _
    · exact ((hphi _).sub (hphi _)).intervalIntegrable _ _
    · exact (hdphi.const_smul h).intervalIntegrable _ _
  rw [hdq]
  have hle : ‖∫ x in a..b, (phi (w + h) x - phi w x - h * dphi w x)‖ ≤
      ∫ x in a..b, h ^ 2 * B x := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Eventually.of_forall fun x hx => ?_) ((hB.const_smul (h ^ 2)).intervalIntegrable _ _)
    exact hh x hx.1.le hx.2
  rw [intervalIntegral.integral_const_mul] at hle
  refine hle.trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h), mul_comm]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg h)

/-- ORACLE: spectral-theory/LeibnizInterval.v : leibniz_interval.
`d/dv ∫_a^b phi v = ∫_a^b dphi w` at `w`, from a global second-order remainder bound. -/
theorem leibniz_interval (phi dphi : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (a b w : ℝ) (hab : a ≤ b)
    (hphi : ∀ v, Continuous (phi v)) (hdphi : Continuous (dphi w)) (hB : Continuous B)
    (hrem : ∀ h x, a ≤ x ∧ x ≤ b →
      |phi (w + h) x - phi w x - h * dphi w x| ≤ h ^ 2 * B x)
    (prP : ∀ v, RiemannInt.Riemann_integrable (phi v) a b)
    (prD : RiemannInt.Riemann_integrable (dphi w) a b) :
    HasDerivAt (fun v => RiemannInt.RiemannInt (prP v)) (RiemannInt.RiemannInt prD) w := by
  simp only [RiemannInt.RiemannInt_eq]
  exact leibniz_eventually phi dphi B a b w hab hphi hdphi hB
    (Eventually.of_forall fun h x h1 h2 => hrem h x ⟨h1, h2⟩)

/-- ORACLE: spectral-theory/LeibnizInterval.v : leibniz_interval_local.
The same with the remainder bound only for `|h| < r` (`B ≥ 0` is not used). -/
theorem leibniz_interval_local (phi dphi : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (a b w r : ℝ) (hr : 0 < r)
    (hab : a ≤ b) (hphi : ∀ v, Continuous (phi v)) (hdphi : Continuous (dphi w))
    (hB : Continuous B) (_hBnn : ∀ x, a ≤ x ∧ x ≤ b → 0 ≤ B x)
    (hrem : ∀ h x, |h| < r → a ≤ x ∧ x ≤ b →
      |phi (w + h) x - phi w x - h * dphi w x| ≤ h ^ 2 * B x)
    (prP : ∀ v, RiemannInt.Riemann_integrable (phi v) a b)
    (prD : RiemannInt.Riemann_integrable (dphi w) a b) :
    HasDerivAt (fun v => RiemannInt.RiemannInt (prP v)) (RiemannInt.RiemannInt prD) w := by
  simp only [RiemannInt.RiemannInt_eq]
  refine leibniz_eventually phi dphi B a b w hab hphi hdphi hB ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with h hh x h1 h2
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  exact hrem h x hh ⟨h1, h2⟩

/-- `leibniz_interval` with Rocq's `derivable_pt_lim`. -/
theorem leibniz_interval_coq (phi dphi : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (a b w : ℝ) (hab : a ≤ b)
    (hphi : ∀ v, Continuous (phi v)) (hdphi : Continuous (dphi w)) (hB : Continuous B)
    (hrem : ∀ h x, a ≤ x ∧ x ≤ b →
      |phi (w + h) x - phi w x - h * dphi w x| ≤ h ^ 2 * B x)
    (prP : ∀ v, RiemannInt.Riemann_integrable (phi v) a b)
    (prD : RiemannInt.Riemann_integrable (dphi w) a b) :
    CoqReals.derivable_pt_lim (fun v => RiemannInt.RiemannInt (prP v)) w
      (RiemannInt.RiemannInt prD) :=
  (CoqReals.derivable_pt_lim_iff _ _ _).2
    (leibniz_interval phi dphi B a b w hab hphi hdphi hB hrem prP prD)

end TDLean.Spectral.LeibnizInterval
