/-
  TDLean.Spectral.FourierSincC1

  ORACLE: spectral-theory/FourierSincC1.v

  WHAT IS PROVED. `sinc w = ∫₀¹ cos (w s) ds` (`sinc_int`), hence by the parameter-Leibniz rule
  (`LeibnizInterval.leibniz_interval`, remainder `|cos(a+h) − cos a + h sin a| ≤ h²` from
  `GaussTaylor.cos_taylor_bound`) `sinc` is differentiable everywhere with derivative
  `sincderiv w = ∫₀¹ −s sin (w s) ds` (`sinc_deriv`); `sincderiv 0 = 0` (`sincderiv_0`);
  `sincderiv` is Lipschitz with constant `∫₀¹ s² ds` (`sincderiv_lip`), hence continuous
  (`sincderiv_cont`, through `lipschitz_continuity`). Packaged as the `C1_fun` `sincC1`
  (`sincC1_val`, `sincC1_der`). Helpers: continuity (`cont_cos_lin`, `cont_dsin_lin`,
  `cont_sq`) and Riemann integrability (`pr_cos`, `pr_dsin`, `pr_sq`) of the integrands.
  All 16 Rocq results / definitions are ported.

  TRANSCRIPTION. `sinc` is `FourierSincCore.sinc`, literally mathlib's `Real.sinc`
  (`FourierSincCore.sinc_eq_real_sinc`). `continuity f` is `Continuous f`,
  `continuity_pt f y` is `ContinuousAt f y`, `derivable_pt_lim f w l` is `HasDerivAt f l w`
  (`CoqReals`). `Riemann_integrable` witnesses are built from continuity
  (`RiemannSumGeneral.riemann_integrable_of_continuousOn`, Rocq's
  `continuity_implies_RiemannInt`), and `RiemannInt pr = ∫ x in a..b, f x` for every witness
  (`RiemannInt.RiemannInt_eq`). The stdlib record `C1_fun` is `FourierRL.C1_fun`
  (`= ContDiff ℝ 1`, `C1_fun.contDiff`), and Rocq's `derive sincC1 (diff0 sincC1)` is
  `deriv sincC1.c1`.

  MATHLIB IDENTIFICATIONS. `sincderiv = deriv Real.sinc` (`sincderiv_eq_deriv`),
  `HasDerivAt Real.sinc (∫ s in 0..1, −(s sin (w s))) w` (`hasDerivAt_real_sinc`),
  `ContDiff ℝ 1 Real.sinc` (`contDiff_one_real_sinc`); mathlib has no derivative of
  `Real.sinc`, so these are additions. `∫₀¹ s² = 1/3` (`RiemannInt_pr_sq`), so
  `LipschitzWith 3⁻¹ sincderiv` (`sincderiv_lipschitzWith`). For `w ≠ 0`,
  `sincderiv w = (w cos w − sin w)/w²` (`sincderiv_of_ne_zero`).

  FINDINGS. All true as stated. `lipschitz_continuity`'s `0 ≤ K` is used (it is the
  standard statement). The Lipschitz constant `∫₀¹ s²` is `1/3`. Nothing vacuous.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FourierSincCore
import TDLean.Spectral.GaussTaylor
import TDLean.Spectral.LeibnizInterval
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.FourierRL
import TDLean.Spectral.RiemannSumGeneral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace TDLean.Spectral.FourierSincC1

open Real hiding sinc
open Set TDLean.Spectral.FourierSincCore TDLean.Spectral.RiemannInt TDLean.Spectral.GaussTaylor
  TDLean.Spectral.RiemannSumGeneral

/-! ## Continuity and integrability of the integrands -/

/-- ORACLE: spectral-theory/FourierSincC1.v : cont_cos_lin. -/
theorem cont_cos_lin (v : ℝ) : Continuous fun s : ℝ => cos (v * s) := by fun_prop

/-- ORACLE: spectral-theory/FourierSincC1.v : cont_dsin_lin. -/
theorem cont_dsin_lin (w : ℝ) : Continuous fun s : ℝ => -(s * sin (w * s)) := by fun_prop

/-- ORACLE: spectral-theory/FourierSincC1.v : cont_sq. -/
theorem cont_sq : Continuous fun s : ℝ => s ^ 2 := by fun_prop

/-- ORACLE: spectral-theory/FourierSincC1.v : pr_cos. -/
noncomputable def pr_cos (v : ℝ) : Riemann_integrable (fun s => cos (v * s)) 0 1 :=
  riemann_integrable_of_continuousOn zero_le_one (cont_cos_lin v).continuousOn

/-- ORACLE: spectral-theory/FourierSincC1.v : pr_dsin. -/
noncomputable def pr_dsin (w : ℝ) : Riemann_integrable (fun s => -(s * sin (w * s))) 0 1 :=
  riemann_integrable_of_continuousOn zero_le_one (cont_dsin_lin w).continuousOn

/-- ORACLE: spectral-theory/FourierSincC1.v : pr_sq. -/
noncomputable def pr_sq : Riemann_integrable (fun s : ℝ => s ^ 2) 0 1 :=
  riemann_integrable_of_continuousOn zero_le_one cont_sq.continuousOn

/-- `∫₀¹ s² = 1/3`. -/
theorem RiemannInt_pr_sq : RiemannInt pr_sq = 1 / 3 := by
  rw [RiemannInt_eq, integral_pow]; norm_num

/-! ## `sinc` as an integral -/

/-- `∫₀¹ cos (w s) ds = sinc w`, over mathlib's integral. -/
theorem integral_cos_lin (w : ℝ) : ∫ s in (0 : ℝ)..1, cos (w * s) = sinc w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [sinc_0]
  · rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hw, integral_cos]
    simp [sinc, hw, div_eq_inv_mul]

/-- ORACLE: spectral-theory/FourierSincC1.v : sinc_int. -/
theorem sinc_int (w : ℝ) : RiemannInt (pr_cos w) = sinc w := by
  rw [RiemannInt_eq, integral_cos_lin]

/-! ## The derivative -/

/-- ORACLE: spectral-theory/FourierSincC1.v : sincderiv.
`sincderiv w = ∫₀¹ −s sin (w s) ds` (Rocq's `RiemannInt (pr_dsin w)`). -/
noncomputable def sincderiv (w : ℝ) : ℝ := RiemannInt (pr_dsin w)

theorem sincderiv_eq_integral (w : ℝ) :
    sincderiv w = ∫ s in (0 : ℝ)..1, -(s * sin (w * s)) := RiemannInt_eq _

/-- ORACLE: spectral-theory/FourierSincC1.v : sinc_deriv. -/
theorem sinc_deriv (w : ℝ) : HasDerivAt sinc (sincderiv w) w := by
  have h := LeibnizInterval.leibniz_interval (fun v s => cos (v * s))
    (fun w s => -(s * sin (w * s))) (fun s => s ^ 2) 0 1 w zero_le_one cont_cos_lin
    (cont_dsin_lin w) cont_sq (fun h x _ => by
      have := cos_taylor_bound (w * x) (h * x)
      have e : cos ((w + h) * x) - cos (w * x) - h * -(x * sin (w * x)) =
          cos (w * x + h * x) - cos (w * x) + h * x * sin (w * x) := by ring_nf
      rw [e]; calc _ ≤ (h * x) ^ 2 := this
        _ = h ^ 2 * x ^ 2 := by ring) pr_cos (pr_dsin w)
  have hext : (fun v => RiemannInt (pr_cos v)) = sinc := funext sinc_int
  rw [hext] at h; exact h

/-- `HasDerivAt Real.sinc (∫₀¹ −s sin (w s)) w`. -/
theorem hasDerivAt_real_sinc (w : ℝ) :
    HasDerivAt Real.sinc (∫ s in (0 : ℝ)..1, -(s * sin (w * s))) w := by
  rw [← sincderiv_eq_integral, ← sinc_eq_real_sinc]; exact sinc_deriv w

/-- `sincderiv = deriv Real.sinc`. -/
theorem sincderiv_eq_deriv : sincderiv = deriv Real.sinc := by
  funext w; rw [← sinc_eq_real_sinc]; exact (sinc_deriv w).deriv.symm

/-- Closed form off `0`: `sincderiv w = (w cos w − sin w)/w²`. -/
theorem sincderiv_of_ne_zero {w : ℝ} (hw : w ≠ 0) :
    sincderiv w = (w * cos w - sin w) / w ^ 2 := by
  have hd : HasDerivAt (fun x => sin x / x) ((cos w * w - sin w * 1) / w ^ 2) w :=
    (hasDerivAt_sin w).div (hasDerivAt_id w) hw
  have heq : sinc =ᶠ[nhds w] fun x => sin x / x := by
    filter_upwards [isOpen_ne.mem_nhds hw] with x hx
    simp [sinc, hx]
  rw [(sinc_deriv w).unique (hd.congr_of_eventuallyEq heq)]; ring

/-- ORACLE: spectral-theory/FourierSincC1.v : sincderiv_0. -/
theorem sincderiv_0 : sincderiv 0 = 0 := by
  rw [sincderiv_eq_integral]; simp

/-! ## Continuity of the derivative -/

/-- ORACLE: spectral-theory/FourierSincC1.v : lipschitz_continuity. -/
theorem lipschitz_continuity (f : ℝ → ℝ) (y K : ℝ) (_hK : 0 ≤ K)
    (hlip : ∀ x, |f x - f y| ≤ K * |x - y|) : ContinuousAt f y := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (K + 1), by positivity, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  calc |f x - f y| ≤ K * |x - y| := hlip x
    _ ≤ (K + 1) * |x - y| := by nlinarith [abs_nonneg (x - y)]
    _ < (K + 1) * (ε / (K + 1)) := by gcongr
    _ = ε := by field_simp

/-- ORACLE: spectral-theory/FourierSincC1.v : sincderiv_lip.
`|sincderiv w₁ − sincderiv w₂| ≤ (∫₀¹ s²) |w₁ − w₂|`. -/
theorem sincderiv_lip (w1 w2 : ℝ) :
    |sincderiv w1 - sincderiv w2| ≤ RiemannInt pr_sq * |w1 - w2| := by
  rw [sincderiv_eq_integral, sincderiv_eq_integral, RiemannInt_eq,
    ← intervalIntegral.integral_sub ((cont_dsin_lin w1).intervalIntegrable _ _)
      ((cont_dsin_lin w2).intervalIntegrable _ _),
    ← intervalIntegral.integral_mul_const]
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun x hx => ?_)
    ((cont_sq.mul continuous_const).intervalIntegrable _ _)
  have hx0 : 0 ≤ x := hx.1.le
  rw [Real.norm_eq_abs]
  have e : -(x * sin (w1 * x)) - -(x * sin (w2 * x)) = -x * (sin (w1 * x) - sin (w2 * x)) := by
    ring
  rw [e, abs_mul, abs_neg, abs_of_nonneg hx0]
  calc x * |sin (w1 * x) - sin (w2 * x)| ≤ x * |w1 * x - w2 * x| :=
        mul_le_mul_of_nonneg_left (sin_lipschitz _ _) hx0
    _ = x ^ 2 * |w1 - w2| := by
        rw [← sub_mul, abs_mul, abs_of_nonneg hx0]; ring

/-- `sincderiv` is `3⁻¹`-Lipschitz. -/
theorem sincderiv_lipschitzWith : LipschitzWith 3⁻¹ sincderiv :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat]
    have := sincderiv_lip x y
    rw [RiemannInt_pr_sq] at this
    linarith

/-- ORACLE: spectral-theory/FourierSincC1.v : sincderiv_cont. -/
theorem sincderiv_cont : Continuous sincderiv :=
  continuous_iff_continuousAt.2 fun y =>
    lipschitz_continuity sincderiv y (RiemannInt pr_sq) (by rw [RiemannInt_pr_sq]; norm_num)
      fun x => sincderiv_lip x y

/-! ## The `C1_fun` -/

theorem deriv_sinc_eq : deriv sinc = sincderiv := funext fun w => (sinc_deriv w).deriv

/-- ORACLE: spectral-theory/FourierSincC1.v : sincC1. -/
noncomputable def sincC1 : FourierRL.C1_fun where
  c1 := sinc
  diff0 := fun w => (sinc_deriv w).differentiableAt
  cont1 := by rw [deriv_sinc_eq]; exact sincderiv_cont

/-- ORACLE: spectral-theory/FourierSincC1.v : sincC1_val. -/
theorem sincC1_val (w : ℝ) : sincC1.c1 w = sinc w := rfl

/-- ORACLE: spectral-theory/FourierSincC1.v : sincC1_der. -/
theorem sincC1_der (w : ℝ) : deriv sincC1.c1 w = sincderiv w := (sinc_deriv w).deriv

/-- `Real.sinc` is `C¹`. -/
theorem contDiff_one_real_sinc : ContDiff ℝ 1 Real.sinc := sincC1.contDiff

end TDLean.Spectral.FourierSincC1
