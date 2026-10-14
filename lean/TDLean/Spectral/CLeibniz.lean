/-
  TDLean.Spectral.CLeibniz

  ORACLE: spectral-theory/CLeibniz.v

  WHAT IS PROVED. All eight Rocq results. Linearity of the Riemann integral for every family of
  Rocq witnesses (`RInt_scal`, `RInt_sub`), of the complex integral (`Cintf_cmul_l`,
  `Cintf_sub`), `Ccont_sub`; and the Leibniz rule for a parametric integral
  `I(r) = ∫_a^b φ(r, t) dt` under a uniform first-order estimate
  `‖φ(r,t) - φ(r₀,t) - ∂φ(r₀,t)(r - r₀)‖ ≤ ε |r - r₀|` (for `|r - r₀| < δ(ε)`, `t ∈ [a,b]`):
  the increment bound `‖I(r) - I(r₀) - J (r - r₀)‖ ≤ 2 ε |r - r₀| (b - a)` with
  `J = ∫_a^b ∂φ(r₀,t) dt` (`leibniz_bound`), differentiability of every "projection" `pick`
  that is 1-Lipschitz for the modulus and additive/homogeneous in the needed sense
  (`leibniz_comp`), hence of `Re I` and `Im I` with derivatives `Re J`, `Im J`
  (`leibniz_deriv`).

  MATHLIB IDENTIFICATIONS. `RiemannInt pr = ∫ x in a..b` (every witness), `Ccont = Continuous`,
  `Cintf = ∫ x in a..b`, `derivable_pt_lim = HasDerivAt` (`CoqReals.derivable_pt_lim_iff`).
  The Leibniz rule is proved as mathlib's `HasDerivAt` of the complex-valued `I` itself,
  `HasDerivAt Ig Jg r₀` (`leibniz_hasDerivAt`), from which `leibniz_deriv` follows by
  `Complex.reCLM`/`imCLM`. (Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
  is the measure-theoretic analogue under domination hypotheses instead of the uniform
  estimate.)

  FINDINGS. All true. The factor `2` in `leibniz_bound` is the `Cintf_ML` artifact; sharp:
  `leibniz_bound_sharp` (`≤ ε |r - r₀| (b - a)`). `RInt_scal`, `RInt_sub`, `Cintf_cmul_l`,
  `Cintf_sub` need neither `a ≤ b` nor (for the complex ones) continuity: the Lean statements
  drop them. Axioms: the standard three.
-/
import TDLean.Spectral.CGoursatLin
import TDLean.Spectral.CSeries

namespace TDLean.Spectral.CLeibniz

open Filter Topology MeasureTheory Asymptotics TDLean.Spectral.CIntegral2

/-- ORACLE: spectral-theory/CLeibniz.v : RInt_scal. (Every witness; `a ≤ b` not needed.) -/
theorem RInt_scal (u : ℝ → ℝ) (c a b : ℝ) (pu : RiemannInt.Riemann_integrable u a b)
    (pcu : RiemannInt.Riemann_integrable (fun x => c * u x) a b) :
    RiemannInt.RiemannInt pcu = c * RiemannInt.RiemannInt pu := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq, intervalIntegral.integral_const_mul]

/-- ORACLE: spectral-theory/CLeibniz.v : RInt_sub. (Every witness; `a ≤ b` not needed.) -/
theorem RInt_sub (g1 g2 : ℝ → ℝ) (a b : ℝ) (pr1 : RiemannInt.Riemann_integrable g1 a b)
    (pr2 : RiemannInt.Riemann_integrable g2 a b)
    (pr : RiemannInt.Riemann_integrable (fun x => g1 x - g2 x) a b) :
    RiemannInt.RiemannInt pr = RiemannInt.RiemannInt pr1 - RiemannInt.RiemannInt pr2 := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq]
  exact intervalIntegral.integral_sub pr1.intervalIntegrable pr2.intervalIntegrable

/-- ORACLE: spectral-theory/CLeibniz.v : Cintf_cmul_l. (No hypothesis needed.) -/
theorem Cintf_cmul_l (k : ℂ) (g : ℝ → ℂ) (a b : ℝ) :
    ∫ u in a..b, k * g u = k * ∫ u in a..b, g u :=
  intervalIntegral.integral_const_mul k g

/-- ORACLE: spectral-theory/CLeibniz.v : Cintf_sub. (`a ≤ b` not needed.) -/
theorem Cintf_sub (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    ∫ u in a..b, (f u - g u) = (∫ u in a..b, f u) - ∫ u in a..b, g u :=
  intervalIntegral.integral_sub (hf.intervalIntegrable a b) (hg.intervalIntegrable a b)

/-- ORACLE: spectral-theory/CLeibniz.v : Ccont_sub. -/
theorem Ccont_sub (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun u => f u - g u := hf.sub hg

section Leibniz

variable (phi dphi : ℝ → ℝ → ℂ) (a b r0 : ℝ)

/-- ORACLE: spectral-theory/CLeibniz.v : Ig. `I(r) = ∫_a^b φ(r, t) dt`. -/
noncomputable def Ig (r : ℝ) : ℂ := ∫ t in a..b, phi r t

/-- ORACLE: spectral-theory/CLeibniz.v : Jg. `J = ∫_a^b ∂φ(r₀, t) dt`. -/
noncomputable def Jg : ℂ := ∫ t in a..b, dphi r0 t

/-- The uniform first-order estimate (the Rocq section hypothesis `Hunif`). -/
def Unif : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ r t, a ≤ t → t ≤ b → |r - r0| < δ →
    ‖phi r t - phi r0 t - dphi r0 t * (r - r0 : ℝ)‖ ≤ ε * |r - r0|

variable {phi dphi a b r0}

/-- The increment as one integral. -/
theorem increment_eq (hphi : ∀ r, Continuous (phi r)) (hdphi : Continuous (dphi r0)) (r : ℝ) :
    Ig phi a b r - Ig phi a b r0 - Jg dphi a b r0 * (r - r0 : ℝ) =
      ∫ t in a..b, (phi r t - phi r0 t - dphi r0 t * (r - r0 : ℝ)) := by
  rw [Ig, Ig, Jg, intervalIntegral.integral_sub, intervalIntegral.integral_sub]
  · congr 1; exact (intervalIntegral.integral_mul_const _ _).symm
  all_goals first
    | exact (hphi _).intervalIntegrable _ _
    | exact ((hphi r).sub (hphi r0)).intervalIntegrable _ _
    | exact (hdphi.mul continuous_const).intervalIntegrable _ _

/-- The sharp increment bound (no factor 2). -/
theorem leibniz_bound_sharp (hab : a ≤ b) (hphi : ∀ r, Continuous (phi r))
    (hdphi : Continuous (dphi r0)) (hunif : Unif phi dphi a b r0) :
    ∀ ε > 0, ∃ δ > 0, ∀ r, |r - r0| < δ →
      ‖Ig phi a b r - Ig phi a b r0 - Jg dphi a b r0 * (r - r0 : ℝ)‖ ≤
        ε * |r - r0| * (b - a) := by
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := hunif ε hε
  refine ⟨δ, hδ, fun r hr => ?_⟩
  rw [increment_eq hphi hdphi r]
  exact Cintf_ML_sharp _ a b _ hab fun t h1 h2 => hu r t h1 h2 hr

/-- ORACLE: spectral-theory/CLeibniz.v : leibniz_bound. (Factor `2` as in Rocq.) -/
theorem leibniz_bound (hab : a ≤ b) (hphi : ∀ r, Continuous (phi r))
    (hdphi : Continuous (dphi r0)) (hunif : Unif phi dphi a b r0) :
    ∀ ε > 0, ∃ δ > 0, ∀ r, |r - r0| < δ →
      ‖Ig phi a b r - Ig phi a b r0 - Jg dphi a b r0 * (r - r0 : ℝ)‖ ≤
        2 * (ε * |r - r0|) * (b - a) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := leibniz_bound_sharp hab hphi hdphi hunif ε hε
  refine ⟨δ, hδ, fun r hr => (h r hr).trans ?_⟩
  have : 0 ≤ ε * |r - r0| * (b - a) := by
    have := abs_nonneg (r - r0); have : 0 ≤ b - a := by linarith
    positivity
  linarith

/-- The Leibniz rule in mathlib form: `I` is differentiable at `r₀` with derivative `J`. -/
theorem leibniz_hasDerivAt (hab : a ≤ b) (hphi : ∀ r, Continuous (phi r))
    (hdphi : Continuous (dphi r0)) (hunif : Unif phi dphi a b r0) :
    HasDerivAt (Ig phi a b) (Jg dphi a b r0) r0 := by
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, h⟩ := leibniz_bound_sharp hab hphi hdphi hunif (c / (b - a + 1))
    (by have : 0 < b - a + 1 := by linarith
        positivity)
  filter_upwards [Metric.ball_mem_nhds r0 hδ] with r hr
  rw [Metric.mem_ball, Real.dist_eq] at hr
  have e : ‖Ig phi a b r - Ig phi a b r0 - (r - r0) • Jg dphi a b r0‖ =
      ‖Ig phi a b r - Ig phi a b r0 - Jg dphi a b r0 * ((r - r0 : ℝ) : ℂ)‖ := by
    simp only [Complex.real_smul, mul_comm]
  refine e.le.trans ((h r hr).trans ?_)
  rw [Real.norm_eq_abs]
  have hba : 0 ≤ b - a := by linarith
  have hpos : 0 < b - a + 1 := by linarith
  have : c / (b - a + 1) * (b - a) ≤ c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; nlinarith
  calc c / (b - a + 1) * |r - r0| * (b - a) = c / (b - a + 1) * (b - a) * |r - r0| := by ring
    _ ≤ c * |r - r0| := mul_le_mul_of_nonneg_right this (abs_nonneg _)

/-- ORACLE: spectral-theory/CLeibniz.v : leibniz_comp. -/
theorem leibniz_comp (hab : a ≤ b) (hphi : ∀ r, Continuous (phi r))
    (hdphi : Continuous (dphi r0)) (hunif : Unif phi dphi a b r0) (pick : ℂ → ℝ)
    (hmod : ∀ c, |pick c| ≤ ‖c‖)
    (hscal : ∀ h : ℝ, pick (Jg dphi a b r0 * h) = pick (Jg dphi a b r0) * h)
    (hsub : ∀ a' b', pick (a' - b') = pick a' - pick b') :
    HasDerivAt (fun r => pick (Ig phi a b r)) (pick (Jg dphi a b r0)) r0 := by
  have hD := leibniz_hasDerivAt hab hphi hdphi hunif
  rw [hasDerivAt_iff_isLittleO] at hD ⊢
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun r => ?_)) hD
  have e1 : (r - r0) • pick (Jg dphi a b r0) = (r - r0) * pick (Jg dphi a b r0) := rfl
  have e2 : ‖Ig phi a b r - Ig phi a b r0 - (r - r0) • Jg dphi a b r0‖ =
      ‖Ig phi a b r - Ig phi a b r0 - Jg dphi a b r0 * ((r - r0 : ℝ) : ℂ)‖ := by
    simp only [Complex.real_smul, mul_comm]
  rw [one_mul, Real.norm_eq_abs, e1,
    show pick (Ig phi a b r) - pick (Ig phi a b r0) - (r - r0) * pick (Jg dphi a b r0) =
      pick (Ig phi a b r - Ig phi a b r0 - Jg dphi a b r0 * (r - r0 : ℝ)) by
        rw [hsub, hsub, hscal]; ring]
  exact (hmod _).trans (le_of_eq e2.symm)

/-- ORACLE: spectral-theory/CLeibniz.v : leibniz_deriv. -/
theorem leibniz_deriv (hab : a ≤ b) (hphi : ∀ r, Continuous (phi r))
    (hdphi : Continuous (dphi r0)) (hunif : Unif phi dphi a b r0) :
    HasDerivAt (fun r => (Ig phi a b r).re) (Jg dphi a b r0).re r0 ∧
      HasDerivAt (fun r => (Ig phi a b r).im) (Jg dphi a b r0).im r0 := by
  have hD := leibniz_hasDerivAt hab hphi hdphi hunif
  exact ⟨by simpa using Complex.reCLM.hasFDerivAt.comp_hasDerivAt r0 hD,
    by simpa using Complex.imCLM.hasFDerivAt.comp_hasDerivAt r0 hD⟩

end Leibniz

end TDLean.Spectral.CLeibniz
