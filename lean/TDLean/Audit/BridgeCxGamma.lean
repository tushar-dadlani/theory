/-
  TDLean.Audit.BridgeCxGamma -- **the tower's `Γ` is `Complex.Gamma`**.

  `Constructive/CxGamma` defines `Γ(s) = Σ_{n≥0} ∫_n^{n+1} e^{su − e^u} du + Σ_{n≥0} ∫_{−n−1}^{−n} …`
  (`Cx.gR`, `Cx.gL`, `Cx.Gam`) choice-free. Through `toC` (`Audit/BridgeCxProto`) and the integral
  bridge `toC_intI01` (`Audit/BridgeCxInt`):

  * `toC_gu`: the integrand is `gC z u = exp(z u − e^u)`;
  * `toC_gR`, `toC_gL`: the unit pieces are mathlib interval integrals of `gC`;
  * `tendsto_dLim`: the partial sums of a tower `dLim` converge to it in `ℂ`;
  * `integrable_gC`, `integral_gC`: `∫_ℝ e^{zu − e^u} du = Γ(z)` for `Re z > 0` (substitution
    `t = e^{−u}` in `Complex.GammaIntegral`, as in mathlib's `mellin_eq_fourier`);
  * **`toC_Gam`**: `toC (Cx.Gam j S s hs hS) = Complex.Gamma (toC s)`.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeCxInt
import TDLean.Audit.BridgeCxRH
import TDLean.Constructive.CxGamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral

namespace TDLean.Audit.BridgeCx

open TDLean.Constructive Q Filter Topology MeasureTheory

/-- The classical Gamma integrand `e^{zu − e^u}`. -/
noncomputable def gC (z : ℂ) (u : ℝ) : ℂ := Complex.exp (z * u - (Real.exp u : ℂ))

theorem continuous_gC (z : ℂ) : Continuous (gC z) := by
  unfold gC; fun_prop

theorem toC_gu (s : Cx) (u : R) : toC (Cx.gu s u) = gC (toC s) (toReal u) := by
  show toC (Cx.exp (s * Cx.ofR u + -Cx.ofR (R.exp u))) = _
  rw [toC_exp, toC_add, toC_mul, toC_ofR, toC_neg, toC_ofR, toReal_exp, gC, sub_eq_add_neg]

theorem qR_zero' : qR (0 : Q) = 0 := by show ((0 : Int) : ℝ) / ((1 : Nat) : ℝ) = 0; simp
theorem qR_one' : qR (1 : Q) = 1 := by show ((1 : Int) : ℝ) / ((1 : Nat) : ℝ) = 1; simp

theorem toReal_clamp01 {τ : ℝ} (h : τ ∈ Set.Icc (0 : ℝ) 1) :
    toReal (R.clampQ 0 1 (ofReal τ)) = τ := by
  have h1 : R.Le (R.ofQ 0) (ofReal τ) := by
    rw [le_iff, toReal_ofQ, qR_zero', toReal_ofReal]; exact h.1
  have h2 : R.Le (ofReal τ) (R.ofQ 1) := by
    rw [le_iff, toReal_ofQ, qR_one', toReal_ofReal]; exact h.2
  have := eqv_iff.1 (R.clampQ_eqv h1 h2)
  rwa [toReal_ofReal] at this

/-- **`∫_n^{n+1} e^{su − e^u} du`** in mathlib. -/
theorem toC_gR (s : Cx) (n : ℕ) :
    toC (Cx.gR s n) = ∫ u in (n : ℝ)..((n : ℝ) + 1), gC (toC s) u := by
  unfold Cx.gR
  rw [toC_intI01]
  have e : Set.EqOn (fun τ => toC (Cx.gu s (R.ofQ (mq n) + R.clampQ 0 1 (ofReal τ))))
      (fun τ => gC (toC s) (τ + n)) (Set.uIcc 0 1) := fun τ hτ => by
    rw [Set.uIcc_of_le zero_le_one] at hτ
    simp only
    rw [toC_gu, toReal_add, toReal_ofQ, qR_mq', toReal_clamp01 hτ, _root_.add_comm]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_comp_add_right
    (fun u => gC (toC s) u)]
  congr 1 <;> ring

/-- **`∫_{−n−1}^{−n} e^{su − e^u} du`** in mathlib. -/
theorem toC_gL (s : Cx) (n : ℕ) :
    toC (Cx.gL s n) = ∫ u in (-((n : ℝ) + 1))..(-(n : ℝ)), gC (toC s) u := by
  unfold Cx.gL
  rw [toC_intI01]
  have e : Set.EqOn (fun τ => toC (Cx.gu s (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 (ofReal τ))))
      (fun τ => gC (toC s) (τ + -((n : ℝ) + 1))) (Set.uIcc 0 1) := fun τ hτ => by
    rw [Set.uIcc_of_le zero_le_one] at hτ
    simp only
    rw [toC_gu, toReal_add, toReal_neg, toReal_ofQ, qR_mq', toReal_clamp01 hτ]
    congr 1; push_cast; ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_comp_add_right
    (fun u => gC (toC s) u)]
  congr 1 <;> ring

/-- The partial sums of a tower `dLim` converge to it. -/
theorem tendsto_dLim {f : ℕ → Cx} {K j : ℕ} (hf : Cx.DBound f K j) :
    Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), toC (f n)) atTop
      (𝓝 (toC (Cx.dLim f hf))) := by
  have t := tendsto_of_spec (a := fun N => Cx.dsum f N) _ (fun k N hN => Cx.dLim_spec hf k N hN)
  simpa only [toC_dsum] using t

/-! ## `∫_ℝ e^{zu − e^u} du = Γ(z)` -/

private theorem rexp_neg_deriv' :
    ∀ x ∈ Set.univ, HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) Set.univ x :=
  fun x _ => mul_neg_one (Real.exp (-x)) ▸
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt

private theorem rexp_neg_image' : Real.exp ∘ Neg.neg '' Set.univ = Set.Ioi 0 := by
  rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]

private theorem rexp_neg_injOn' : Set.univ.InjOn (Real.exp ∘ Neg.neg) :=
  Real.exp_injective.injOn.comp neg_injective.injOn (Set.univ.mapsTo_univ _)

theorem gamma_subst (z : ℂ) (u : ℝ) :
    |-Real.exp (-u)| • (((-(Real.exp ∘ Neg.neg) u).exp : ℝ) * (((Real.exp ∘ Neg.neg) u : ℝ) : ℂ) ^
      (z - 1)) = gC z (-u) := by
  simp only [Function.comp_apply]
  rw [_root_.abs_neg, _root_.abs_of_pos (Real.exp_pos _), cpow_pos (Real.exp_pos _), Real.log_exp,
    Complex.real_smul, gC]
  push_cast
  simp only [← Complex.exp_add]
  congr 1; ring

theorem integrable_gC {z : ℂ} (hz : 0 < z.re) : Integrable (gC z) := by
  have h := Complex.GammaIntegral_convergent hz
  rw [← rexp_neg_image', integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    rexp_neg_deriv' rexp_neg_injOn'] at h
  rw [integrableOn_univ] at h
  have h2 : Integrable (fun u => gC z (-u)) :=
    h.congr (Eventually.of_forall fun u => gamma_subst z u)
  simpa using h2.comp_neg

theorem integral_gC {z : ℂ} (hz : 0 < z.re) : ∫ u, gC z u = Complex.Gamma z := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, ← rexp_neg_image',
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ rexp_neg_deriv' rexp_neg_injOn',
    setIntegral_univ]
  refine Eq.trans ?_ (integral_congr_ae (Eventually.of_forall fun u => gamma_subst z u)).symm
  exact (integral_neg_eq_self (gC z) volume).symm

/-! ## The tower's `Γ` -/

theorem sum_gR (z : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∫ u in (n : ℝ)..((n : ℝ) + 1), gC z u = ∫ u in (0 : ℝ)..(N : ℝ), gC z u := by
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ => (n : ℝ))
    (f := gC z) (μ := volume) (n := N) fun k _ => (continuous_gC z).intervalIntegrable _ _
  simpa using this

theorem sum_gL (z : ℂ) : ∀ N : ℕ,
    ∑ n ∈ Finset.range N, ∫ u in (-((n : ℝ) + 1))..(-(n : ℝ)), gC z u =
      ∫ u in (-(N : ℝ))..0, gC z u
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_gL z N, _root_.add_comm,
      intervalIntegral.integral_add_adjacent_intervals ((continuous_gC z).intervalIntegrable _ _)
        ((continuous_gC z).intervalIntegrable _ _)]
    push_cast; rfl

/-- **The tower's `Γ` is `Complex.Gamma`.** -/
theorem toC_Gam {j S : ℕ} {s : Cx} (hs : Cx.ZStrip j s) (hS : R.Le (Cx.norm s) (R.ofQ (mq S))) :
    toC (Cx.Gam j S s hs hS) = Complex.Gamma (toC s) := by
  have hz := re_pos_of_strip hs
  set z := toC s
  have tR := tendsto_dLim (Cx.gR_bound hS)
  have tL := tendsto_dLim (Cx.gL_bound hs)
  have t := tL.add tR
  simp only [toC_gR, toC_gL, sum_gR, sum_gL] at t
  have e : (fun N : ℕ => (∫ u in (-((N + 1 : ℕ) : ℝ))..0, gC z u) +
      ∫ u in (0 : ℝ)..((N + 1 : ℕ) : ℝ), gC z u) =
      fun N : ℕ => ∫ u in (-((N + 1 : ℕ) : ℝ))..((N + 1 : ℕ) : ℝ), gC z u := by
    funext N
    exact intervalIntegral.integral_add_adjacent_intervals
      ((continuous_gC z).intervalIntegrable _ _) ((continuous_gC z).intervalIntegrable _ _)
  rw [e] at t
  have hN : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have t2 := intervalIntegral_tendsto_integral (integrable_gC hz) (tendsto_neg_atTop_atBot.comp hN) hN
  show toC (Cx.dLim (Cx.gR s) _ + Cx.dLim (Cx.gL s) _) = _
  rw [toC_add, _root_.add_comm, ← integral_gC hz]
  exact tendsto_nhds_unique t t2

end TDLean.Audit.BridgeCx

/-- info: 'TDLean.Audit.BridgeCx.toC_Gam' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeCx.toC_Gam
