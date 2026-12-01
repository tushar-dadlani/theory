import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TDLean.Millennium.BSD41Birch
import TDLean.Millennium.BSDThetaCoeffBridge

/-!
# `Λ(E₄₁, 1) = 0` in the half-integral form of the tower (classical, given the theta FE)

* `Psi41_eq_nsum`: `Ψ(y) = Σ_n (n/41) a_n(32a2) e^{−2πny}`, `a_n = BSD.an CF.W32 n`: the theta series
  of `E₄₁` with the coefficients `c(n) = χ₄₁(n) a_n(32a2)` of the tower.
* `half_integral_tendsto_zero41`: **if** `Ψ(1/(N y)) = N y² Ψ(y)` (`N = 53792`, the theta functional
  equation of `E₄₁`, root number `+1`), then
  `∫₀^U eᵘ Ψ(eᵘ/√N) du → 0` as `U → ∞`, i.e. `I(1) = ∫₀^∞ eᵘ Φ(u) du = 0` for
  `Φ(u) = Σ c(n) e^{−2πn eᵘ/√N}`, hence `Λ(1) = 2 I(1) = 0`.
-/

namespace TDLean.Millennium.BSD.E41

open Complex Set Filter Topology MeasureTheory
open scoped Real
open TDLean.Millennium.BSD.K41
open TDLean.Millennium.BSD.Theta (tc nrm nrm_nonneg tc_zero_or mem_box_of_nrm)

/-! ## The coefficients -/

lemma legZ_natCast (n : ℕ) : legZ (n : ZMod 41) = leg n 41 := by
  unfold legZ leg
  rw [ZMod.val_natCast, Nat.mod_mod, ← Nat.pow_mod]

lemma summable_Psi_term {y : ℝ} (hy : 0 < y) : Summable fun x : ℤ × ℤ =>
    chiC ((nrm x : ℤ) : ZMod 41) * (tc x : ℂ) * (Real.exp (-2 * π * nR x * y) : ℂ) := by
  refine Summable.of_norm_bounded (summable_u41 hy) fun x => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), u41]
  have : ‖chiC ((nrm x : ℤ) : ZMod 41)‖ ≤ 1 := by
    rw [chiC_apply]
    rcases legZ_sq ((nrm x : ℤ) : ZMod 41) with h | h | h <;> simp [h]
  calc ‖chiC ((nrm x : ℤ) : ZMod 41)‖ * |tc x| * Real.exp (-2 * π * nR x * y)
      ≤ 1 * |tc x| * Real.exp (-2 * π * nR x * y) := by gcongr
    _ = _ := by ring

/-- **The `E₄₁` theta series in `n`-form**: `Ψ(y) = Σ_n (n/41) a_n(32a2) e^{−2πny}`. -/
theorem Psi41_eq_nsum {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ => (leg n 41 : ℂ) * (an CF.W32 n : ℂ) * (Real.exp (-2 * π * n * y) : ℂ))
      (Psi41 y) := by
  classical
  have hs := summable_Psi_term hy
  have hf := hs.hasSum.tsum_fiberwise (fun x : ℤ × ℤ => (nrm x).toNat)
  rw [Psi41]
  convert hf using 1
  funext n
  symm
  have hiff : ∀ x : ℤ × ℤ, (nrm x).toNat = n ↔ nrm x = n := by
    intro x; have := nrm_nonneg x; omega
  rw [tsum_subtype ((fun x : ℤ × ℤ => (nrm x).toNat) ⁻¹' {n}) (fun x : ℤ × ℤ =>
    chiC ((nrm x : ℤ) : ZMod 41) * (tc x : ℂ) * (Real.exp (-2 * π * nR x * y) : ℂ))]
  rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n)]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.sum_eq_single (0, 0)]
      · simp [Set.indicator_apply, tc, leg]
      · intro b hb hne
        simp only [Finset.mem_product, Finset.mem_Icc] at hb
        exact absurd (Prod.ext (by simp; omega) (by simp; omega)) hne
      · intro h; exact absurd (by simp) h
    · rw [an_W32_eq_theta hn, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Set.indicator_apply]
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff]
      unfold CF.tcTerm
      by_cases hx : nrm x = n
      · rw [if_pos hx]
        have hx' : x.1 ^ 2 + 4 * x.2 ^ 2 = (n : ℤ) := hx
        have hnR : nR x = n := by simp only [nR, hx]; push_cast; rfl
        rw [hnR, hx, chiC_apply, show (((n : ℕ) : ℤ) : ZMod 41) = ((n : ℕ) : ZMod 41) by push_cast; rfl,
          legZ_natCast]
        unfold tc
        by_cases h4 : x.1 % 4 = 1
        · rw [if_pos h4, if_pos ⟨h4, hx'⟩]; push_cast; ring
        · rw [if_neg h4, if_neg (fun h => h4 h.1)]; simp
      · rw [if_neg hx, if_neg (fun h => hx h.2)]; simp
  · intro x hx
    rw [Set.indicator_apply, if_neg]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff]
    exact fun h => hx (mem_box_of_nrm h)

/-! ## Continuity of `Ψ` -/

lemma Psi41_eq_birch {y : ℝ} (hy : 0 < y) :
    Psi41 y = g41⁻¹ * ∑ a : ZMod 41, chiC a * f41 ((a.val : ℂ) / 41 + I * y) := by
  rw [← birch_pt41 hy, ← mul_assoc, inv_mul_cancel₀ g41_ne_zero, one_mul]

lemma continuousOn_Psi41 : ContinuousOn Psi41 (Ioi 0) := by
  have hc : ContinuousOn (fun y : ℝ => g41⁻¹ * ∑ a : ZMod 41, chiC a *
      f41 ((a.val : ℂ) / 41 + I * y)) (Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := hy
    refine (ContinuousAt.continuousWithinAt ?_)
    refine continuousAt_const.mul (tendsto_finset_sum _ fun a _ => continuousAt_const.mul ?_)
    have hm : (a.val : ℂ) / 41 + I * y ∈ UH := by
      show 0 < ((a.val : ℂ) / 41 + I * y).im
      have : ((a.val : ℂ) / 41 + I * y).im = y := by
        simp only [add_im, Complex.div_ofNat_im, Complex.natCast_im, mul_im, I_re, I_im, ofReal_re,
          ofReal_im]; ring
      rw [this]; exact hy0
    have hcont : ContinuousAt (fun t : ℝ => (a.val : ℂ) / 41 + I * t) y := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (a.val : ℂ) / 41 + I * t)
      (differentiableAt_f41 hm).continuousAt hcont
  exact hc.congr fun y hy => Psi41_eq_birch hy

/-! ## The half integral -/

/-- The level `N = 53792 = 32 · 41²`. -/
def N41 : ℝ := 53792

lemma N41_pos : (0 : ℝ) < N41 := by norm_num [N41]

/-- The theta functional equation of `E₄₁` (root number `+1`), as a hypothesis. -/
def ThetaFE41 : Prop := ∀ y : ℝ, 0 < y → Psi41 (1 / (N41 * y)) = (N41 * y ^ 2 : ℝ) * Psi41 y

/-- Under the FE: `∫_{1/(N T)}^{1/√N} Ψ = ∫_{1/√N}^T Ψ` for `T ≥ 1/√N`. -/
lemma fold41 (hFE : ThetaFE41) {T : ℝ} (hT : 1 / Real.sqrt N41 ≤ T) :
    ∫ y in (1 / (N41 * T))..(1 / Real.sqrt N41), Psi41 y =
      ∫ y in (1 / Real.sqrt N41)..T, Psi41 y := by
  have hs : 0 < Real.sqrt N41 := Real.sqrt_pos.mpr N41_pos
  have hs2 : Real.sqrt N41 * Real.sqrt N41 = N41 := Real.mul_self_sqrt N41_pos.le
  set s := 1 / Real.sqrt N41 with hsdef
  have hs0 : 0 < s := by positivity
  have hT0 : 0 < T := lt_of_lt_of_le hs0 hT
  have hu : uIcc s T ⊆ Ioi 0 := by
    rw [uIcc_of_le hT]; intro x hx; exact lt_of_lt_of_le hs0 hx.1
  have hN0 : N41 ≠ 0 := N41_pos.ne'
  -- substitution `y = 1/(N w)`
  have hsub := intervalIntegral.integral_comp_smul_deriv' (a := s) (b := T)
    (f := fun w => N41⁻¹ * w⁻¹) (f' := fun w => N41⁻¹ * -(w ^ 2)⁻¹) (g := Psi41)
    (fun w hw => (hasDerivAt_inv (hu hw).ne').const_mul N41⁻¹)
    (continuousOn_const.mul (ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_pow 2)
      (fun w hw => pow_ne_zero _ (hu hw).ne'))))
    (by
      refine continuousOn_Psi41.mono ?_
      rintro _ ⟨w, hw, rfl⟩
      have hw0 : 0 < w := hu hw
      show 0 < N41⁻¹ * w⁻¹
      exact mul_pos (inv_pos.mpr N41_pos) (inv_pos.mpr hw0))
  have hfs : N41⁻¹ * s⁻¹ = s := by
    rw [hsdef]; field_simp; nlinarith [hs2]
  have hfT : N41⁻¹ * T⁻¹ = 1 / (N41 * T) := by rw [one_div, mul_inv]
  simp only [hfs, hfT] at hsub
  have hcongr : ∫ w in s..T, (N41⁻¹ * -(w ^ 2)⁻¹) • (Psi41 ∘ fun w => N41⁻¹ * w⁻¹) w =
      ∫ w in s..T, -Psi41 w := by
    refine intervalIntegral.integral_congr fun w hw => ?_
    have hw0 : 0 < w := hu hw
    have e : N41⁻¹ * w⁻¹ = 1 / (N41 * w) := by rw [one_div, mul_inv]
    simp only [Function.comp, e, hFE w hw0, real_smul]
    have : (N41 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0
    have : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0.ne'
    push_cast; field_simp
  have key : ∫ y in s..(1 / (N41 * T)), Psi41 y = ∫ w in s..T, -Psi41 w := hsub.symm.trans hcongr
  calc ∫ y in (1 / (N41 * T))..s, Psi41 y = -∫ y in s..(1 / (N41 * T)), Psi41 y :=
        intervalIntegral.integral_symm _ _
    _ = -∫ w in s..T, -Psi41 w := by rw [key]
    _ = ∫ y in s..T, Psi41 y := by rw [intervalIntegral.integral_neg, neg_neg]

/-- **`I(1) = 0` under the theta functional equation**: `∫₀^U eᵘ Ψ(eᵘ/√N) du → 0` as `U → ∞`. -/
theorem half_integral_tendsto_zero41 (hFE : ThetaFE41) :
    Tendsto (fun U : ℝ => ∫ u in (0 : ℝ)..U, (Real.exp u : ℂ) * Psi41 (Real.exp u / Real.sqrt N41))
      atTop (𝓝 0) := by
  have hs : 0 < Real.sqrt N41 := Real.sqrt_pos.mpr N41_pos
  set s := 1 / Real.sqrt N41 with hsdef
  have hs0 : 0 < s := by positivity
  -- `∫_s^T Ψ → 0`
  have hmain : Tendsto (fun T : ℝ => ∫ y in s..T, Psi41 y) atTop (𝓝 0) := by
    have hpair : Tendsto (fun T : ℝ => ((1 / (N41 * T) : ℝ), T)) atTop (𝓝[>] 0 ×ˢ atTop) := by
      refine Tendsto.prodMk ?_ tendsto_id
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_id.const_mul_atTop N41_pos)
        simpa using this
      · filter_upwards [eventually_gt_atTop 0] with T hT
        exact div_pos one_pos (mul_pos N41_pos hT)
    have h2 := (integral_Psi41_tendsto_zero.comp hpair).const_mul (1 / 2 : ℂ)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop s] with T hT
    simp only [Function.comp]
    have hT0 : 0 < T := lt_of_lt_of_le hs0 hT
    have hNT : 0 < 1 / (N41 * T) := div_pos one_pos (mul_pos N41_pos hT0)
    have hi1 : IntervalIntegrable Psi41 volume (1 / (N41 * T)) s :=
      (continuousOn_Psi41.mono fun y hy => by
        rcases le_total (1 / (N41 * T)) s with h | h
        · rw [uIcc_of_le h] at hy; exact lt_of_lt_of_le hNT hy.1
        · rw [uIcc_of_ge h] at hy; exact lt_of_lt_of_le hs0 hy.1).intervalIntegrable
    have hi2 : IntervalIntegrable Psi41 volume s T :=
      (continuousOn_Psi41.mono fun y hy => by
        rw [uIcc_of_le hT] at hy; exact lt_of_lt_of_le hs0 hy.1).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, fold41 hFE hT]
    ring
  -- substitution `y = eᵘ/√N`
  have hsub : ∀ U : ℝ, 0 ≤ U → ∫ u in (0 : ℝ)..U, (Real.exp u : ℂ) * Psi41 (Real.exp u / Real.sqrt N41)
      = (Real.sqrt N41 : ℂ) * ∫ y in s..(Real.exp U / Real.sqrt N41), Psi41 y := by
    intro U hU
    have h := intervalIntegral.integral_comp_smul_deriv' (a := 0) (b := U)
      (f := fun u => Real.exp u / Real.sqrt N41) (f' := fun u => Real.exp u / Real.sqrt N41)
      (g := Psi41) (fun u _ => (Real.hasDerivAt_exp u).div_const _)
      ((Real.continuous_exp.div_const _).continuousOn)
      (continuousOn_Psi41.mono (by rintro _ ⟨u, _, rfl⟩; exact div_pos (Real.exp_pos u) hs))
    simp only [Real.exp_zero] at h
    rw [show (1 : ℝ) / Real.sqrt N41 = s from rfl] at h
    have hc : (Real.sqrt N41 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    calc ∫ u in (0 : ℝ)..U, (Real.exp u : ℂ) * Psi41 (Real.exp u / Real.sqrt N41)
        = ∫ u in (0 : ℝ)..U, (Real.sqrt N41 : ℂ) * ((Real.exp u / Real.sqrt N41) •
            (Psi41 ∘ fun u => Real.exp u / Real.sqrt N41) u) := by
          refine intervalIntegral.integral_congr fun u _ => ?_
          simp only [Function.comp, real_smul]
          push_cast; field_simp
      _ = (Real.sqrt N41 : ℂ) * ∫ u in (0 : ℝ)..U, (Real.exp u / Real.sqrt N41) •
            (Psi41 ∘ fun u => Real.exp u / Real.sqrt N41) u :=
          intervalIntegral.integral_const_mul _ _
      _ = _ := congrArg (fun z => (Real.sqrt N41 : ℂ) * z) h
  have hU : Tendsto (fun U : ℝ => Real.exp U / Real.sqrt N41) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_div_const hs
  have := (hmain.comp hU).const_mul (Real.sqrt N41 : ℂ)
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with U hU0
  rw [hsub U hU0]; rfl

end TDLean.Millennium.BSD.E41
