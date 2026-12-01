import Mathlib.NumberTheory.GaussSum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TDLean.Millennium.BSD41Cusp

/-!
# Birch's formula and the vanishing of the twisted period for `E₄₁` (classical)

`χ = (·/41)` (as the multiplicative character `chi41M` built from `K41.leg`),
`ψ(a) = e^{2πi a/41}`, `g = Σ_a χ(a) ψ(a)` its Gauss sum (`g² = χ(−1)·41 ≠ 0`).

The twist of the `32a2` theta series by `χ`, the `q`-series of `E₄₁ : y² = x³ − 1681x` on the
imaginary axis, is (lattice form)

  `Ψ(y) = Σ_{(a,c)} χ(a² + 4c²) tc(a,c) e^{−2π (a² + 4c²) y}`.

* `birch_pt41`: `g Ψ(y) = Σ_a χ(a) f(a/41 + iy)` (Birch's decomposition);
* `integral_f41`: `∫_ε^T f(x + iy) dy = (E(x + iT) − E(x + iε))/i`;
* the cusp values `E(a/41 + iε) → κ(4a/41) Φ` (`BSD41Cusp`) and `E(x + iT) → 0`;
* `S41_C`: `Σ_a χ(a) κ(4a/41) = 0` (the kernel computation of `BSD41Kappa`).

**`integral_Psi41_tendsto_zero`: `∫_ε^T Ψ(y) dy → 0` as `ε → 0⁺`, `T → ∞`**: the improper
integral `∫₀^∞ Ψ(y) dy`, which is `L(E₄₁, 1)/(2π)`, vanishes.
-/

namespace TDLean.Millennium.BSD.E41

open Complex Set Filter Topology MeasureTheory
open scoped Real
open TDLean.Millennium.BSD.K41
open TDLean.Millennium.BSD.Theta (tc nrm)

instance : Fact (Nat.Prime 41) := ⟨by norm_num⟩

/-! ## The character `(·/41)` and its Gauss sum -/

/-- `(a/41)` on `ZMod 41`. -/
def legZ (a : ZMod 41) : ℤ := leg a.val 41

lemma legZ_mul : ∀ a b : ZMod 41, legZ (a * b) = legZ a * legZ b := by decide +kernel

lemma legZ_one : legZ 1 = 1 := by decide

lemma legZ_zero : legZ 0 = 0 := by decide

lemma legZ_sq : ∀ a : ZMod 41, legZ a = 0 ∨ legZ a = 1 ∨ legZ a = -1 := by decide +kernel

lemma legZ_ne_zero : ∀ a : ZMod 41, a ≠ 0 → legZ a ≠ 0 := by decide +kernel

/-- The quadratic character mod `41` as a `MulChar`. -/
def chi41M : MulChar (ZMod 41) ℤ where
  toFun := legZ
  map_one' := legZ_one
  map_mul' := legZ_mul
  map_nonunit' := fun a ha => by
    by_contra h
    exact ha (isUnit_iff_ne_zero.mpr fun h0 => h (by rw [h0]; exact legZ_zero))

lemma chi41M_apply (a : ZMod 41) : chi41M a = legZ a := rfl

lemma chi41M_quad : chi41M.IsQuadratic := fun a => by
  rw [chi41M_apply]; rcases legZ_sq a with h | h | h <;> simp [h]

lemma chi41M_ne_one : chi41M ≠ 1 := by
  intro h
  have h3 : chi41M 3 = (1 : MulChar (ZMod 41) ℤ) 3 := by rw [h]
  rw [chi41M_apply, MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide))] at h3
  exact absurd h3 (by decide)

/-- `χ` with values in `ℂ`. -/
noncomputable def chiC : MulChar (ZMod 41) ℂ := chi41M.ringHomComp (Int.castRingHom ℂ)

lemma chiC_apply (a : ZMod 41) : chiC a = (legZ a : ℂ) := rfl

lemma chiC_ne_one : chiC ≠ 1 := by
  intro h
  have h3 : chiC 3 = (1 : MulChar (ZMod 41) ℂ) 3 := by rw [h]
  rw [chiC_apply, MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide))] at h3
  have : legZ 3 = -1 := by decide
  rw [this] at h3; norm_num at h3

/-- `ψ(a) = e^{2πi a/41}`. -/
noncomputable def psi41 : AddChar (ZMod 41) ℂ := ZMod.stdAddChar

/-- The Gauss sum `g = Σ_a (a/41) e^{2πi a/41}`. -/
noncomputable def g41 : ℂ := gaussSum chiC psi41

lemma g41_ne_zero : g41 ≠ 0 := by
  intro h
  have hsq := gaussSum_sq chiC_ne_one (chi41M_quad.comp _) (ZMod.isPrimitive_stdAddChar 41)
  have hsq' : g41 ^ 2 = chiC (-1) * 41 := by rw [g41, psi41, hsq]; simp
  have hc : chiC (-1) ≠ 0 := by rw [chiC_apply]; exact_mod_cast legZ_ne_zero _ (by decide)
  rw [h] at hsq'
  have : chiC (-1) * 41 = 0 := by rw [← hsq']; ring
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hc h1
  · norm_num at h1

/-- `Σ_a χ(a) ψ(am) = χ(m) g`. -/
lemma gauss_shift (m : ZMod 41) : ∑ a, chiC a * psi41 (a * m) = chiC m * g41 := by
  by_cases hm : m = 0
  · subst hm
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, MulChar.map_zero, zero_mul]
    exact MulChar.sum_eq_zero_of_ne_one chiC_ne_one
  · have hu : IsUnit m := isUnit_iff_ne_zero.mpr hm
    have h := gaussSum_mulShift chiC psi41 hu.unit
    have hsq : chiC m * chiC m = 1 := by
      rw [chiC_apply]
      rcases legZ_sq m with h0 | h0 | h0
      · exact absurd h0 (legZ_ne_zero m hm)
      · rw [h0]; norm_num
      · rw [h0]; norm_num
    rw [g41, ← h]
    simp only [IsUnit.unit_spec, gaussSum, AddChar.mulShift_apply]
    rw [← mul_assoc, hsq, one_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_comm a m]

/-! ## Birch's decomposition -/

/-- The `E₄₁` theta series on the imaginary axis, lattice form. -/
noncomputable def Psi41 (y : ℝ) : ℂ :=
  ∑' x : ℤ × ℤ, chiC ((nrm x : ℤ) : ZMod 41) * (tc x : ℂ) * (Real.exp (-2 * π * nR x * y) : ℂ)

lemma psi41_int (j : ℤ) : psi41 (j : ZMod 41) = cexp (2 * π * I * j / 41) := by
  rw [psi41, ZMod.stdAddChar_coe]; push_cast; ring_nf

lemma ex_cusp (x : ℤ × ℤ) (a : ZMod 41) (y : ℝ) :
    ex x ((a.val : ℂ) / 41 + I * y) =
      psi41 (a * ((nrm x : ℤ) : ZMod 41)) * (Real.exp (-2 * π * nR x * y) : ℂ) := by
  have hc : a * ((nrm x : ℤ) : ZMod 41) = (((a.val : ℤ) * nrm x : ℤ) : ZMod 41) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hc, psi41_int, ex, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [nR]; push_cast
  linear_combination (2 * π * ((nrm x : ℤ) : ℂ) * y) * Complex.I_mul_I

lemma summable_fT {τ : ℂ} (hτ : τ ∈ UH) : Summable fun x => fT x τ :=
  Summable.of_norm_bounded (summable_u41 hτ) fun x => norm_fT_le x le_rfl

/-- **Birch's decomposition**: `g Ψ(y) = Σ_a χ(a) f(a/41 + iy)`. -/
theorem birch_pt41 {y : ℝ} (hy : 0 < y) :
    g41 * Psi41 y = ∑ a : ZMod 41, chiC a * f41 ((a.val : ℂ) / 41 + I * y) := by
  have hmem : ∀ a : ZMod 41, (a.val : ℂ) / 41 + I * y ∈ UH := fun a => by
    show 0 < ((a.val : ℂ) / 41 + I * y).im
    have : ((a.val : ℂ) / 41 + I * y).im = y := by
      simp only [add_im, Complex.div_ofNat_im, Complex.natCast_im, mul_im, I_re, I_im, ofReal_re,
        ofReal_im]; ring
    rw [this]; exact hy
  simp only [f41, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun a _ => (summable_fT (hmem a)).mul_left _), Psi41,
    ← tsum_mul_left]
  congr 1; funext x
  simp only [fT, ex_cusp]
  have h := gauss_shift ((nrm x : ℤ) : ZMod 41)
  calc g41 * (chiC ((nrm x : ℤ) : ZMod 41) * (tc x : ℂ) * (Real.exp (-2 * π * nR x * y) : ℂ))
      = (∑ a, chiC a * psi41 (a * ((nrm x : ℤ) : ZMod 41))) * ((tc x : ℂ) *
          (Real.exp (-2 * π * nR x * y) : ℂ)) := by rw [h]; ring
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring

/-! ## The period integrals -/

lemma vert_mem (x0 : ℝ) {y : ℝ} (hy : 0 < y) : (x0 : ℂ) + I * y ∈ UH := by
  show 0 < ((x0 : ℂ) + I * y).im; simpa using hy

lemma hasDerivAt_vert (x0 : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => E41 ((x0 : ℂ) + I * t)) (f41 ((x0 : ℂ) + I * y) * I) y := by
  have h1 : HasDerivAt (fun w : ℂ => (x0 : ℂ) + I * w) I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).const_mul I).const_add (x0 : ℂ)
  have h2 := (hasDerivAt_E41 (vert_mem x0 hy)).comp (y : ℂ) h1
  exact h2.comp_ofReal

lemma continuousOn_vert (x0 : ℝ) {ε T : ℝ} (hε : 0 < ε) (hT : ε ≤ T) :
    ContinuousOn (fun t : ℝ => f41 ((x0 : ℂ) + I * t)) (uIcc ε T) := by
  intro t ht
  rw [uIcc_of_le hT] at ht
  have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
  have hc : ContinuousAt (fun t : ℝ => (x0 : ℂ) + I * t) t := by fun_prop
  exact (ContinuousAt.comp (f := fun t : ℝ => (x0 : ℂ) + I * t)
    (differentiableAt_f41 (vert_mem x0 ht0)).continuousAt hc).continuousWithinAt

lemma intervalIntegrable_vert (x0 : ℝ) {ε T : ℝ} (hε : 0 < ε) (hT : ε ≤ T) :
    IntervalIntegrable (fun t : ℝ => f41 ((x0 : ℂ) + I * t)) volume ε T :=
  (continuousOn_vert x0 hε hT).intervalIntegrable

/-- **The period integral**: `∫_ε^T f(x + iy) dy = (E(x + iT) − E(x + iε))/i`. -/
theorem integral_f41 (x0 : ℝ) {ε T : ℝ} (hε : 0 < ε) (hT : ε ≤ T) :
    ∫ y in ε..T, f41 ((x0 : ℂ) + I * y) =
      (E41 ((x0 : ℂ) + I * T) - E41 ((x0 : ℂ) + I * ε)) / I := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => E41 ((x0 : ℂ) + I * t)) (f' := fun t => f41 ((x0 : ℂ) + I * t) * I)
    (fun t ht => by
      rw [uIcc_of_le hT] at ht
      exact hasDerivAt_vert x0 (lt_of_lt_of_le hε ht.1))
    ((intervalIntegrable_vert x0 hε hT).mul_const I)
  simp only at h
  have key : (∫ y in ε..T, f41 ((x0 : ℂ) + I * y)) * I =
      E41 ((x0 : ℂ) + I * T) - E41 ((x0 : ℂ) + I * ε) := by
    refine Eq.trans ?_ h
    exact (intervalIntegral.integral_mul_const I _).symm
  rw [← key]
  exact (mul_div_cancel_right₀ _ Complex.I_ne_zero).symm

/-- **The twisted period**: `g ∫_ε^T Ψ = Σ_a χ(a) (E(a/41 + iT) − E(a/41 + iε))/i`. -/
theorem integral_Psi41 {ε T : ℝ} (hε : 0 < ε) (hT : ε ≤ T) :
    g41 * ∫ y in ε..T, Psi41 y = ∑ a : ZMod 41, chiC a *
      ((E41 (((a.val : ℝ) / 41 : ℝ) + I * T) - E41 (((a.val : ℝ) / 41 : ℝ) + I * ε)) / I) := by
  have hcongr : EqOn (fun y => g41 * Psi41 y)
      (fun y => ∑ a : ZMod 41, chiC a * f41 ((((a.val : ℝ) / 41 : ℝ) : ℂ) + I * y)) (uIcc ε T) := by
    intro y hy
    rw [uIcc_of_le hT] at hy
    simp only
    rw [birch_pt41 (lt_of_lt_of_le hε hy.1)]
    push_cast; rfl
  calc g41 * ∫ y in ε..T, Psi41 y = ∫ y in ε..T, g41 * Psi41 y :=
        (intervalIntegral.integral_const_mul g41 Psi41).symm
    _ = ∫ y in ε..T, ∑ a : ZMod 41, chiC a * f41 ((((a.val : ℝ) / 41 : ℝ) : ℂ) + I * y) :=
        intervalIntegral.integral_congr hcongr
    _ = ∑ a : ZMod 41, ∫ y in ε..T, chiC a * f41 ((((a.val : ℝ) / 41 : ℝ) : ℂ) + I * y) :=
        intervalIntegral.integral_finset_sum fun a _ => (intervalIntegrable_vert _ hε hT).const_mul _
    _ = ∑ a : ZMod 41, chiC a * ∫ y in ε..T, f41 ((((a.val : ℝ) / 41 : ℝ) : ℂ) + I * y) :=
        Finset.sum_congr rfl fun a _ => intervalIntegral.integral_const_mul _ _
    _ = _ := Finset.sum_congr rfl fun a _ => by rw [integral_f41 _ hε hT]

/-! ## Limits -/

lemma E41_atTop (x0 : ℝ) : Tendsto (fun T : ℝ => E41 ((x0 : ℂ) + I * T)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Y, hY⟩ := E41_small hε
  refine ⟨|Y| + 1, fun T hT => ?_⟩
  rw [dist_zero_right]
  apply hY
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add]
  linarith [le_abs_self Y]

lemma kapO_41 : ∀ a : ZMod 41, kapO 43 (4 * ((a.val : ℕ) : ℤ)) 41 = some (kappa a.val 41) := by
  decide +kernel

lemma cusp_a41 (a : ZMod 41) :
    Tendsto (fun ε : ℝ => E41 ((((a.val : ℝ) / 41 : ℝ) : ℂ) + I * ε)) (𝓝[>] 0)
      (𝓝 (toCG (kappa a.val 41) * Phi41)) := by
  have hc := cusp41 (by norm_num) (kapO_41 a)
  have hmap : Tendsto (fun ε : ℝ => 4 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_const_mul (4 : ℝ)).tendsto 0)
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_Ioi] at hx ⊢; linarith
  refine (hc.comp hmap).congr fun ε => ?_
  simp only [Function.comp, G41]
  congr 1
  push_cast; ring

/-- **The lone zero, arithmetic form over `ℂ`**: `Σ_a χ(a) κ(4a/41) = 0`. -/
theorem S41_C : ∑ a : ZMod 41, chiC a * toCG (kappa a.val 41) = 0 := by
  have h1 : ∑ a : ZMod 41, legZ a * (kappa a.val 41).1 = 0 := by decide +kernel
  have h2 : ∑ a : ZMod 41, legZ a * (kappa a.val 41).2 = 0 := by decide +kernel
  have e : ∀ a : ZMod 41, chiC a * toCG (kappa a.val 41) =
      ((legZ a * (kappa a.val 41).1 : ℤ) : ℂ) + ((legZ a * (kappa a.val 41).2 : ℤ) : ℂ) * I := by
    intro a; rw [chiC_apply, toCG]; push_cast; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum, h1, h2]
  simp

/-- **`L(E₄₁, 1) = 0`, period form**: the improper integral `∫₀^∞ Ψ(y) dy` of the `E₄₁` theta
series vanishes: `∫_ε^T Ψ → 0` as `ε → 0⁺` and `T → ∞`. -/
theorem integral_Psi41_tendsto_zero :
    Tendsto (fun p : ℝ × ℝ => ∫ y in p.1..p.2, Psi41 y) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  set L : ℝ × ℝ → ℂ := fun p => g41⁻¹ * ∑ a : ZMod 41, chiC a *
      ((E41 (((a.val : ℝ) / 41 : ℝ) + I * p.2) - E41 (((a.val : ℝ) / 41 : ℝ) + I * p.1)) / I)
  have hL : Tendsto L (𝓝[>] 0 ×ˢ atTop) (𝓝 (g41⁻¹ * ∑ a : ZMod 41, chiC a *
      ((0 - toCG (kappa a.val 41) * Phi41) / I))) := by
    refine Tendsto.const_mul _ (tendsto_finset_sum _ fun a _ => Tendsto.const_mul _ ?_)
    exact (((E41_atTop _).comp tendsto_snd).sub ((cusp_a41 a).comp tendsto_fst)).div_const I
  have h0 : g41⁻¹ * ∑ a : ZMod 41, chiC a * ((0 - toCG (kappa a.val 41) * Phi41) / I) = 0 := by
    have : ∑ a : ZMod 41, chiC a * ((0 - toCG (kappa a.val 41) * Phi41) / I) =
        -(Phi41 / I) * ∑ a : ZMod 41, chiC a * toCG (kappa a.val 41) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, S41_C, mul_zero, mul_zero]
  rw [h0] at hL
  refine hL.congr' ?_
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, 0 < p.1 ∧ p.1 ≤ p.2 := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, p.1 ∈ Ioo (0 : ℝ) 1 :=
      tendsto_fst.eventually (Ioo_mem_nhdsGT one_pos)
    have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, (1 : ℝ) ≤ p.2 :=
      tendsto_snd.eventually (eventually_ge_atTop 1)
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1.1, by linarith [hp1.2]⟩
  filter_upwards [hev] with p hp
  simp only [L]
  rw [← integral_Psi41 hp.1 hp.2, ← mul_assoc, inv_mul_cancel₀ g41_ne_zero, one_mul]

end TDLean.Millennium.BSD.E41
