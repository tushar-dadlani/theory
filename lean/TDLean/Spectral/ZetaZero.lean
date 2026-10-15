/-
  TDLean.Spectral.ZetaZero

  ORACLE: spectral-theory/ZetaZero.v

  WHAT THE ROCQ FILE PROVES. Despite its name, **no zero of ζ**: the file computes the *value*
  `ζ(0) = −1/2`, as a limit. Helpers: limits respect `≤` (`Un_cv_le_lim`), improper integrals
  over `[1, ∞)` are monotone and nonnegative (`improper_mono`, `improper_nonneg`), the θ-tail
  `T` is nonnegative and monotone (`T_nonneg`, `T_le`), `Un_cv_shift0`, `Un_cv_inv`, and
  `zeta_ext x = x J(x) π^{x/2} (1/2) / Γ(x/2 + 1)` for `x > 0` (`zeta_ext_recur`). Main
  theorem `zeta_zero`: for every sequence `a_k ∈ (0, 1)`, `a_k → 0`, **conditionally on**
  `Γ(a_k/2 + 1) → 1`, `zeta_ext(a_k) → −1/2`. All 9 Rocq results are ported with their names.

  BEYOND ROCQ.
  * The hypothesis `Γ(a_k/2 + 1) → 1` is a theorem (`Gam_tendsto_one`, continuity of
    mathlib's `Γ` at `1`), so `zeta_zero_uncond` is unconditional; the restrictions
    `0 < a_k < 1` are unnecessary: `zeta_ext x → −1/2` as `x → 0`, `x ≠ 0`, from both sides
    (`zeta_ext_tendsto_zero`).
  * **The removable singularity of the continued ζ at `0`**, in `ℂ` (the cancellation that
    `TDLean.FE.Continuation` leaves open): `zetaFE` agrees on a punctured neighbourhood of `0`
    with `zetaReg s = ξ(s) π^{s/2} / ((s − 1) Γ(s/2 + 1))` (`zetaFE_eq_zetaReg`), which is
    complex-differentiable at `0` (`differentiableAt_zetaReg_zero`) with
    `zetaReg 0 = −1/2` (`zetaReg_zero`); hence `zetaFE s → −1/2` as `s → 0`
    (`tendsto_zetaFE_zero`).

  FINDINGS.
  * Misnamed for a reader looking for zeros: "ZetaZero" is `ζ` *at* zero. `ζ(0) = −1/2 ≠ 0`;
    the file exhibits no zero of ζ, trivial or nontrivial.
  * `zeta_zero` is conditional in Rocq (the file says so), the condition being true.
  * The point value is a convention: `zeta_ext 0 = 0` and `TDLean.FE.zetaFE 0 = 0`
    (division by `Γ(0) = 0`), so neither is continuous at `0` (`zeta_ext_not_continuousAt_zero`).
    The honest value `ζ(0) = −1/2` is the limit, equivalently `zetaReg 0`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaTrivialZeros
import TDLean.Spectral.GammaRecur
import TDLean.Spectral.XiReflection
import TDLean.FE.Xi
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

namespace TDLean.Spectral.ZetaZero

open Real Filter Topology MeasureTheory Set
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.ImproperCv1 (ImproperCv1 ImproperCv1_iff)
open TDLean.Spectral.MellinTail (T T_spec wker wker_int)
open TDLean.Spectral.RiemannThetaFE (J)
open TDLean.Spectral.XiTwoSided (GamH GamH_eq_Gamma zeta_ext zeta_ext_eq_zetaFE)

/-! ## Comparison of limits and of improper integrals -/

/-- ORACLE: spectral-theory/ZetaZero.v : Un_cv_le_lim. -/
theorem Un_cv_le_lim (a b : ℕ → ℝ) (la lb : ℝ) (hab : ∀ n, a n ≤ b n)
    (ha : Tendsto a atTop (𝓝 la)) (hb : Tendsto b atTop (𝓝 lb)) : la ≤ lb :=
  le_of_tendsto_of_tendsto' ha hb hab

/-- ORACLE: spectral-theory/ZetaZero.v : improper_mono.
(Rocq's Riemann-integrability witnesses are interval integrability.) -/
theorem improper_mono (f g : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b) (If Ig : ℝ)
    (HIf : ImproperCv1 f If) (HIg : ImproperCv1 g Ig) (hle : ∀ u, 1 ≤ u → f u ≤ g u) :
    If ≤ Ig := by
  refine le_of_tendsto_of_tendsto ((ImproperCv1_iff _ _).1 HIf) ((ImproperCv1_iff _ _).1 HIg) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA
  exact intervalIntegral.integral_mono_on hA (hf 1 A) (hg 1 A) fun u hu => hle u hu.1

/-- ORACLE: spectral-theory/ZetaZero.v : improper_nonneg. -/
theorem improper_nonneg (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b) (If : ℝ)
    (HIf : ImproperCv1 f If) (hpos : ∀ u, 1 ≤ u → 0 ≤ f u) : 0 ≤ If :=
  improper_mono (fun _ => 0) f (fun _ _ => intervalIntegrable_const) hf 0 If
    ((ImproperCv1_iff _ _).2 (by simp)) HIf hpos

/-! ## `T` is nonnegative and monotone -/

/-- ORACLE: spectral-theory/ZetaZero.v : T_nonneg. -/
theorem T_nonneg (s : ℝ) : 0 ≤ T s :=
  improper_nonneg (wker s) (wker_int s) (T s) (T_spec s) fun u _ => MellinTail.wker_nonneg s u

/-- ORACLE: spectral-theory/ZetaZero.v : T_le. -/
theorem T_le (x y : ℝ) (hxy : x ≤ y) : T x ≤ T y :=
  improper_mono (wker x) (wker y) (wker_int x) (wker_int y) (T x) (T y) (T_spec x) (T_spec y)
    fun u _ => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (MellinElem.clamp_ge1 u) (by linarith))
      (RiemannPsi.Psi_nonneg _)

/-! ## Sequence helpers -/

/-- ORACLE: spectral-theory/ZetaZero.v : Un_cv_shift0. -/
theorem Un_cv_shift0 (u : ℕ → ℝ) (l : ℝ) (h : Tendsto (fun k => u k - l) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 l) := by
  simpa using h.add_const l

/-- ORACLE: spectral-theory/ZetaZero.v : Un_cv_inv. -/
theorem Un_cv_inv (u : ℕ → ℝ) (l : ℝ) (hu : Tendsto u atTop (𝓝 l)) (hl : l ≠ 0) :
    Tendsto (fun n => (u n)⁻¹) atTop (𝓝 l⁻¹) :=
  hu.inv₀ hl

/-! ## `zeta_ext` through the Gamma recurrence -/

/-- `zeta_ext x = x J(x) π^{x/2} (1/2) / Γ(x/2 + 1)` for every real `x ≠ 0` (mathlib's `Γ`). -/
theorem zeta_ext_recur_Gamma (x : ℝ) (hx : x ≠ 0) :
    zeta_ext x = x * J x * π ^ (x / 2) * (1 / 2) / Real.Gamma (x / 2 + 1) := by
  rw [zeta_ext, GamH_eq_Gamma, Real.Gamma_add_one (by positivity)]
  by_cases hG : Real.Gamma (x / 2) = 0
  · simp [hG]
  · field_simp

/-- ORACLE: spectral-theory/ZetaZero.v : zeta_ext_recur. -/
theorem zeta_ext_recur (x : ℝ) (Hx : 0 < x) (_Hx2 : 0 < x / 2) (Hx21 : 0 < x / 2 + 1) :
    zeta_ext x = x * J x * π ^ (x / 2) * (1 / 2) / Gam (x / 2 + 1) := by
  rw [zeta_ext_recur_Gamma x Hx.ne', Gam_eq_Gamma _ Hx21]

/-! ## Beyond Rocq: the removable singularity of `ζ` at `0` -/

/-- The regularised continued zeta near `0`: `ξ(s) π^{s/2} / ((s − 1) Γ(s/2 + 1))`. -/
noncomputable def zetaReg (s : ℂ) : ℂ :=
  TDLean.FE.xi s * ((π : ℝ) : ℂ) ^ (s / 2) / ((s - 1) * Complex.Gamma (s / 2 + 1))

/-- `zetaReg 0 = −1/2`. -/
theorem zetaReg_zero : zetaReg 0 = -(1 / 2) := by
  simp [zetaReg, TDLean.FE.xi]
  norm_num

/-- `zetaReg` is complex-differentiable at `0`. -/
theorem differentiableAt_zetaReg_zero : DifferentiableAt ℂ zetaReg 0 := by
  have hπ : ((π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2 + 1)) 0 := by
    have h1 : DifferentiableAt ℂ Complex.Gamma ((0 : ℂ) / 2 + 1) := by
      simpa using Complex.differentiableAt_Gamma_one
    exact h1.comp (0 : ℂ) ((differentiableAt_id.div_const 2).add_const 1)
  refine ((TDLean.FE.differentiable_xi 0).mul
    ((differentiableAt_id.div_const 2).const_cpow (Or.inl hπ))).div
    ((differentiableAt_id.sub_const 1).mul hG) ?_
  simp

/-- On `0 < |s| < 2` (so `s ≠ 0, 1`), the continued `ζ` is `zetaReg`. -/
theorem zetaFE_eq_zetaReg (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    TDLean.FE.zetaFE s = zetaReg s := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  rw [zetaReg, TDLean.FE.xi_eq h0 h1, Complex.Gamma_add_one _ (by simpa using h0),
    TDLean.FE.zetaFE]
  by_cases hG : Complex.Gamma (s / 2) = 0
  · simp [hG]
  · field_simp

/-- **`ζ(s) → −1/2` as `s → 0`** (complex, punctured): `ζ(0) = −1/2` as a removable value. -/
theorem tendsto_zetaFE_zero :
    Tendsto TDLean.FE.zetaFE (𝓝[≠] 0) (𝓝 (-(1 / 2))) := by
  have hc := differentiableAt_zetaReg_zero.continuousAt.tendsto
  rw [zetaReg_zero] at hc
  refine (hc.mono_left nhdsWithin_le_nhds).congr' ?_
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 1 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, h1] with s hs0 hs1
  exact (zetaFE_eq_zetaReg s hs0 hs1).symm

/-- `ζ(0) = −1/2` as a two-sided real limit of `zeta_ext`. -/
theorem zeta_ext_tendsto_zero : Tendsto zeta_ext (𝓝[≠] 0) (𝓝 (-(1 / 2))) := by
  have hmap : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx => by simpa using hx⟩
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_zetaFE_zero.comp hmap)
  have hre : (-(1 / 2) : ℂ).re = -(1 / 2) := by norm_num
  rw [hre] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, ← zeta_ext_eq_zetaFE, Complex.ofReal_re]

/-! ## The Rocq theorem -/

/-- The hypothesis of `zeta_zero` holds: `Γ(a_k/2 + 1) → 1` whenever `a_k → 0`. -/
theorem Gam_tendsto_one (a : ℕ → ℝ) (Hcv : Tendsto a atTop (𝓝 0))
    (Hp : ∀ k, 0 < a k / 2 + 1) : Tendsto (fun k => Gam (a k / 2 + 1)) atTop (𝓝 1) := by
  have hc : ContinuousAt Real.Gamma (0 / 2 + 1) :=
    (Real.differentiableAt_Gamma (s := 0 / 2 + 1) fun m => by
      norm_num; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt
  have h := hc.tendsto.comp ((Hcv.div_const 2).add_const 1)
  simp only [zero_div, zero_add, Real.Gamma_one] at h
  exact h.congr fun k => (Gam_eq_Gamma _ (Hp k)).symm

/-- `zeta_ext(a_k) → −1/2` for every sequence `a_k → 0` with `a_k ≠ 0`. -/
theorem zeta_zero_uncond (a : ℕ → ℝ) (Ha : ∀ k, a k ≠ 0) (Hcv : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => zeta_ext (a k)) atTop (𝓝 (-(1 / 2))) :=
  zeta_ext_tendsto_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨Hcv, Eventually.of_forall fun k => Ha k⟩)

/-- ORACLE: spectral-theory/ZetaZero.v : zeta_zero.
`zeta_ext(a_k) → −1/2` for `a_k ∈ (0,1)`, `a_k → 0`, **given** `Γ(a_k/2 + 1) → 1` (that
hypothesis is `Gam_tendsto_one`; unconditional form `zeta_zero_uncond`). -/
theorem zeta_zero (a : ℕ → ℝ) (Ha0 : ∀ k, 0 < a k) (_Ha1 : ∀ k, a k < 1)
    (Hcv : Tendsto a atTop (𝓝 0)) (_Hp : ∀ k, 0 < a k / 2 + 1)
    (_HGlim : Tendsto (fun k => Gam (a k / 2 + 1)) atTop (𝓝 1)) :
    Tendsto (fun k => zeta_ext (a k)) atTop (𝓝 (-(1 / 2))) :=
  zeta_zero_uncond a (fun k => (Ha0 k).ne') Hcv

/-- **Finding.** The point value `zeta_ext 0 = 0` is a division convention, not `ζ(0)`:
`zeta_ext` is not continuous at `0`. -/
theorem zeta_ext_not_continuousAt_zero : ¬ ContinuousAt zeta_ext 0 := by
  intro hc
  have h := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) zeta_ext_tendsto_zero
  rw [ZetaTrivialZeros.zeta_ext_zero_convention] at h
  norm_num at h

/-- Likewise `TDLean.FE.zetaFE 0 = 0` is the convention (`Γ(0) = 0`), not `ζ(0) = −1/2`. -/
theorem zetaFE_zero_convention : TDLean.FE.zetaFE 0 = 0 := by
  simp [TDLean.FE.zetaFE]

end TDLean.Spectral.ZetaZero
