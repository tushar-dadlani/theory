/-
  TDLean.Spectral.GammaRecur

  ORACLE: spectral-theory/GammaRecur.v

  WHAT IS PROVED. All 6 Rocq results; the headline **`Gam_recur : Γ(s+1) = s · Γ(s)`** for
  `s > 0`, for the repository's `GammaReal.Gam`, together with the integration-by-parts
  ingredients of the Rocq proof:
  * `Gs_deriv`: `d/dt (−t^s e^{−t}) = t^s e^{−t} − s · t^{s−1} e^{−t}` (`t > 0`);
  * `gnk_Sp`, `gnk_id`: the integrands `gnk (s+1) 1 t = t^s e^{−t}`, `gnk s 1 t = t^{s−1} e^{−t}`;
  * `boundary_zero`: `ε_k^s e^{−ε_k} → 0` (`ε_k → 0⁺`, `s > 0`);
    `boundary_infty`: `A_k^s e^{−A_k} → 0` (`A_k → ∞`);
  * `ibp_finite`: the Rocq IBP identity on `[ε, A]`,
    `∫_ε^A t^s e^{−t} − s ∫_ε^A t^{s−1} e^{−t} = ε^s e^{−ε} − A^s e^{−A}`.

  TRANSCRIPTION. Rocq's `Rpower` is `rpow` on the positive reals where it is used
  (`CoqReals.Rpower_eq_rpow`); `Un_cv`/`cv_infty` are `Tendsto`; `derivable_pt_lim` is
  `HasDerivAt`. The proof arguments `Hs Hs1` of `Gam` are dropped (`GammaReal`).

  ROUTE. `Gam_recur` is proved through the identification `GammaReal.Gam_eq_Gamma`
  (`Gam a = Real.Gamma a`, `a > 0`) and mathlib's `Real.Gamma_add_one`, rather than by the
  Rocq limit of `ibp_finite` (whose ingredients are all ported above).

  MATHLIB IDENTIFICATIONS. `Gam_recur` is `Real.Gamma_add_one` restricted to `s > 0`;
  `boundary_infty` is `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` along a sequence.
  `Gam_nat`: `Gam (n+1) = n!` (with `GammaFunction.gam_integral_eq_Gamma`).

  FINDINGS. All true as stated; none vacuous. `gnk_Sp` holds for every `t` (Rocq's `0 < t` is
  unused); `boundary_infty` holds for every real `s` (no `0 < s`, no `1 ≤ A k`). The Rocq
  header's "first step toward continuing Γ to negative arguments" is commentary: nothing about
  `s ≤ 0` is proved (for `s ≤ 0` `Gam s` is a junk value of a divergent integral).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaReal
import TDLean.Spectral.MellinElem
import TDLean.Spectral.MellinTail
import TDLean.Spectral.ImproperCv0
import TDLean.Spectral.ImproperCv1
import TDLean.Spectral.RpowerZero
import TDLean.Spectral.ZetaContinuation
import TDLean.Spectral.GammaFunction
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.JacobiTheta
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace TDLean.Spectral.GammaRecur

open Real Filter Topology MeasureTheory Set Interval
open TDLean.Spectral.GammaReal (gnk Gam)

/-! ## The IBP antiderivative -/

/-- ORACLE: spectral-theory/GammaRecur.v : Gs_deriv.
`d/dt (−t^s e^{−t}) = t^s e^{−t} − s · (t^{s−1} e^{−t})` at `t > 0`. -/
theorem Gs_deriv (s t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => -(t ^ s * exp (-t)))
      (t ^ s * exp (-t) - s * (t ^ (s - 1) * exp (-t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ s) (s * t ^ (s - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h := (h1.mul (GammaFunction.exp_neg_deriv t)).neg
  convert h using 1; ring

/-- ORACLE: spectral-theory/GammaRecur.v : gnk_Sp. (Every `t`; Rocq's `0 < t` is unused.) -/
theorem gnk_Sp (s t : ℝ) : gnk (s + 1) 1 t = t ^ s * exp (-t) := by
  simp [gnk]

/-- ORACLE: spectral-theory/GammaRecur.v : gnk_id. -/
theorem gnk_id (s t : ℝ) : gnk s 1 t = t ^ (s - 1) * exp (-t) := by
  simp [gnk]

/-! ## The boundary terms vanish -/

/-- ORACLE: spectral-theory/GammaRecur.v : boundary_zero. -/
theorem boundary_zero (s : ℝ) (hs : 0 < s) (e : ℕ → ℝ) (_he : ∀ k, 0 < e k)
    (hcv : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun k => e k ^ s * exp (-e k)) atTop (𝓝 0) := by
  have h1 := RpowerZero.rpow_tendsto_zero_of_nonneg hs hcv
  have h2 : Tendsto (fun k => exp (-e k)) atTop (𝓝 1) := by
    have h := hcv.neg
    rw [neg_zero] at h
    simpa using (continuous_exp.tendsto 0).comp h
  simpa using h1.mul h2

/-- ORACLE: spectral-theory/GammaRecur.v : boundary_infty.
(Holds for every real `s`, and without `1 ≤ A k`.) -/
theorem boundary_infty (s : ℝ) (_hs : 0 < s) (A : ℕ → ℝ) (_hA : ∀ k, 1 ≤ A k)
    (hinf : Tendsto A atTop atTop) :
    Tendsto (fun k => A k ^ s * exp (-A k)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 one_pos).comp hinf
  simpa [Function.comp_def] using h

/-! ## The finite IBP identity -/

/-- The Rocq `Hibp` step: on `[ε, A] ⊂ (0, ∞)`,
`∫_ε^A gnk (s+1) 1 − s ∫_ε^A gnk s 1 = ε^s e^{−ε} − A^s e^{−A}`. -/
theorem ibp_finite (s e A : ℝ) (he : 0 < e) (heA : e ≤ A) :
    (∫ t in e..A, gnk (s + 1) 1 t) - s * ∫ t in e..A, gnk s 1 t =
      e ^ s * exp (-e) - A ^ s * exp (-A) := by
  have h1 := GammaReal.Hf_near (s + 1) 1 e A he heA
  have h2 := GammaReal.Hf_near s 1 e A he heA
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 (h2.const_mul s)]
  have hd : ∀ x ∈ [[e, A]], HasDerivAt (fun t : ℝ => -(t ^ s * exp (-t)))
      (gnk (s + 1) 1 x - s * gnk s 1 x) x := by
    intro x hx
    rw [uIcc_of_le heA] at hx
    rw [gnk_Sp, gnk_id]
    exact Gs_deriv s x (he.trans_le hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h1.sub (h2.const_mul s))]
  ring

/-! ## The recurrence -/

/-- ORACLE: spectral-theory/GammaRecur.v : Gam_recur. **`Γ(s+1) = s · Γ(s)`** for `s > 0`. -/
theorem Gam_recur (s : ℝ) (hs : 0 < s) : Gam (s + 1) = s * Gam s := by
  rw [GammaReal.Gam_eq_Gamma (s + 1) (by linarith), GammaReal.Gam_eq_Gamma s hs,
    Real.Gamma_add_one hs.ne']

/-- `Gam (n + 1) = n!`. -/
theorem Gam_nat (n : ℕ) : Gam (n + 1) = n.factorial := by
  rw [GammaReal.Gam_eq_Gamma _ (by positivity), ← GammaFunction.gam_integral_eq_Gamma,
    GammaFunction.integral_Ioi_gam]

end TDLean.Spectral.GammaRecur
