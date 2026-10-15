/-
  TDLean.Spectral.GammaOne

  ORACLE: spectral-theory/GammaOne.v

  WHAT IS PROVED. All 10 Rocq results: `Γ(1) = ∫₀^∞ e^{−t} dt = 1`, evaluated directly on the
  two pieces of `GammaReal.Gam 1 = gnear 1 1 + gtail 1 1`:
  * the kernels collapse to `e^{−t}` (`gnk11`, `gtk11`; in fact `gnk 1 1 t = e^{−t}` for every
    `t`, since `t ^ (0 : ℝ) = 1`, `gnk11'`);
  * the antiderivative `−e^{−t}` (`dexp`) and the two finite integrals by FTC
    (`near_int_val`: `∫_a¹ = e^{−a} − e^{−1}`, `tail_int_val`: `∫₁^A = e^{−1} − e^{−A}`);
  * the boundary limits (`exp_neg_cv1`: `e_k → 0 ⇒ e^{−e_k} → 1`; `exp_neg_infty_cv0`:
    `A_k → ∞ ⇒ e^{−A_k} → 0`);
  * `gnear_1 : gnear 1 1 = 1 − e^{−1}`, `gtail_1 : gtail 1 1 = e^{−1}`, **`Gam_1 : Gam 1 = 1`**.

  TRANSCRIPTION. Rocq's `RiemannInt (Hf_near …)` / `RiemannInt (gtk_int …)` are interval
  integrals (`RiemannInt.RiemannInt_eq`, exact for every witness); `Un_cv` is `Tendsto`,
  `cv_infty` is `Tendsto · atTop atTop`. The proof arguments of `gnear`, `gtail`, `Gam` are
  dropped (`GammaReal`). `gnear_1` and `gtail_1` are proved here from the Lebesgue definitions
  (`gnear = ∫_{(0,1]}`, `gtail = ∫_{(1,∞)}`), via `intervalIntegral.integral_of_le` and
  `integral_Ioi_of_hasDerivAt_of_tendsto`, not by the Rocq sequence argument; `gnear_1_spec`
  also checks the Rocq route (the improper limit `lim_{ε→0⁺} ∫_ε¹` is `1 − e^{−1}`).

  MATHLIB IDENTIFICATIONS. `Gam_1_eq_Gamma_one`: `Gam 1 = Real.Gamma 1` (both `1`; the first is
  proved without mathlib's `Γ`, so this re-derives `Real.Gamma_one` through
  `GammaReal.Gam_eq_Gamma`); `gtail_1` is `integral_exp_neg_Ioi 1`.

  FINDINGS. All true as stated; none vacuous. The hypotheses `0 < x` of `gnk11` and the proof
  arguments `H, Hc : 0 < 1` are unnecessary. `exp_neg_infty_cv0` does not need `1 ≤ A k`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaReal
import TDLean.Spectral.ImproperCv0
import TDLean.Spectral.ImproperCv1
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.GammaFunction
import TDLean.Spectral.MellinElem
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace TDLean.Spectral.GammaOne

open Real Filter Topology MeasureTheory Set Interval
open TDLean.Spectral.GammaReal (gnk gtk gnear gtail mellin Gam gnear_spec)
open TDLean.Spectral.MellinElem (clamp_id)

/-! ## The kernels collapse to `e^{−t}` -/

/-- `gnk 1 1 t = e^{−t}` for every `t` (`t ^ (0 : ℝ) = 1`, also at `t = 0`). -/
theorem gnk11' (x : ℝ) : gnk 1 1 x = exp (-x) := by
  simp [gnk]

/-- ORACLE: spectral-theory/GammaOne.v : gnk11. (The hypothesis `0 < x` is not needed.) -/
theorem gnk11 (x : ℝ) (_hx : 0 < x) : gnk 1 1 x = exp (-x) := gnk11' x

/-- ORACLE: spectral-theory/GammaOne.v : gtk11. -/
theorem gtk11 (u : ℝ) (hu : 1 ≤ u) : gtk 1 1 u = exp (-u) := by
  simp [gtk, clamp_id u hu]

/-! ## The antiderivative -/

/-- ORACLE: spectral-theory/GammaOne.v : dexp. `d/dt (−e^{−t}) = e^{−t}`. -/
theorem dexp (x : ℝ) : HasDerivAt (fun t => -exp (-t)) (exp (-x)) x := by
  simpa using (GammaFunction.exp_neg_deriv x).neg

/-! ## The finite integrals via FTC -/

/-- ORACLE: spectral-theory/GammaOne.v : near_int_val. `∫_a¹ e^{−t} dt = e^{−a} − e^{−1}`. -/
theorem near_int_val (a : ℝ) (_ha : 0 < a) (_ha1 : a ≤ 1) :
    ∫ t in a..1, gnk 1 1 t = exp (-a) - exp (-1) := by
  simp only [gnk11']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dexp x)
    ((continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
  ring

/-- ORACLE: spectral-theory/GammaOne.v : tail_int_val. `∫₁^A e^{−t} dt = e^{−1} − e^{−A}`. -/
theorem tail_int_val (A : ℝ) (HA : 1 ≤ A) :
    ∫ t in (1 : ℝ)..A, gtk 1 1 t = exp (-1) - exp (-A) := by
  have hc : ∫ t in (1 : ℝ)..A, gtk 1 1 t = ∫ t in (1 : ℝ)..A, exp (-t) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le HA] at hx
    exact gtk11 x hx.1
  rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dexp x)
    ((continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
  ring

/-! ## Boundary limits -/

/-- ORACLE: spectral-theory/GammaOne.v : exp_neg_cv1. -/
theorem exp_neg_cv1 (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun k => exp (-e k)) atTop (𝓝 1) := by
  have h := he.neg
  rw [neg_zero] at h
  simpa using (continuous_exp.tendsto 0).comp h

/-- ORACLE: spectral-theory/GammaOne.v : exp_neg_infty_cv0.
(The hypothesis `1 ≤ A k` is not needed.) -/
theorem exp_neg_infty_cv0 (A : ℕ → ℝ) (_hA : ∀ k, 1 ≤ A k) (hinf : Tendsto A atTop atTop) :
    Tendsto (fun k => exp (-A k)) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp hinf

/-! ## The two pieces and `Γ(1) = 1` -/

/-- ORACLE: spectral-theory/GammaOne.v : gnear_1. `∫₀¹ e^{−t} dt = 1 − e^{−1}`. -/
theorem gnear_1 : gnear 1 1 = 1 - exp (-1) := by
  rw [gnear, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [gnk11']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dexp x)
    ((continuous_exp.comp continuous_neg).intervalIntegrable _ _)]
  simp; ring

/-- The Rocq route: the improper limit `lim_{ε→0⁺} ∫_ε¹ e^{−t}` is `1 − e^{−1}` (the value
of `gnear 1 1`, consistently with `gnear_spec`). -/
theorem gnear_1_spec : TDLean.Spectral.ImproperCv0.ImproperCv0 (gnk 1 1) (1 - exp (-1)) := by
  rw [← gnear_1]; exact gnear_spec 1 1 one_pos zero_le_one

/-- ORACLE: spectral-theory/GammaOne.v : gtail_1. `∫₁^∞ e^{−t} dt = e^{−1}`. -/
theorem gtail_1 : gtail 1 1 = exp (-1) := by
  rw [GammaReal.gtail_eq]
  simp only [gnk11']
  exact integral_exp_neg_Ioi 1

/-- ORACLE: spectral-theory/GammaOne.v : Gam_1. **`Γ(1) = 1`** (proved without mathlib's `Γ`). -/
theorem Gam_1 : Gam 1 = 1 := by
  rw [Gam, mellin, gnear_1, gtail_1]; ring

/-- Identification: `Gam 1 = Real.Gamma 1` (both equal `1`). -/
theorem Gam_1_eq_Gamma_one : Gam 1 = Real.Gamma 1 := by
  rw [Gam_1, Real.Gamma_one]

/-- `Real.Gamma 1 = 1` re-derived through `Gam_1` and `GammaReal.Gam_eq_Gamma`. -/
theorem Gamma_one' : Real.Gamma 1 = 1 := by
  rw [← GammaReal.Gam_eq_Gamma 1 one_pos, Gam_1]

end TDLean.Spectral.GammaOne
