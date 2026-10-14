/-
  TDLean.Spectral.CPolarDir

  ORACLE: spectral-theory/CPolarDir.v

  What is proved. `PosDir φ c :≡ ∃ r > 0, c = exp(iφ) · r` ("`c` points in direction `φ`").
  It holds for `1` at `0`, is closed under products (angles add) and inverses (angle
  negates), forces `c = exp(iφ)‖c‖`, `‖c‖ > 0`, `c ≠ 0`, `c/‖c‖ = exp(iφ)`; `x + iy` with
  `x > 0` points in direction `arctan (y/x)`; `exp w` in direction `Im w`; and the relation
  passes to limits: `u n → l ≠ 0`, `p n → φ`, `PosDir (p n) (u n)` give `PosDir φ l`. Also
  `Re (c d) = ‖c‖ (cos φ Re d − sin φ Im d)` and three helper facts (reverse triangle
  inequality, `‖u n‖ → ‖l‖`, extensionality of `Un_cv`).

  Transcription. Coq's `C` is `ℂ`, `Cexp φ = exp (φ * I)` (`EulerFormula.Cexp_eq`),
  `Cexpf = exp`, `Cmod = ‖·‖`, `Cinv = ⁻¹`, `CUn_cv`/`Un_cv` are `Tendsto … atTop (𝓝 _)`
  (`CSeries.CUn_cv_iff`, `CoqReals.Un_cv_iff`). Coq's `atan` (Stdlib `Ratan`) is the
  inverse of `tan` on `(-π/2, π/2)`; it is stated here with `Real.arctan`, which is the same
  function (both are the unique such inverse; only `tan_atan` and `atan_bound` are used).

  mathlib identification. `PosDir φ c ↔ c ≠ 0 ∧ (φ : Real.Angle) = arg c` (`PosDir_iff_arg`):
  the Coq predicate is exactly "`φ` is an argument of `c` mod `2π`", i.e. mathlib's
  `Complex.arg` read in `Real.Angle`. `Cmod_rev` is `abs_norm_sub_norm_le`, `CUn_cv_Cmod`
  is `Tendsto.norm`, `Un_cv_ext'` is `Tendsto.congr`.

  Findings. All correct as stated. `Cinv_RtoC`'s hypothesis `r ≠ 0` is unnecessary
  (`(r : ℂ)⁻¹ = (r⁻¹ : ℝ)` holds at `0` too, `Cinv_RtoC'`). No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CexpFull
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace TDLean.Spectral.CPolarDir

open Complex Filter Topology

/-- ORACLE: spectral-theory/CPolarDir.v : PosDir. `c` is a positive multiple of `exp(iφ)`. -/
def PosDir (φ : ℝ) (c : ℂ) : Prop := ∃ r : ℝ, 0 < r ∧ c = exp (φ * I) * r

/-- ORACLE: spectral-theory/CPolarDir.v : Cmod_Cexp. -/
theorem Cmod_Cexp (φ : ℝ) : ‖exp (φ * I)‖ = 1 := norm_exp_ofReal_mul_I φ

/-- ORACLE: spectral-theory/CPolarDir.v : PosDir_C1. -/
theorem PosDir_C1 : PosDir 0 1 := ⟨1, one_pos, by simp⟩

/-- ORACLE: spectral-theory/CPolarDir.v : PosDir_mul. -/
theorem PosDir_mul {a b : ℝ} {c d : ℂ} (hc : PosDir a c) (hd : PosDir b d) :
    PosDir (a + b) (c * d) := by
  obtain ⟨r, hr, rfl⟩ := hc
  obtain ⟨s, hs, rfl⟩ := hd
  refine ⟨r * s, mul_pos hr hs, ?_⟩
  push_cast; rw [add_mul, exp_add]; ring

theorem norm_of_PosDir {φ : ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hc : c = exp (φ * I) * r) :
    ‖c‖ = r := by
  rw [hc, norm_mul, Cmod_Cexp, norm_real, Real.norm_eq_abs, abs_of_pos hr, one_mul]

/-- ORACLE: spectral-theory/CPolarDir.v : PosDir_mod. -/
theorem PosDir_mod {φ : ℝ} {c : ℂ} (h : PosDir φ c) : c = exp (φ * I) * (‖c‖ : ℂ) := by
  obtain ⟨r, hr, hc⟩ := h
  rw [norm_of_PosDir hr hc]; exact hc

/-- ORACLE: spectral-theory/CPolarDir.v : PosDir_mod_pos. -/
theorem PosDir_mod_pos {φ : ℝ} {c : ℂ} (h : PosDir φ c) : 0 < ‖c‖ := by
  obtain ⟨r, hr, hc⟩ := h
  rw [norm_of_PosDir hr hc]; exact hr

/-- ORACLE: spectral-theory/CPolarDir.v : PosDir_ne0. -/
theorem PosDir_ne0 {φ : ℝ} {c : ℂ} (h : PosDir φ c) : c ≠ 0 :=
  norm_pos_iff.mp (PosDir_mod_pos h)

/-- ORACLE: spectral-theory/CPolarDir.v : RtoC_ne0'. -/
theorem RtoC_ne0' (r : ℝ) (hr : r ≠ 0) : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr

/-- ORACLE: spectral-theory/CPolarDir.v : Cinv_RtoC. -/
theorem Cinv_RtoC (r : ℝ) (_hr : r ≠ 0) : (r : ℂ)⁻¹ = ((r⁻¹ : ℝ) : ℂ) := (ofReal_inv r).symm

/-- `Cinv_RtoC` without its hypothesis. -/
theorem Cinv_RtoC' (r : ℝ) : (r : ℂ)⁻¹ = ((r⁻¹ : ℝ) : ℂ) := (ofReal_inv r).symm

/-- ORACLE: spectral-theory/CPolarDir.v : PosDir_inv. -/
theorem PosDir_inv {φ : ℝ} {c : ℂ} (h : PosDir φ c) : PosDir (-φ) c⁻¹ := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
  rw [mul_inv, ← exp_neg, ofReal_inv]; push_cast; ring_nf

/-- ORACLE: spectral-theory/CPolarDir.v : PosDir_unit. -/
theorem PosDir_unit {φ : ℝ} {c : ℂ} (h : PosDir φ c) : (‖c‖ : ℂ)⁻¹ * c = exp (φ * I) := by
  obtain ⟨r, hr, hc⟩ := h
  rw [norm_of_PosDir hr hc, hc]
  have : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  field_simp

/-- ORACLE: spectral-theory/CPolarDir.v : dir_atan.
    `x + iy` with `x > 0` points in direction `arctan (y/x)`. -/
theorem dir_atan (x y : ℝ) (hx : 0 < x) : PosDir (Real.arctan (y / x)) ⟨x, y⟩ := by
  have hc : 0 < Real.cos (Real.arctan (y / x)) := Real.cos_arctan_pos _
  have hs : Real.sin (Real.arctan (y / x)) = y / x * Real.cos (Real.arctan (y / x)) := by
    have ht := Real.tan_arctan (y / x)
    rw [Real.tan_eq_sin_div_cos] at ht
    calc Real.sin (Real.arctan (y / x))
        = Real.sin (Real.arctan (y / x)) / Real.cos (Real.arctan (y / x)) *
            Real.cos (Real.arctan (y / x)) := (div_mul_cancel₀ _ hc.ne').symm
      _ = _ := by rw [ht]
  generalize Real.arctan (y / x) = a at hc hs ⊢
  refine ⟨x / Real.cos a, div_pos hx hc, ?_⟩
  apply Complex.ext
  · simp only [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ofReal_re, ofReal_im]
    field_simp; ring
  · simp only [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ofReal_re, ofReal_im, hs]
    field_simp; ring

/-- ORACLE: spectral-theory/CPolarDir.v : dir_Cexpf. `exp w` points in direction `Im w`. -/
theorem dir_Cexpf (w : ℂ) : PosDir w.im (exp w) := by
  refine ⟨Real.exp w.re, Real.exp_pos _, ?_⟩
  conv_lhs => rw [← re_add_im w]
  rw [exp_add, ofReal_exp]; ring

/-- ORACLE: spectral-theory/CPolarDir.v : Cmod_rev. -/
theorem Cmod_rev (a b : ℂ) : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b

/-- ORACLE: spectral-theory/CPolarDir.v : CUn_cv_Cmod. -/
theorem CUn_cv_Cmod {u : ℕ → ℂ} {l : ℂ} (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖l‖) := h.norm

/-- ORACLE: spectral-theory/CPolarDir.v : Un_cv_ext'. -/
theorem Un_cv_ext' {u v : ℕ → ℝ} {l : ℝ} (he : ∀ n, u n = v n)
    (hu : Tendsto u atTop (𝓝 l)) : Tendsto v atTop (𝓝 l) :=
  hu.congr he

/-- ORACLE: spectral-theory/CPolarDir.v : PosDir_lim. Directions pass to nonzero limits. -/
theorem PosDir_lim {u : ℕ → ℂ} {l : ℂ} {p : ℕ → ℝ} {φ : ℝ}
    (hu : Tendsto u atTop (𝓝 l)) (hp : Tendsto p atTop (𝓝 φ))
    (hd : ∀ n, PosDir (p n) (u n)) (hl : l ≠ 0) : PosDir φ l := by
  refine ⟨‖l‖, norm_pos_iff.2 hl, ?_⟩
  have he : Tendsto (fun n => exp ((p n : ℂ) * I)) atTop (𝓝 (exp (φ * I))) :=
    ((continuous_exp.comp ((continuous_ofReal).mul continuous_const)).tendsto φ).comp hp
  have h2 : Tendsto (fun n => exp ((p n : ℂ) * I) * (‖u n‖ : ℂ)) atTop
      (𝓝 (exp (φ * I) * (‖l‖ : ℂ))) :=
    he.mul (continuous_ofReal.continuousAt.tendsto.comp hu.norm)
  have h3 : (fun n => exp ((p n : ℂ) * I) * (‖u n‖ : ℂ)) = u :=
    funext fun n => (PosDir_mod (hd n)).symm
  rw [h3] at h2
  exact tendsto_nhds_unique hu h2

/-- ORACLE: spectral-theory/CPolarDir.v : PosDir_Re. -/
theorem PosDir_Re {φ : ℝ} {c : ℂ} (d : ℂ) (h : PosDir φ c) :
    (c * d).re = ‖c‖ * (Real.cos φ * d.re - Real.sin φ * d.im) := by
  conv_lhs => rw [PosDir_mod h]
  simp [mul_re, mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]; ring

/-- mathlib identification: `PosDir φ c` iff `c ≠ 0` and `φ ≡ arg c (mod 2π)`. -/
theorem PosDir_iff_arg (φ : ℝ) (c : ℂ) :
    PosDir φ c ↔ c ≠ 0 ∧ (φ : Real.Angle) = (arg c : Real.Angle) := by
  constructor
  · intro h
    refine ⟨PosDir_ne0 h, ?_⟩
    obtain ⟨r, hr, rfl⟩ := h
    rw [exp_mul_I, mul_comm, ← ofReal_cos, ← ofReal_sin]
    exact (arg_mul_cos_add_sin_mul_I_coe_angle hr φ).symm
  · rintro ⟨hc, hφ⟩
    refine ⟨‖c‖, norm_pos_iff.2 hc, ?_⟩
    have hcos : Real.cos φ = Real.cos (arg c) := by
      rw [← Real.Angle.cos_coe, hφ, Real.Angle.cos_coe]
    have hsin : Real.sin φ = Real.sin (arg c) := by
      rw [← Real.Angle.sin_coe, hφ, Real.Angle.sin_coe]
    have : exp (φ * I) = exp (arg c * I) := by
      rw [exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin,
        hcos, hsin]
    rw [this, mul_comm]; exact (norm_mul_exp_arg_mul_I c).symm

end TDLean.Spectral.CPolarDir
