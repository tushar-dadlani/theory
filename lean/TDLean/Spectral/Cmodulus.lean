/-
  TDLean.Spectral.Cmodulus

  ORACLE: spectral-theory/Cmodulus.v

  What the Rocq file proves. `Cmod c := sqrt (Cnorm2 c)` on the transcribed field `C`, and
  the metric groundwork: `Cmod_nonneg`, `Cmod_sqr` (`Cmod² = Cnorm2`), `Cnorm2_mul`,
  `Cmod_mul`, `Cmod_RtoC` (`= |r|`), `Cmod0` (`Cmod c = 0 ↔ c = 0`), the Cauchy–Schwarz
  bound `Re a Re b + Im a Im b ≤ Cmod a Cmod b`, the triangle inequality, and invariance
  under conjugation and negation.

  mathlib identification. `Cmod c = ‖toComplex c‖` (`Cmod_eq_norm`, exact, by
  `Complex.norm_def : ‖z‖ = √(normSq z)` and `Cnorm2_eq_normSq`). Every Coq lemma is then
  restated over `ℂ` with `‖·‖`, and is a one-line mathlib fact; `Cnorm2` is
  `Complex.normSq`.

  Findings. None: the file is a faithful and correct construction of `|·|`. The
  Cauchy–Schwarz line is `re (a * conj b) ≤ ‖a * conj b‖`.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.ComplexField
import Mathlib.Analysis.Complex.Basic

namespace TDLean.Spectral.Cmodulus

open TDLean.Spectral.ComplexField Complex

/-- ORACLE: spectral-theory/Cmodulus.v : Cmod. Transcribed over the record `C`. -/
noncomputable def Cmod (c : C) : ℝ := Real.sqrt (Cnorm2 c)

/-- Bridge: `Cmod` is mathlib's norm on `ℂ`. Exact. -/
theorem Cmod_eq_norm (c : C) : Cmod c = ‖toComplex c‖ := by
  rw [Cmod, Complex.norm_def, Cnorm2_eq_normSq]

/-- ORACLE: spectral-theory/Cmodulus.v : Cmod_nonneg. -/
theorem Cmod_nonneg (c : ℂ) : 0 ≤ ‖c‖ := norm_nonneg c

/-- ORACLE: spectral-theory/Cmodulus.v : Cmod_sqr. (`Rsqr x = x * x`; `Cnorm2 = normSq`.) -/
theorem Cmod_sqr (c : ℂ) : ‖c‖ * ‖c‖ = normSq c := by
  rw [← sq, Complex.sq_norm]

/-- ORACLE: spectral-theory/Cmodulus.v : Cnorm2_mul. -/
theorem Cnorm2_mul (a b : ℂ) : normSq (a * b) = normSq a * normSq b := normSq_mul a b

/-- ORACLE: spectral-theory/Cmodulus.v : Cmod_mul. -/
theorem Cmod_mul (a b : ℂ) : ‖a * b‖ = ‖a‖ * ‖b‖ := norm_mul a b

/-- ORACLE: spectral-theory/Cmodulus.v : Cmod_RtoC. -/
theorem Cmod_RtoC (r : ℝ) : ‖(r : ℂ)‖ = |r| := Complex.norm_real r

/-- ORACLE: spectral-theory/Cmodulus.v : Cmod0. -/
theorem Cmod0 (c : ℂ) : ‖c‖ = 0 ↔ c = 0 := norm_eq_zero

/-- ORACLE: spectral-theory/Cmodulus.v : Cmod_CauchySchwarz. -/
theorem Cmod_CauchySchwarz (a b : ℂ) : a.re * b.re + a.im * b.im ≤ ‖a‖ * ‖b‖ := by
  have h := Complex.re_le_norm (a * (starRingEnd ℂ) b)
  simp only [mul_re, conj_re, conj_im, norm_mul, norm_conj] at h
  linarith

/-- ORACLE: spectral-theory/Cmodulus.v : Cmod_triangle. -/
theorem Cmod_triangle (a b : ℂ) : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b

/-- ORACLE: spectral-theory/Cmodulus.v : Cmod_conj. -/
theorem Cmod_conj (a : ℂ) : ‖(starRingEnd ℂ) a‖ = ‖a‖ := Complex.norm_conj a

/-- ORACLE: spectral-theory/Cmodulus.v : Cmod_opp. -/
theorem Cmod_opp (a : ℂ) : ‖-a‖ = ‖a‖ := norm_neg a

/-- The transcribed `Cmod` satisfies the Coq triangle inequality literally (sanity check of
    the bridge on the Coq objects). -/
theorem Cmod_triangle_C (a b : C) : Cmod (Cadd a b) ≤ Cmod a + Cmod b := by
  simp only [Cmod_eq_norm, toComplex_Cadd]; exact norm_add_le _ _

end TDLean.Spectral.Cmodulus
