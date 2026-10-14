/-
  TDLean.Spectral.EulerFormula

  ORACLE: spectral-theory/EulerFormula.v

  What the Rocq file proves. `Cexp t := mkC (cos t) (sin t)` is a group homomorphism
  `(ℝ, +) → (C*, ·)` onto the unit circle: `Cexp 0 = 1`, `Cexp (a+b) = Cexp a · Cexp b`,
  `Cexp (-t) = conj (Cexp t)`, `Cnorm2 (Cexp t) = 1`, `Cexp t ≠ 0`, inverse = conjugate =
  `Cexp (-t)`, de Moivre `(Cexp t)ⁿ = Cexp (n t)`, `Cexp (2π) = 1`, and
  `w N = Cexp (2π / N)` (RootsOfUnity); bundled as `euler_circle_group`.

  mathlib identification. `Cexp t = Complex.exp (t * I)` (`Cexp_eq`, exact; this is
  `Circle.exp t` coerced to `ℂ`). Results are stated with `exp (t * I)`; `Cnorm2` is
  `normSq`, `Cconj` is `conj`, `Cinv` is `⁻¹`, `Cpow` is `^`.

  Findings. None. `Cexp` is only the unit-circle map; the full exponential is
  `CexpFull.Cexpf`.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.RootsOfUnity
import Mathlib.Analysis.Complex.Trigonometric

namespace TDLean.Spectral.EulerFormula

open Complex TDLean.Spectral.RootsOfUnity

/-- ORACLE: spectral-theory/EulerFormula.v : Cexp. Transcribed over `ℂ`. -/
noncomputable def Cexp (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩

/-- Bridge: `Cexp t = exp (t i)`. Exact. -/
theorem Cexp_eq (t : ℝ) : Cexp t = exp (t * I) := mk_cos_sin t

/-- ORACLE: spectral-theory/EulerFormula.v : Cexp_0. -/
theorem Cexp_0 : exp (((0 : ℝ) : ℂ) * I) = 1 := by simp

/-- ORACLE: spectral-theory/EulerFormula.v : Cexp_add. -/
theorem Cexp_add (a b : ℝ) : exp (((a + b : ℝ) : ℂ) * I) = exp (a * I) * exp (b * I) := by
  rw [← exp_add]; push_cast; ring_nf

/-- ORACLE: spectral-theory/EulerFormula.v : Cexp_neg. -/
theorem Cexp_neg (t : ℝ) : exp (((-t : ℝ) : ℂ) * I) = (starRingEnd ℂ) (exp (t * I)) := by
  rw [← exp_conj]; congr 1; simp

/-- ORACLE: spectral-theory/EulerFormula.v : Cnorm2_Cexp. -/
theorem Cnorm2_Cexp (t : ℝ) : normSq (exp (t * I)) = 1 := by
  rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]

/-- ORACLE: spectral-theory/EulerFormula.v : Cexp_neq_0. -/
theorem Cexp_neq_0 (t : ℝ) : exp (t * I) ≠ 0 := exp_ne_zero _

/-- ORACLE: spectral-theory/EulerFormula.v : Cexp_mul_neg. -/
theorem Cexp_mul_neg (t : ℝ) : exp (t * I) * exp (((-t : ℝ) : ℂ) * I) = 1 := by
  rw [← exp_add]; push_cast; ring_nf; exact exp_zero

/-- ORACLE: spectral-theory/EulerFormula.v : Cinv_Cexp. -/
theorem Cinv_Cexp (t : ℝ) : (exp (t * I))⁻¹ = exp (((-t : ℝ) : ℂ) * I) := by
  rw [← exp_neg]; congr 1; push_cast; ring

/-- ORACLE: spectral-theory/EulerFormula.v : Cconj_Cexp_is_inv. -/
theorem Cconj_Cexp_is_inv (t : ℝ) : (starRingEnd ℂ) (exp (t * I)) = (exp (t * I))⁻¹ := by
  rw [← Cexp_neg, Cinv_Cexp]

/-- ORACLE: spectral-theory/EulerFormula.v : Cpow_Cexp. -/
theorem Cpow_Cexp (t : ℝ) (n : ℕ) : exp (t * I) ^ n = exp (((n * t : ℝ) : ℂ) * I) := by
  rw [← exp_nat_mul]; congr 1; push_cast; ring

/-- ORACLE: spectral-theory/EulerFormula.v : Cexp_2PI. -/
theorem Cexp_2PI : exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
  push_cast; exact exp_two_pi_mul_I

/-- ORACLE: spectral-theory/EulerFormula.v : w_is_Cexp. -/
theorem w_is_Cexp (N : ℕ) : w N = exp (((2 * Real.pi / N : ℝ) : ℂ) * I) := by
  rw [w, mk_cos_sin]

/-- ORACLE: spectral-theory/EulerFormula.v : w_pow_N_via_euler. -/
theorem w_pow_N_via_euler (N : ℕ) (hN : 0 < N) : w N ^ N = 1 := by
  rw [w_is_Cexp, Cpow_Cexp, ← Cexp_2PI]
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  congr 3; field_simp

/-- ORACLE: spectral-theory/EulerFormula.v : euler_circle_group. -/
theorem euler_circle_group :
    exp (((0 : ℝ) : ℂ) * I) = 1
    ∧ (∀ a b : ℝ, exp (((a + b : ℝ) : ℂ) * I) = exp (a * I) * exp (b * I))
    ∧ (∀ t : ℝ, normSq (exp (t * I)) = 1)
    ∧ (∀ t : ℝ, (exp (t * I))⁻¹ = exp (((-t : ℝ) : ℂ) * I))
    ∧ (∀ t : ℝ, (starRingEnd ℂ) (exp (t * I)) = (exp (t * I))⁻¹)
    ∧ (∀ (t : ℝ) (n : ℕ), exp (t * I) ^ n = exp (((n * t : ℝ) : ℂ) * I))
    ∧ exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1
    ∧ (∀ N : ℕ, w N = exp (((2 * Real.pi / N : ℝ) : ℂ) * I)) :=
  ⟨Cexp_0, Cexp_add, Cnorm2_Cexp, Cinv_Cexp, Cconj_Cexp_is_inv, Cpow_Cexp, Cexp_2PI,
    w_is_Cexp⟩

end TDLean.Spectral.EulerFormula
