/-
  TDLean.Spectral.ChebyshevPoly

  ORACLE: spectral-theory/ChebyshevPoly.v

  What the Rocq file proves. Chebyshev polynomials of the first kind as real functions,
  `Tcheb 0 = 1`, `Tcheb 1 = x`, `Tcheb (n+2) = 2x·Tcheb (n+1) − Tcheb n`; the recurrence
  (`Tcheb_rec`), `T₂`, `T₃` (`Tcheb_2`, `Tcheb_3`), the cosine recurrence (`cos_rec`),
  `T_n(cos t) = cos(n t)` (`Tcheb_cos`), `T_n(cos t) = Re((e^{it})^n)` (`Tcheb_Re`),
  `T_n(1) = 1`, `T_n(−1) = cos(nπ)`, `cos((2k+1)π/2) = 0`, the roots
  `T_n(cos((2k+1)π/(2n))) = 0` for `n ≥ 1` (`Tcheb_root`), and the conjunction
  `chebyshev_poly`.

  Transcription. EulerFormula's `Cexp t` is `Complex.exp (t * I)` (`EulerFormula.Cexp_eq`),
  RootsOfUnity's `Cpow a n` is `a ^ n` (`RootsOfUnity.Cpow_eq`), `INR n` is `(n : ℝ)`.

  mathlib identification (new edge). `Tcheb n x = (Polynomial.Chebyshev.T ℝ n).eval x`
  (`Tcheb_eq_T`), so `Tcheb_cos` is mathlib's `Polynomial.Chebyshev.T_real_cos`, and
  `Tcheb_rec` is `T_add_two`. The cosine route of the Coq file is also given.

  Findings. All statements correct as stated. `Tcheb_root` gives the value at
  `cos((2k+1)π/2n)` for every `k : ℕ`; these points take only `n` distinct values
  (`k < n`), but neither file proves that they are distinct, so "the `n` roots of `T_n`"
  (the Coq comment) is not a proved count. `Tcheb_at_m1` is also given in the closed
  form `(−1)^n` (`Tcheb_at_m1'`). No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.EulerFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

namespace TDLean.Spectral.ChebyshevPoly

open Real

/-- ORACLE: spectral-theory/ChebyshevPoly.v : Tcheb.
    The Chebyshev polynomial `T_n` as a real function, by the three-term recurrence. -/
def Tcheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * Tcheb (n + 1) x - Tcheb n x

/-- ORACLE: spectral-theory/ChebyshevPoly.v : Tcheb_rec. -/
theorem Tcheb_rec (n : ℕ) (x : ℝ) : Tcheb (n + 2) x = 2 * x * Tcheb (n + 1) x - Tcheb n x :=
  rfl

/-- Bridge: `Tcheb n` is evaluation of mathlib's `Polynomial.Chebyshev.T ℝ n`. -/
theorem Tcheb_eq_T (n : ℕ) (x : ℝ) : Tcheb n x = (Polynomial.Chebyshev.T ℝ n).eval x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [Tcheb]
    | 1 => simp [Tcheb]
    | n + 2 =>
      rw [Tcheb_rec, ih (n + 1) (by omega), ih n (by omega)]
      have := Polynomial.Chebyshev.T_add_two ℝ (n : ℤ)
      push_cast
      rw [this]; simp

/-- ORACLE: spectral-theory/ChebyshevPoly.v : Tcheb_2. -/
theorem Tcheb_2 (x : ℝ) : Tcheb 2 x = 2 * x * x - 1 := by simp [Tcheb]

/-- ORACLE: spectral-theory/ChebyshevPoly.v : Tcheb_3. -/
theorem Tcheb_3 (x : ℝ) : Tcheb 3 x = 4 * (x * x * x) - 3 * x := by simp [Tcheb]; ring

/-- ORACLE: spectral-theory/ChebyshevPoly.v : cos_rec. -/
theorem cos_rec (n : ℕ) (t : ℝ) :
    cos (((n + 2 : ℕ) : ℝ) * t) = 2 * cos t * cos (((n + 1 : ℕ) : ℝ) * t) - cos (n * t) := by
  have h1 : ((n + 2 : ℕ) : ℝ) * t = ((n + 1 : ℕ) : ℝ) * t + t := by push_cast; ring
  have h2 : (n : ℝ) * t = ((n + 1 : ℕ) : ℝ) * t - t := by push_cast; ring
  rw [h1, h2, cos_add, cos_sub]; ring

/-- ORACLE: spectral-theory/ChebyshevPoly.v : Tcheb_cos.
    `T_n(cos t) = cos(n t)` (mathlib `Polynomial.Chebyshev.T_real_cos` via `Tcheb_eq_T`). -/
theorem Tcheb_cos (n : ℕ) (t : ℝ) : Tcheb n (cos t) = cos (n * t) := by
  rw [Tcheb_eq_T, Polynomial.Chebyshev.T_real_cos]; norm_cast

/-- The Coq proof route: the polynomial recurrence mirrors `cos_rec`. -/
theorem Tcheb_cos_via_rec (n : ℕ) (t : ℝ) : Tcheb n (cos t) = cos (n * t) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [Tcheb]
    | 1 => simp [Tcheb]
    | n + 2 =>
      rw [Tcheb_rec, ih (n + 1) (by omega), ih n (by omega), cos_rec]

/-- ORACLE: spectral-theory/ChebyshevPoly.v : Tcheb_Re.
    `T_n(cos t) = Re((e^{it})^n)` (de Moivre). -/
theorem Tcheb_Re (n : ℕ) (t : ℝ) :
    Tcheb n (cos t) = (Complex.exp (t * Complex.I) ^ n).re := by
  rw [Tcheb_cos, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- ORACLE: spectral-theory/ChebyshevPoly.v : Tcheb_at_1. -/
theorem Tcheb_at_1 (n : ℕ) : Tcheb n 1 = 1 := by
  simpa using Tcheb_cos n 0

/-- ORACLE: spectral-theory/ChebyshevPoly.v : Tcheb_at_m1. -/
theorem Tcheb_at_m1 (n : ℕ) : Tcheb n (-1) = cos (n * π) := by
  simpa using Tcheb_cos n π

/-- Closed form: `T_n(−1) = (−1)^n`. -/
theorem Tcheb_at_m1' (n : ℕ) : Tcheb n (-1) = (-1) ^ n := by
  rw [Tcheb_at_m1, cos_nat_mul_pi]

/-- ORACLE: spectral-theory/ChebyshevPoly.v : cos_odd_pihalf. -/
theorem cos_odd_pihalf (k : ℕ) : cos ((2 * k + 1) * (π / 2)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (2 * ((k + 1 : ℕ) : ℝ) + 1) * (π / 2) = (2 * k + 1) * (π / 2) + π by
      push_cast; ring, cos_add_pi, ih, neg_zero]

/-- ORACLE: spectral-theory/ChebyshevPoly.v : Tcheb_root.
    `T_n(cos((2k+1)π/(2n))) = 0` for `n ≥ 1` and every `k : ℕ`. -/
theorem Tcheb_root (n k : ℕ) (hn : 1 ≤ n) :
    Tcheb n (cos ((2 * k + 1) * (π / (2 * n)))) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Tcheb_cos, show (n : ℝ) * ((2 * k + 1) * (π / (2 * n))) = (2 * k + 1) * (π / 2) by
    field_simp]
  exact cos_odd_pihalf k

/-- ORACLE: spectral-theory/ChebyshevPoly.v : chebyshev_poly.
    Conjunction of `Tcheb_rec`, `Tcheb_cos`, `Tcheb_Re`, `Tcheb_at_1`, `Tcheb_root`. -/
theorem chebyshev_poly :
    (∀ n x, Tcheb (n + 2) x = 2 * x * Tcheb (n + 1) x - Tcheb n x) ∧
    (∀ (n : ℕ) t, Tcheb n (cos t) = cos (n * t)) ∧
    (∀ (n : ℕ) (t : ℝ), Tcheb n (cos t) = (Complex.exp (t * Complex.I) ^ n).re) ∧
    (∀ n, Tcheb n 1 = 1) ∧
    (∀ n k : ℕ, 1 ≤ n → Tcheb n (cos ((2 * k + 1) * (π / (2 * n)))) = 0) :=
  ⟨Tcheb_rec, Tcheb_cos, Tcheb_Re, Tcheb_at_1, Tcheb_root⟩

end TDLean.Spectral.ChebyshevPoly
