/-
  TDLean.Spectral.RootsOfUnity

  ORACLE: spectral-theory/RootsOfUnity.v

  (Ported because `EulerFormula.v` requires it; not in the original list.)

  What the Rocq file proves. Over the transcribed field `C`: powers `Cpow a n` and finite
  sums `Csum f n = f 0 + … + f (n-1)`, de Moivre `(cos θ + i sin θ)ⁿ = cos nθ + i sin nθ`,
  the root of unity `w N = cos(2π/N) + i sin(2π/N)` with `(w N)^N = 1`, the geometric sum
  `(a-1) Σ_{k<N} aᵏ = a^N - 1`, and the DFT orthogonality
  `Σ_{k<N} ((w N)^j)^k = N` if `(w N)^j = 1` and `0` otherwise, together with primitivity
  `(w N)^j ≠ 1` for `0 < j < N` and the Kronecker-delta form for `j < N`.

  mathlib identification (all exact).
  * `Cpow a n = a ^ n` (`Cpow_eq`), `Csum f n = ∑ k ∈ range n, f k` (`Csum_eq`).
  * `w N = Complex.exp (2π i / N)` (`w_eq_exp`), for every `N`, including `N = 0` where both
    sides are `1` (Coq: `2π / 0 = 0` by `Rinv_0`; Lean: `x / 0 = 0`).
  * `Ceq_dec` is classical decidable equality (`Classical.dec`).
  Results are stated over `ℂ` with `^`, `∑` and `w N` (or `exp`).

  Findings. None; every statement is correct as stated. `dft_orthogonality` needs
  `0 < N` only for the `= 0` branch's use of `(w N)^N = 1`.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.ComplexField
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Field.GeomSum

namespace TDLean.Spectral.RootsOfUnity

open Complex Finset

/-! ## Transcriptions and bridges -/

/-- ORACLE: spectral-theory/RootsOfUnity.v : Cpow. Transcribed over `ℂ`. -/
def Cpow (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => a * Cpow a k

/-- ORACLE: spectral-theory/RootsOfUnity.v : Csum. Transcribed over `ℂ`. -/
def Csum (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => Csum f k + f k

/-- Bridge: `Cpow a n = a ^ n`. Exact. -/
theorem Cpow_eq (a : ℂ) (n : ℕ) : Cpow a n = a ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Cpow, ih, pow_succ, mul_comm]

/-- Bridge: `Csum f n = ∑ k ∈ range n, f k`. Exact. -/
theorem Csum_eq (f : ℕ → ℂ) (n : ℕ) : Csum f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Csum, ih, sum_range_succ]

/-- The point `mkC (cos t) (sin t)` is `exp (t i)`. -/
theorem mk_cos_sin (t : ℝ) : (⟨Real.cos t, Real.sin t⟩ : ℂ) = exp (t * I) :=
  Complex.ext (by rw [exp_ofReal_mul_I_re]) (by rw [exp_ofReal_mul_I_im])

/-- ORACLE: spectral-theory/RootsOfUnity.v : w. Transcribed over `ℂ`. -/
noncomputable def w (N : ℕ) : ℂ := ⟨Real.cos (2 * Real.pi / N), Real.sin (2 * Real.pi / N)⟩

/-- Bridge: `w N = exp (2πi/N)`. Exact, for every `N` (both sides are `1` at `N = 0`). -/
theorem w_eq_exp (N : ℕ) : w N = exp (2 * Real.pi * I / N) := by
  rw [w, mk_cos_sin]; congr 1; push_cast; ring

/-- ORACLE: spectral-theory/RootsOfUnity.v : Ceq_dec. Classical decidable equality. -/
noncomputable def Ceq_dec (a b : ℂ) : Decidable (a = b) := Classical.dec _

/-! ## The Coq results, over `ℂ` -/

/-- ORACLE: spectral-theory/RootsOfUnity.v : Cpow_add. -/
theorem Cpow_add (a : ℂ) (m n : ℕ) : a ^ (m + n) = a ^ m * a ^ n := pow_add a m n

/-- ORACLE: spectral-theory/RootsOfUnity.v : Cpow_mul. -/
theorem Cpow_mul (a : ℂ) (m n : ℕ) : a ^ (m * n) = (a ^ m) ^ n := pow_mul a m n

/-- ORACLE: spectral-theory/RootsOfUnity.v : Cpow_C1. -/
theorem Cpow_C1 (k : ℕ) : (1 : ℂ) ^ k = 1 := one_pow k

/-- ORACLE: spectral-theory/RootsOfUnity.v : Csum_ext. -/
theorem Csum_ext (f g : ℕ → ℂ) (N : ℕ) (h : ∀ k, f k = g k) :
    ∑ k ∈ range N, f k = ∑ k ∈ range N, g k := sum_congr rfl fun k _ => h k

/-- ORACLE: spectral-theory/RootsOfUnity.v : de_moivre. -/
theorem de_moivre (θ : ℝ) (n : ℕ) :
    (⟨Real.cos θ, Real.sin θ⟩ : ℂ) ^ n = ⟨Real.cos (n * θ), Real.sin (n * θ)⟩ := by
  rw [mk_cos_sin, mk_cos_sin, ← exp_nat_mul]; congr 1; push_cast; ring

/-- ORACLE: spectral-theory/RootsOfUnity.v : w_pow_N. -/
theorem w_pow_N (N : ℕ) (hN : 0 < N) : w N ^ N = 1 := by
  rw [w_eq_exp, ← exp_nat_mul]
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [show (N : ℂ) * (2 * Real.pi * I / N) = 2 * Real.pi * I by field_simp]
  exact exp_two_pi_mul_I

/-- ORACLE: spectral-theory/RootsOfUnity.v : geom_sum. -/
theorem geom_sum (a : ℂ) (N : ℕ) : (a - 1) * ∑ k ∈ range N, a ^ k = a ^ N - 1 := by
  rw [mul_comm]; exact geom_sum_mul a N

/-- ORACLE: spectral-theory/RootsOfUnity.v : geom_sum_value. -/
theorem geom_sum_value (a : ℂ) (N : ℕ) (ha : a ≠ 1) :
    ∑ k ∈ range N, a ^ k = (a ^ N - 1) / (a - 1) := geom_sum_eq ha N

/-- ORACLE: spectral-theory/RootsOfUnity.v : Csum_const_C1. -/
theorem Csum_const_C1 (N : ℕ) : ∑ _k ∈ range N, (1 : ℂ) = N := by simp

/-- ORACLE: spectral-theory/RootsOfUnity.v : sum_pow_eq_1. -/
theorem sum_pow_eq_1 (a : ℂ) (N : ℕ) (ha : a = 1) : ∑ k ∈ range N, a ^ k = N := by
  subst ha; simp

/-- ORACLE: spectral-theory/RootsOfUnity.v : sum_pow_eq_0. -/
theorem sum_pow_eq_0 (a : ℂ) (N : ℕ) (ha : a ≠ 1) (hN : a ^ N = 1) :
    ∑ k ∈ range N, a ^ k = 0 := by
  rw [geom_sum_value a N ha, hN, sub_self, zero_div]

open Classical in
/-- ORACLE: spectral-theory/RootsOfUnity.v : dft_orthogonality. -/
theorem dft_orthogonality (N j : ℕ) (hN : 0 < N) :
    ∑ k ∈ range N, (w N ^ j) ^ k = if w N ^ j = 1 then (N : ℂ) else 0 := by
  split_ifs with h
  · exact sum_pow_eq_1 _ N h
  · refine sum_pow_eq_0 _ N h ?_
    rw [← pow_mul, mul_comm, pow_mul, w_pow_N N hN, one_pow]

/-- ORACLE: spectral-theory/RootsOfUnity.v : cos_lt_1. -/
theorem cos_lt_1 (x : ℝ) (h0 : 0 < x) (h2 : x < 2 * Real.pi) : Real.cos x < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one x) fun h => ?_
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h2).1 h
  linarith

/-- ORACLE: spectral-theory/RootsOfUnity.v : w_primitive. -/
theorem w_primitive (N j : ℕ) (hj : 0 < j ∧ j < N) : w N ^ j ≠ 1 := by
  intro h
  have hN : (0 : ℝ) < N := by exact_mod_cast hj.1.trans hj.2
  rw [w, de_moivre] at h
  have hre := congrArg Complex.re h
  simp only [Complex.one_re] at hre
  have hx0 : 0 < (j : ℝ) * (2 * Real.pi / N) := by
    have : (0 : ℝ) < j := by exact_mod_cast hj.1
    positivity
  have hx2 : (j : ℝ) * (2 * Real.pi / N) < 2 * Real.pi := by
    have hjN : (j : ℝ) < N := by exact_mod_cast hj.2
    rw [mul_div_assoc', div_lt_iff₀ hN]
    nlinarith [Real.pi_pos]
  exact (cos_lt_1 _ hx0 hx2).ne hre

/-- ORACLE: spectral-theory/RootsOfUnity.v : dft_orthogonality_delta. -/
theorem dft_orthogonality_delta (N j : ℕ) (hj : j < N) :
    ∑ k ∈ range N, (w N ^ j) ^ k = if j = 0 then (N : ℂ) else 0 := by
  classical
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le j) hj
  rw [dft_orthogonality N j hN]
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; simp
  · rw [if_neg (w_primitive N j ⟨hpos, hj⟩), if_neg hpos.ne']

end TDLean.Spectral.RootsOfUnity
