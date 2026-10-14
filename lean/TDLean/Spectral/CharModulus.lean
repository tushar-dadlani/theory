/-
  TDLean.Spectral.CharModulus

  ORACLE: spectral-theory/CharModulus.v

  WHAT IS PROVED. All five Rocq results. `‖1‖ = 1` (`Cmod_C1_loc`), `‖aᵏ‖ = ‖a‖ᵏ`
  (`Cmod_Cpow_loc`), the root of unity `w N = cos(2π/N) + i sin(2π/N)` has `‖w N‖ = 1` for
  every `N`, including `N = 0` (`Cmod_w`), hence the character `DirichletModP.dchar` satisfies
  `‖χ(n)‖ ≤ 1` (`Cmod_dchar_le`) and `‖χ(n)‖ = 1` when `p ∤ n` (`Cmod_dchar_1`). No hypothesis
  on `p`, `g`, `a` is needed (as in Rocq).

  TRANSCRIPTION. Rocq `Cmod` is `‖·‖`, `Cpow a k` is `a ^ k` (`RootsOfUnity.Cpow_eq`),
  `(n mod p =? 0) = false` is `n % p ≠ 0`.

  BEYOND ROCQ. `‖χ(n)‖ = 1 ↔ n % p ≠ 0` (`Cmod_dchar_eq_one_iff`); `w N` lies in
  `Submonoid.unitSphere ℂ`, the carrier of mathlib's `Circle` (`w_mem_circle`); and for a
  prime `p` and primitive root `g`, the bound is mathlib's `DirichletCharacter.norm_le_one`
  for `dcharMC` (`Cmod_dchar_le_mathlib`), which
  covers every complex Dirichlet character mod `p` (`DirichletModP.exists_dchar_eq`).

  FINDINGS. All true as stated, none vacuous. The Rocq header's remark that `|w N| = 1` "is
  nowhere in the repo" is right for Rocq; in Lean it is `Complex.norm_exp_ofReal_mul_I`
  (via `RootsOfUnity.w_eq_exp`). Axioms: the standard three.
-/
import TDLean.Spectral.DirichletModP
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Circle

namespace TDLean.Spectral.CharModulus

open Complex
open TDLean.Spectral.RootsOfUnity (w w_eq_exp Cpow Cpow_eq)
open TDLean.Spectral.DirichletModP (dchar dchar_eq_dcharMC dcharMC)

/-- ORACLE: spectral-theory/CharModulus.v : Cmod_C1_loc. -/
theorem Cmod_C1_loc : ‖(1 : ℂ)‖ = 1 := norm_one

/-- ORACLE: spectral-theory/CharModulus.v : Cmod_Cpow_loc. -/
theorem Cmod_Cpow_loc (a : ℂ) (k : ℕ) : ‖Cpow a k‖ = ‖a‖ ^ k := by
  rw [Cpow_eq, norm_pow]

/-- ORACLE: spectral-theory/CharModulus.v : Cmod_w. Every `N`, including `N = 0`. -/
theorem Cmod_w (N : ℕ) : ‖w N‖ = 1 := by
  rw [w_eq_exp, show 2 * (Real.pi : ℂ) * I / N = ((2 * Real.pi / N : ℝ) : ℂ) * I by
    push_cast; ring]
  exact norm_exp_ofReal_mul_I _

/-- `w N` is a point of mathlib's unit circle. -/
theorem w_mem_circle (N : ℕ) : w N ∈ Submonoid.unitSphere ℂ :=
  mem_sphere_zero_iff_norm.2 (Cmod_w N)

/-- ORACLE: spectral-theory/CharModulus.v : Cmod_dchar_le. `‖χ(n)‖ ≤ 1`, no hypotheses. -/
theorem Cmod_dchar_le (p g a n : ℕ) : ‖dchar p g a n‖ ≤ 1 := by
  unfold dchar
  split_ifs
  · simp
  · rw [norm_pow, Cmod_w, one_pow]

/-- ORACLE: spectral-theory/CharModulus.v : Cmod_dchar_1.
The character has modulus one off the multiples of `p`. -/
theorem Cmod_dchar_1 (p g a n : ℕ) (h : n % p ≠ 0) : ‖dchar p g a n‖ = 1 := by
  rw [dchar, if_neg h, norm_pow, Cmod_w, one_pow]

/-- `‖χ(n)‖ = 1` exactly off the multiples of `p` (and `χ(n) = 0` on them). -/
theorem Cmod_dchar_eq_one_iff (p g a n : ℕ) : ‖dchar p g a n‖ = 1 ↔ n % p ≠ 0 := by
  refine ⟨fun h h0 => ?_, Cmod_dchar_1 p g a n⟩
  rw [dchar, if_pos h0, norm_zero] at h
  exact zero_ne_one h

/-- The bound is mathlib's `DirichletCharacter.norm_le_one`, through `dchar = dcharMC`. -/
theorem Cmod_dchar_le_mathlib (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (a n : ℕ) : ‖dchar p g a n‖ ≤ 1 := by
  rw [dchar_eq_dcharMC p g hp hg hord]
  exact DirichletCharacter.norm_le_one _ _

/-- Every complex Dirichlet character mod a prime `p` is bounded by `1` on `ℕ`, as a
consequence of `Cmod_dchar_le` and `DirichletModP.exists_dchar_eq`. -/
theorem norm_dirichletCharacter_le (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ZmodOrder.ord p g = p - 1) (χ : DirichletCharacter ℂ p) (n : ℕ) :
    ‖χ n‖ ≤ 1 := by
  obtain ⟨a, _, h⟩ := DirichletModP.exists_dchar_eq p g hp hg hord χ
  rw [h]; exact Cmod_dchar_le p g a n

end TDLean.Spectral.CharModulus
