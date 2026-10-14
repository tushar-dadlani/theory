/-
  TDLean.Spectral.CArgSeed

  ORACLE: spectral-theory/CArgSeed.v

  What the Rocq file proves. A quadrant-by-quadrant argument `argseed : C → ℝ` built from
  `atan` (`atan (Im/Re)` for `Re > 0`, `atan (Im/Re) ± π` for `Re < 0`, `±π/2` on the
  imaginary axis) satisfies `Re c = ‖c‖ cos (argseed c)`, `Im c = ‖c‖ sin (argseed c)` for
  `c ≠ 0` (`argseed_spec`), hence `c = ‖c‖ (cos θ + i sin θ)` (`argseed_polar`); helper
  identities `‖c‖ = |Re c| √(1 + (Im c/Re c)²)` (`Cmod_atan_split`), `‖c‖ = |Im c|` when
  `Re c = 0` (`Cmod_imag`), `0 < √(1 + t²)`, `c ≠ 0 ∧ Re c = 0 → Im c ≠ 0`; and eight
  reference values (`argseed_1`, `argseed_i`, …, `argseed_q3`).

  mathlib identification. `atan = Real.arctan`, `C ≃+* ℂ`, `Cmod = ‖·‖`, `mkC x y = ⟨x, y⟩`.
  New edge: **`argseed c = Complex.arg c` for every `c ≠ 0`** (`argseed_eq_arg`), proved from
  `argseed_spec`, the range `argseed c ∈ (-π, π]` (`argseed_mem_Ioc`) and mathlib's
  `Complex.arg_mul_cos_add_sin_mul_I`. So the "seed" is the principal argument; the eight
  reference values are mathlib's `arg` values (e.g. `Complex.arg_I`, `arg_neg_one`).

  Findings. At `c = 0` the two differ: `argseed 0 = π/2` (the `Re = 0, Im ≥ 0` branch) while
  `Complex.arg 0 = 0` (`argseed_zero`); the Rocq spec only concerns `c ≠ 0`, so nothing is
  wrong. Rocq's header claim that the value lies in `(-π, π]` is proved
  (`argseed_mem_Ioc`, for all `c`). No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.Cmodulus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace TDLean.Spectral.CArgSeed

open Real Complex

/-! ## Part A — the modulus, split along the real part -/

/-- ORACLE: spectral-theory/CArgSeed.v : sqrt_1t2_pos. -/
theorem sqrt_1t2_pos (t : ℝ) : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem norm_eq_sqrt (c : ℂ) : ‖c‖ = √(c.re ^ 2 + c.im ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; ring_nf

/-- ORACLE: spectral-theory/CArgSeed.v : Cmod_atan_split. -/
theorem Cmod_atan_split (c : ℂ) (hne : c.re ≠ 0) :
    ‖c‖ = |c.re| * √(1 + (c.im / c.re) ^ 2) := by
  rw [norm_eq_sqrt, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp

/-- ORACLE: spectral-theory/CArgSeed.v : Cmod_imag. -/
theorem Cmod_imag (c : ℂ) (h : c.re = 0) : ‖c‖ = |c.im| := by
  rw [norm_eq_sqrt, h, ← Real.sqrt_sq_eq_abs]; ring_nf

/-- ORACLE: spectral-theory/CArgSeed.v : Im_ne0_of_Re0. -/
theorem Im_ne0_of_Re0 (c : ℂ) (hc : c ≠ 0) (h : c.re = 0) : c.im ≠ 0 := fun hi =>
  hc (Complex.ext h hi)

/-! ## Part B — the seed -/

/-- The Rocq `argseed`, with `atan = Real.arctan`. -/
noncomputable def argseed (c : ℂ) : ℝ :=
  if 0 < c.re then arctan (c.im / c.re)
  else if c.re < 0 then
    (if 0 ≤ c.im then arctan (c.im / c.re) + π else arctan (c.im / c.re) - π)
  else (if 0 ≤ c.im then π / 2 else -(π / 2))

/-- ORACLE: spectral-theory/CArgSeed.v : argseed_spec. -/
theorem argseed_spec (c : ℂ) (hc : c ≠ 0) :
    c.re = ‖c‖ * Real.cos (argseed c) ∧ c.im = ‖c‖ * Real.sin (argseed c) := by
  unfold argseed
  have hs := sqrt_1t2_pos (c.im / c.re)
  split_ifs with h1 h2 h3 h3
  · rw [cos_arctan, sin_arctan, Cmod_atan_split c h1.ne', abs_of_pos h1]
    constructor <;> field_simp
  · rw [Real.cos_add_pi, Real.sin_add_pi, cos_arctan, sin_arctan,
      Cmod_atan_split c h2.ne, abs_of_neg h2]
    exact ⟨by field_simp, by field_simp; rw [mul_div_cancel_right₀ _ h2.ne]⟩
  · rw [Real.cos_sub_pi, Real.sin_sub_pi, cos_arctan, sin_arctan,
      Cmod_atan_split c h2.ne, abs_of_neg h2]
    exact ⟨by field_simp, by field_simp; rw [mul_div_cancel_right₀ _ h2.ne]⟩
  · have hR : c.re = 0 := by linarith
    have hI := Im_ne0_of_Re0 c hc hR
    rw [Cmod_imag c hR, abs_of_pos (lt_of_le_of_ne h3 (Ne.symm hI))]
    simp [hR]
  · have hR : c.re = 0 := by linarith
    rw [Cmod_imag c hR, abs_of_neg (not_le.1 h3)]
    simp [hR]

/-- ORACLE: spectral-theory/CArgSeed.v : argseed_polar. -/
theorem argseed_polar (c : ℂ) (hc : c ≠ 0) :
    c = (‖c‖ : ℂ) * ⟨Real.cos (argseed c), Real.sin (argseed c)⟩ := by
  obtain ⟨hR, hI⟩ := argseed_spec c hc
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> linarith

/-- The value is principal: `argseed c ∈ (-π, π]` for every `c`. -/
theorem argseed_mem_Ioc (c : ℂ) : argseed c ∈ Set.Ioc (-π) π := by
  have hl := neg_pi_div_two_lt_arctan (c.im / c.re)
  have hu := arctan_lt_pi_div_two (c.im / c.re)
  have hp := pi_pos
  unfold argseed
  split_ifs with h1 h2 h3 h3
  · constructor <;> linarith
  · have : arctan (c.im / c.re) ≤ 0 := by
      rw [← arctan_zero]; exact arctan_strictMono.monotone (div_nonpos_of_nonneg_of_nonpos h3 h2.le)
    constructor <;> linarith
  · have : 0 < arctan (c.im / c.re) := by
      rw [← arctan_zero]; exact arctan_strictMono (div_pos_of_neg_of_neg (not_le.1 h3) h2)
    constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith

/-- `argseed` is mathlib's principal argument `Complex.arg` on `c ≠ 0`. -/
theorem argseed_eq_arg (c : ℂ) (hc : c ≠ 0) : argseed c = Complex.arg c := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have h := argseed_polar c hc
  have hθ := argseed_mem_Ioc c
  conv_rhs => rw [h]
  rw [show (⟨Real.cos (argseed c), Real.sin (argseed c)⟩ : ℂ)
      = Complex.cos (argseed c) + Complex.sin (argseed c) * I by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]]
  rw [arg_mul_cos_add_sin_mul_I hpos hθ]

/-- At `0` the seed is `π/2`, not mathlib's `arg 0 = 0`. -/
theorem argseed_zero : argseed 0 = π / 2 ∧ Complex.arg 0 = 0 := by
  simp [argseed]

/-! ## Part D — the eight reference values -/

/-- ORACLE: spectral-theory/CArgSeed.v : argseed_1. -/
theorem argseed_1 : argseed 1 = 0 := by simp [argseed]

/-- ORACLE: spectral-theory/CArgSeed.v : argseed_i. -/
theorem argseed_i : argseed I = π / 2 := by simp [argseed]

/-- ORACLE: spectral-theory/CArgSeed.v : argseed_neg1. -/
theorem argseed_neg1 : argseed ⟨-1, 0⟩ = π := by simp [argseed]

/-- ORACLE: spectral-theory/CArgSeed.v : argseed_negi. -/
theorem argseed_negi : argseed ⟨0, -1⟩ = -(π / 2) := by simp [argseed]

/-- ORACLE: spectral-theory/CArgSeed.v : argseed_q1. -/
theorem argseed_q1 : argseed ⟨1, 1⟩ = π / 4 := by simp [argseed, arctan_one]

/-- ORACLE: spectral-theory/CArgSeed.v : argseed_q4. -/
theorem argseed_q4 : argseed ⟨1, -1⟩ = -(π / 4) := by simp [argseed, arctan_neg, arctan_one]

/-- ORACLE: spectral-theory/CArgSeed.v : argseed_q2. -/
theorem argseed_q2 : argseed ⟨-1, 1⟩ = 3 * (π / 4) := by
  norm_num [argseed, arctan_neg, arctan_one]; ring

/-- ORACLE: spectral-theory/CArgSeed.v : argseed_q3. -/
theorem argseed_q3 : argseed ⟨-1, -1⟩ = -(3 * (π / 4)) := by
  norm_num [argseed, arctan_one]; ring

end TDLean.Spectral.CArgSeed
