/-
  TDLean.Spectral.CPowMul

  ORACLE: spectral-theory/CPowMul.v

  What is proved. Base laws for the real-base complex power `Cpw c w = exp (w · ln c)`
  (CexpFull): `Cpw 1 w = 1`; `Cpw (c·d) w = Cpw c w · Cpw d w` for `0 < c, d`;
  `Cpw (c^k) w = (Cpw c w)^k` for `0 < c`.

  Transcription. `Cpw` is `CexpFull.Cpw` (Coq's `ln`, zero on `(-∞, 0]`); `Cpow` is `^`
  (`RootsOfUnity.Cpow_eq`).

  mathlib identification. For positive bases `Cpw c w = (c : ℂ) ^ w` (`CexpFull.Cpw_eq_cpow`),
  so the three laws are `Complex.one_cpow`, `Complex.mul_cpow_ofReal_nonneg` and
  `(c ^ k : ℂ) ^ w = (c ^ w) ^ k` for real `c > 0` (`cpow_base_mul`, `cpow_base_pow`,
  proved here from the `Cpw` versions).

  Findings. Correct as stated. The positivity hypotheses of `Cpw_base_mul` are needed:
  with Coq's `ln`, `Cpw ((-2)·(-1)) 1 = 2 ≠ 1 = Cpw (-2) 1 · Cpw (-1) 1`
  (`Cpw_base_mul_needs_pos`). No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CexpFull

namespace TDLean.Spectral.CPowMul

open Complex TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals

/-- ORACLE: spectral-theory/CPowMul.v : Cpw_one. -/
theorem Cpw_one (w : ℂ) : Cpw 1 w = 1 := by
  rw [Cpw_eq_cpow one_pos]; simp

/-- ORACLE: spectral-theory/CPowMul.v : Cpw_base_mul. -/
theorem Cpw_base_mul (c d : ℝ) (w : ℂ) (hc : 0 < c) (hd : 0 < d) :
    Cpw (c * d) w = Cpw c w * Cpw d w := by
  simp only [Cpw, Cexpf_eq, ln_of_pos (mul_pos hc hd), ln_of_pos hc, ln_of_pos hd,
    Real.log_mul hc.ne' hd.ne']
  push_cast; rw [mul_add, exp_add]

/-- ORACLE: spectral-theory/CPowMul.v : Cpw_base_pow. -/
theorem Cpw_base_pow (c : ℝ) (w : ℂ) (k : ℕ) (hc : 0 < c) :
    Cpw (c ^ k) w = Cpw c w ^ k := by
  induction k with
  | zero => simpa using Cpw_one w
  | succ k ih => rw [pow_succ, Cpw_base_mul _ _ _ (pow_pos hc k) hc, ih, pow_succ]

/-- `Cpw_base_mul` for mathlib's `cpow`. -/
theorem cpow_base_mul {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (w : ℂ) :
    ((c * d : ℝ) : ℂ) ^ w = (c : ℂ) ^ w * (d : ℂ) ^ w := by
  rw [← Cpw_eq_cpow (mul_pos hc hd), ← Cpw_eq_cpow hc, ← Cpw_eq_cpow hd, Cpw_base_mul _ _ _ hc hd]

/-- `Cpw_base_pow` for mathlib's `cpow`. -/
theorem cpow_base_pow {c : ℝ} (hc : 0 < c) (w : ℂ) (k : ℕ) :
    ((c ^ k : ℝ) : ℂ) ^ w = ((c : ℂ) ^ w) ^ k := by
  rw [← Cpw_eq_cpow (pow_pos hc k), ← Cpw_eq_cpow hc, Cpw_base_pow _ _ _ hc]

/-- The positivity hypothesis of `Cpw_base_mul` is needed. -/
theorem Cpw_base_mul_needs_pos : Cpw ((-2) * (-1)) 1 ≠ Cpw (-2) 1 * Cpw (-1) 1 := by
  rw [Cpw_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), Cpw_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
    show ((-2 : ℝ) * (-1)) = 2 by norm_num, Cpw_eq_cpow two_pos]
  norm_num

end TDLean.Spectral.CPowMul
