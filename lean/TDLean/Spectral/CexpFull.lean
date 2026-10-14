/-
  TDLean.Spectral.CexpFull

  ORACLE: spectral-theory/CexpFull.v

  What the Rocq file proves. The full exponential `Cexpf w := RtoC (exp (Re w)) · Cexp (Im w)`
  with `Cexpf (RtoC r) = RtoC (exp r)`, `Cexpf (a+b) = Cexpf a · Cexpf b`,
  `Cmod (Cexpf w) = exp (Re w)`, `Cexpf w ≠ 0`; and the power of a real base
  `Cpw c w := Cexpf (w · RtoC (ln c))` with `Cpw c (w₁+w₂) = Cpw c w₁ · Cpw c w₂`,
  `Cpw c (RtoC a) = RtoC (Rpower c a)` and `Cmod (Cpw c w) = Rpower c (Re w)`.

  mathlib identification.
  * `Cexpf w = Complex.exp w` (`Cexpf_eq`) -- exact, for all `w`.
  * `Cpw c w = (c : ℂ) ^ w` (`Cpw_eq_cpow`) -- exact **for `0 < c`** only. Coq's `ln` is `0`
    on `(-∞, 0]`, so for `c ≤ 0` the Coq `Cpw c w = 1` (`Cpw_of_nonpos`), whereas mathlib's
    `(c : ℂ) ^ w` uses the principal `Complex.log` (e.g. `0 ^ w = 0` for `w ≠ 0`).
  The `Cexpf` lemmas are stated with `Complex.exp`; the `Cpw` lemmas are stated for the
  transcribed `Cpw` (valid for every real `c`, as in Coq), with `cpow` corollaries for
  `0 < c`.

  Findings. The Coq statements about `Cpw` hold for *all* real `c` precisely because of the
  `ln c = 0` convention for `c ≤ 0` -- there they say `1 = 1·1`, `|1| = Rpower c _ = 1`.
  They are therefore not statements about a complex power of a nonpositive base.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.EulerFormula
import TDLean.Spectral.CoqReals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TDLean.Spectral.CexpFull

open Complex TDLean.Spectral.EulerFormula TDLean.Spectral.CoqReals

/-- ORACLE: spectral-theory/CexpFull.v : Cexpf. Transcribed over `ℂ`. -/
noncomputable def Cexpf (w : ℂ) : ℂ := (Real.exp w.re : ℂ) * Cexp w.im

/-- Bridge: `Cexpf = Complex.exp`. Exact. -/
theorem Cexpf_eq (w : ℂ) : Cexpf w = exp w := by
  rw [Cexpf, Cexp_eq, exp_eq_exp_re_mul_sin_add_cos w, ← ofReal_exp, ← exp_mul_I]

/-- ORACLE: spectral-theory/CexpFull.v : Cexpf_RtoC. -/
theorem Cexpf_RtoC (r : ℝ) : exp (r : ℂ) = (Real.exp r : ℂ) := (ofReal_exp r).symm

/-- ORACLE: spectral-theory/CexpFull.v : Cexpf_add. -/
theorem Cexpf_add (a b : ℂ) : exp (a + b) = exp a * exp b := exp_add a b

/-- ORACLE: spectral-theory/CexpFull.v : Cmod_Cexpf. -/
theorem Cmod_Cexpf (w : ℂ) : ‖exp w‖ = Real.exp w.re := norm_exp w

/-- ORACLE: spectral-theory/CexpFull.v : Cexpf_ne0. -/
theorem Cexpf_ne0 (w : ℂ) : exp w ≠ 0 := exp_ne_zero w

/-- ORACLE: spectral-theory/CexpFull.v : Cpw. `c ^ w := Cexpf (w · ln c)`, Coq's `ln`. -/
noncomputable def Cpw (c : ℝ) (w : ℂ) : ℂ := Cexpf (w * (ln c : ℂ))

/-- Bridge: for `0 < c`, `Cpw c w` is mathlib's `(c : ℂ) ^ w`. -/
theorem Cpw_eq_cpow {c : ℝ} (hc : 0 < c) (w : ℂ) : Cpw c w = (c : ℂ) ^ w := by
  rw [Cpw, Cexpf_eq, ln_of_pos hc, cpow_def_of_ne_zero (ofReal_ne_zero.2 hc.ne'),
    ofReal_log hc.le, mul_comm]

/-- The gap: for `c ≤ 0`, Coq's `Cpw c w = 1`. -/
theorem Cpw_of_nonpos {c : ℝ} (hc : c ≤ 0) (w : ℂ) : Cpw c w = 1 := by
  rw [Cpw, Cexpf_eq, ln_of_nonpos hc]; simp

/-- The gap is real: `Cpw 0 1 = 1` but `(0 : ℂ) ^ (1 : ℂ) = 0`. -/
theorem Cpw_zero_ne_cpow : Cpw 0 1 ≠ ((0 : ℝ) : ℂ) ^ (1 : ℂ) := by
  rw [Cpw_of_nonpos le_rfl]; simp

/-- ORACLE: spectral-theory/CexpFull.v : Cpw_split. (All real `c`, as in Coq.) -/
theorem Cpw_split (c : ℝ) (w1 w2 : ℂ) : Cpw c (w1 + w2) = Cpw c w1 * Cpw c w2 := by
  simp only [Cpw, Cexpf_eq, add_mul, exp_add]

/-- ORACLE: spectral-theory/CexpFull.v : Cpw_RtoC. (All real `c`, Coq's `Rpower`.) -/
theorem Cpw_RtoC (c a : ℝ) : Cpw c (a : ℂ) = (Rpower c a : ℂ) := by
  rw [Cpw, Cexpf_eq, Rpower, ofReal_exp]; push_cast; rfl

/-- ORACLE: spectral-theory/CexpFull.v : Cpw_mod. (All real `c`, Coq's `Rpower`.) -/
theorem Cpw_mod (c : ℝ) (w : ℂ) : ‖Cpw c w‖ = Rpower c w.re := by
  rw [Cpw, Cexpf_eq, norm_exp, Rpower]; simp

/-- `Cpw_split` for mathlib's `cpow`, `0 < c`. -/
theorem cpow_split {c : ℝ} (hc : 0 < c) (w1 w2 : ℂ) :
    (c : ℂ) ^ (w1 + w2) = (c : ℂ) ^ w1 * (c : ℂ) ^ w2 := by
  simp only [← Cpw_eq_cpow hc, Cpw_split]

/-- `Cpw_mod` for mathlib's `cpow`, `0 < c`. -/
theorem cpow_mod {c : ℝ} (hc : 0 < c) (w : ℂ) : ‖(c : ℂ) ^ w‖ = c ^ w.re := by
  rw [← Cpw_eq_cpow hc, Cpw_mod, Rpower_eq_rpow hc]

end TDLean.Spectral.CexpFull
