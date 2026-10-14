/-
  TDLean.Spectral.CSine

  ORACLE: spectral-theory/CSine.v

  What is proved. The complex sine `Csin w = (2i)⁻¹ (exp(iw) - exp(-iw))` agrees with the
  real sine on the real line, `exp w = 1 → Re w = 0`, and `sin (π w) ≠ 0` for
  `0 < Re w < 1`; plus the small facts `2i ≠ 0`, `i ≠ 0`, `2 ≠ 0`, `exp 0 = 1`.

  Transcription. Coq's `C` is `ℂ`; `Cexpf = Complex.exp` (`CexpFull.Cexpf_eq`); the file's
  local `Ci := mkC 0 1` is `I`; `Cinv` is `⁻¹`; `Cmod` is `‖·‖`.

  mathlib identification. `Csin = Complex.sin` (`Csin_eq`, exact for every `w`).
  `Csin_pi_ne0` is then a consequence of `Complex.sin_eq_zero_iff` (zeros of `sin` are
  `kπ`, `k : ℤ`) and is proved that way here (`Csin_pi_ne0`), which is a different route
  from the Coq one (modulus of `exp (2iπw) = 1` forces `Im w = 0`, then the real sine).

  Findings. Correct as stated. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CexpFull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace TDLean.Spectral.CSine

open Complex

/-- ORACLE: spectral-theory/CSine.v : Csin. Transcribed over `ℂ` (`Ci = I`). -/
noncomputable def Csin (w : ℂ) : ℂ := (2 * I)⁻¹ * (exp (I * w) - exp (-I * w))

/-- Bridge: `Csin = Complex.sin`. Exact. -/
theorem Csin_eq (w : ℂ) : Csin w = sin w := by
  rw [Csin, sin]
  have : (2 * I)⁻¹ * (exp (I * w) - exp (-I * w)) =
      (exp (-w * I) - exp (w * I)) * I / 2 := by
    field_simp
    ring_nf
    rw [I_sq]; ring_nf
  rw [this]

/-- ORACLE: spectral-theory/CSine.v : twoCi_ne0. -/
theorem twoCi_ne0 : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero

/-- ORACLE: spectral-theory/CSine.v : Ci_ne0. -/
theorem Ci_ne0 : I ≠ 0 := I_ne_zero

/-- ORACLE: spectral-theory/CSine.v : RtoC2_ne0. -/
theorem RtoC2_ne0 : ((2 : ℝ) : ℂ) ≠ 0 := by norm_num

/-- ORACLE: spectral-theory/CSine.v : Cexpf_C0. -/
theorem Cexpf_C0 : exp 0 = 1 := exp_zero

/-- ORACLE: spectral-theory/CSine.v : Csin_RtoC. `Csin t = sin t` for real `t`. -/
theorem Csin_RtoC (t : ℝ) : Csin (t : ℂ) = (Real.sin t : ℂ) := by
  rw [Csin_eq, ofReal_sin]

/-- ORACLE: spectral-theory/CSine.v : Cexpf_eq1_Re. -/
theorem Cexpf_eq1_Re (w : ℂ) (hw : exp w = 1) : w.re = 0 := by
  have h := congrArg norm hw
  rw [norm_exp, norm_one] at h
  exact Real.exp_eq_one_iff _ |>.mp h

/-- ORACLE: spectral-theory/CSine.v : Csin_pi_ne0. `sin (π w) ≠ 0` for `0 < Re w < 1`. -/
theorem Csin_pi_ne0 (w : ℂ) (h0 : 0 < w.re) (h1 : w.re < 1) :
    Csin ((Real.pi : ℂ) * w) ≠ 0 := by
  rw [Csin_eq]
  intro h
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp h
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hw : w = k := by
    have := hk; rw [mul_comm (k : ℂ)] at this
    exact mul_left_cancel₀ hpi this
  have hre : w.re = k := by rw [hw]; simp
  rw [hre] at h0 h1
  have : (0 : ℤ) < k := by exact_mod_cast h0
  have : k < 1 := by exact_mod_cast h1
  omega

end TDLean.Spectral.CSine
