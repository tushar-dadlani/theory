/-
  TDLean.Spectral.GammaCRealAxis

  ORACLE: spectral-theory/GammaCRealAxis.v

  WHAT THE ROCQ FILE PROVES (all 6 results ported with their names). On the positive real
  axis the complex Gamma `GammaC` (`GammaC.GammaC`) is the real Gamma `Gam`
  (`GammaReal.Gam`): `Gam s ≠ 0` (`Gam_ne0`), `Re (GammaC s) = Gam s` (`GammaC_real_Re`),
  `Im (GammaC s) = 0` (`GammaC_real_Im`), `Re (GammaC s) > 0` (`GammaC_real_pos`), hence
  `GammaC s ≠ 0` (`GammaC_ne0_real`) and the conjunction `Im = 0 ∧ Re > 0`
  (`GammaC_real_axis_anchor`).

  TRANSCRIPTION. `C` is `ℂ`, `RtoC` the cast, `C0` is `0` (`DICTIONARY.md`). Rocq's
  `Gam s Hs` carries a positivity witness; the Lean `Gam s` is total and the witness is a
  hypothesis.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `GammaC_real_eq`: `GammaC s = Real.Gamma s` for `s > 0`; `arg_GammaC_real`:
    `arg (GammaC s) = 0` (the "argument 0" the Rocq header describes, as `Complex.arg`).
  * **`GammaC_ne0`**: `GammaC z ≠ 0` for EVERY `z` with `Re z > 0`. The Rocq header calls this
    off-axis nonvanishing "the standing gap" ("needs the reflection formula or the Weierstrass
    product -- neither is in the repo"); here it is `GammaC.GammaC_eq_Gamma` plus mathlib's
    `Complex.Gamma_ne_zero_of_re_pos`, and also `GammaCWeierstrass.GammaC_mul_Pc`
    (`GammaC z · Pc z = 1`, the Weierstrass product, `GammaC_ne0_weierstrass`).

  FINDINGS. All six true and non-vacuous; `Gam_ne0` and `GammaC_real_pos` are weaker than
  `Real.Gamma_pos_of_pos`. The header's "remaining gap" is closed (`GammaC_ne0`).
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.GammaReal
import TDLean.Spectral.GammaC
import TDLean.Spectral.XiReflection
import TDLean.Spectral.GammaCWeierstrass

namespace TDLean.Spectral.GammaCRealAxis

open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.GammaC (GammaC GammaC_agree GammaC_eq_Gamma)

/-- ORACLE: spectral-theory/GammaCRealAxis.v : Gam_ne0. `Gam a ≠ 0` for `a > 0`. -/
theorem Gam_ne0 (a : ℝ) (Ha : 0 < a) : Gam a ≠ 0 :=
  (GammaReal.Gam_pos a Ha).ne'

/-- ORACLE: spectral-theory/GammaCRealAxis.v : GammaC_real_Re.
`Re (GammaC s) = Gam s` for `s > 0`. -/
theorem GammaC_real_Re (s : ℝ) (Hs : 0 < s) : (GammaC (s : ℂ)).re = Gam s := by
  rw [GammaC_agree s Hs, Complex.ofReal_re]

/-- ORACLE: spectral-theory/GammaCRealAxis.v : GammaC_real_Im.
`Im (GammaC s) = 0` for `s > 0`. -/
theorem GammaC_real_Im (s : ℝ) (Hs : 0 < s) : (GammaC (s : ℂ)).im = 0 := by
  rw [GammaC_agree s Hs, Complex.ofReal_im]

/-- ORACLE: spectral-theory/GammaCRealAxis.v : GammaC_real_pos.
`0 < Re (GammaC s)` for `s > 0`. -/
theorem GammaC_real_pos (s : ℝ) (Hs : 0 < s) : 0 < (GammaC (s : ℂ)).re := by
  rw [GammaC_real_Re s Hs]; exact GammaReal.Gam_pos s Hs

/-- ORACLE: spectral-theory/GammaCRealAxis.v : GammaC_ne0_real.
`GammaC s ≠ 0` for real `s > 0`. -/
theorem GammaC_ne0_real (s : ℝ) (Hs : 0 < s) : GammaC (s : ℂ) ≠ 0 := fun H => by
  have := GammaC_real_pos s Hs
  rw [H, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- ORACLE: spectral-theory/GammaCRealAxis.v : GammaC_real_axis_anchor.
On `s > 0`, `Im (GammaC s) = 0` and `Re (GammaC s) > 0`. -/
theorem GammaC_real_axis_anchor (s : ℝ) (Hs : 0 < s) :
    (GammaC (s : ℂ)).im = 0 ∧ 0 < (GammaC (s : ℂ)).re :=
  ⟨GammaC_real_Im s Hs, GammaC_real_pos s Hs⟩

/-! ## Beyond Rocq -/

/-- `GammaC s = Γ(s)` (mathlib's `Real.Gamma`) for real `s > 0`. -/
theorem GammaC_real_eq (s : ℝ) (Hs : 0 < s) : GammaC (s : ℂ) = (Real.Gamma s : ℂ) :=
  GammaC.GammaC_agree_Gamma s Hs

/-- The argument of `GammaC` on the positive real axis is `0` (mathlib's `Complex.arg`). -/
theorem arg_GammaC_real (s : ℝ) (Hs : 0 < s) : Complex.arg (GammaC (s : ℂ)) = 0 := by
  rw [GammaC_real_eq s Hs]
  exact Complex.arg_ofReal_of_nonneg (Real.Gamma_pos_of_pos Hs).le

/-- **`GammaC z ≠ 0` on the whole right half-plane** `Re z > 0` (the Rocq file's "standing
gap"): `GammaC = Complex.Gamma` there, and `Γ` has no zeros. -/
theorem GammaC_ne0 (z : ℂ) (Hz : 0 < z.re) : GammaC z ≠ 0 := by
  rw [GammaC_eq_Gamma z Hz]; exact Complex.Gamma_ne_zero_of_re_pos Hz

/-- The same, from the repository's Weierstrass product: `GammaC z · Pc z = 1`. -/
theorem GammaC_ne0_weierstrass (z : ℂ) (Hz : 0 < z.re) : GammaC z ≠ 0 :=
  left_ne_zero_of_mul_eq_one (GammaCWeierstrass.GammaC_mul_Pc z Hz)

end TDLean.Spectral.GammaCRealAxis
