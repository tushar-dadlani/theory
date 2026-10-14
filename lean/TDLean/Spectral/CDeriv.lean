/-
  TDLean.Spectral.CDeriv

  ORACLE: spectral-theory/CDeriv.v

  What the Rocq file proves. More rules for `is_Cderiv` (Holomorphic.v): extensionality,
  the reciprocal rule `d/dz (1/z) = -1/z²` for `z ≠ 0`, the general product rule, complex
  scalar multiples, and the general chain rule; plus modulus helpers `Cmod C1 = 1`,
  `c ≠ 0 → 0 < Cmod c`, `Cmod (Cinv c) = / Cmod c`, and `Cmul_ne0`.

  mathlib identification. Through `Holomorphic.is_Cderiv_iff_hasDerivAt` (exact), each rule
  is the corresponding `HasDerivAt` lemma: `hasDerivAt_inv`, `HasDerivAt.mul`,
  `HasDerivAt.const_mul`, `HasDerivAt.comp`. Statements are over `ℂ` with `HasDerivAt`.
  `is_Cderiv_inv_C` re-proves the reciprocal rule for the *literal* record transcription
  `is_CderivC Cinv`, as an end-to-end check of the bridges (`Cinv` included).

  Findings. `Cmod_inv` carries the hypothesis `c ≠ C0`, which is unnecessary: since
  `Cinv C0 = C0` and `/ 0 = 0`, the identity holds for every `c` (`Cmod_inv_all`).
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.Holomorphic
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace TDLean.Spectral.CDeriv

open TDLean.Spectral.ComplexField TDLean.Spectral.Cmodulus TDLean.Spectral.Holomorphic

/-- ORACLE: spectral-theory/CDeriv.v : is_Cderiv_ext. -/
theorem is_Cderiv_ext {F G : ℂ → ℂ} {z d : ℂ} (h : ∀ w, F w = G w) (hF : HasDerivAt F d z) :
    HasDerivAt G d z := by
  rwa [show G = F from funext fun w => (h w).symm]

/-- ORACLE: spectral-theory/CDeriv.v : Cmod_C1. -/
theorem Cmod_C1 : ‖(1 : ℂ)‖ = 1 := norm_one

/-- ORACLE: spectral-theory/CDeriv.v : Cmod_pos_ne0. -/
theorem Cmod_pos_ne0 {c : ℂ} (hc : c ≠ 0) : 0 < ‖c‖ := norm_pos_iff.2 hc

/-- ORACLE: spectral-theory/CDeriv.v : Cmod_inv. (Faithful, with the Coq hypothesis.) -/
theorem Cmod_inv {c : ℂ} (_hc : c ≠ 0) : ‖c⁻¹‖ = ‖c‖⁻¹ := norm_inv c

/-- Finding: the hypothesis of `Cmod_inv` is unnecessary, even for the record `Cinv`. -/
theorem Cmod_inv_all (c : C) : Cmod (Cinv c) = (Cmod c)⁻¹ := by
  rw [Cmod_eq_norm, Cmod_eq_norm, toComplex_Cinv, norm_inv]

/-- ORACLE: spectral-theory/CDeriv.v : Cmul_ne0. -/
theorem Cmul_ne0 {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := mul_ne_zero ha hb

/-- ORACLE: spectral-theory/CDeriv.v : Cderiv_inv. -/
theorem Cderiv_inv {z : ℂ} (hz : z ≠ 0) : HasDerivAt (fun w => w⁻¹) (-(z * z)⁻¹) z := by
  simpa [sq] using hasDerivAt_inv hz

/-- End-to-end check: `Cderiv_inv` for the literal record transcription `is_CderivC Cinv`. -/
theorem is_Cderiv_inv_C {z : C} (hz : z ≠ C0) : is_CderivC Cinv z (Copp (Cinv (Cmul z z))) := by
  rw [is_CderivC_iff_hasDerivAt]
  have hz' : toComplex z ≠ 0 := by
    rw [← toComplex_C0]; exact fun h => hz (toComplex.injective h)
  have hl : lift Cinv = fun w => w⁻¹ := by
    funext w; simp [lift]
  rw [hl]
  simpa using Cderiv_inv hz'

/-- ORACLE: spectral-theory/CDeriv.v : Cderiv_mul. -/
theorem Cderiv_mul {F G : ℂ → ℂ} {z dF dG : ℂ} (hF : HasDerivAt F dF z)
    (hG : HasDerivAt G dG z) : HasDerivAt (fun w => F w * G w) (dF * G z + F z * dG) z :=
  hF.mul hG

/-- ORACLE: spectral-theory/CDeriv.v : Cderiv_cscal. -/
theorem Cderiv_cscal (c : ℂ) {G : ℂ → ℂ} {z dG : ℂ} (hG : HasDerivAt G dG z) :
    HasDerivAt (fun w => c * G w) (c * dG) z := hG.const_mul c

/-- ORACLE: spectral-theory/CDeriv.v : Cderiv_comp. -/
theorem Cderiv_comp {F G : ℂ → ℂ} {z dF dG : ℂ} (hF : HasDerivAt F dF (G z))
    (hG : HasDerivAt G dG z) : HasDerivAt (fun w => F (G w)) (dF * dG) z :=
  hF.comp z hG

end TDLean.Spectral.CDeriv
