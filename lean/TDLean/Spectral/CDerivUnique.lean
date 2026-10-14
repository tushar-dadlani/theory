/-
  TDLean.Spectral.CDerivUnique

  ORACLE: spectral-theory/CDerivUnique.v

  What the Rocq file proves. The complex derivative is unique: `is_Cderiv F z d1` and
  `is_Cderiv F z d2` force `d1 = d2` (`is_Cderiv_unique`).

  mathlib identification. `is_Cderiv F z d ↔ HasDerivAt F d z`
  (`Holomorphic.is_Cderiv_iff_hasDerivAt`, exact), so this is mathlib's `HasDerivAt.unique`
  (uniqueness of derivatives on a nontrivially normed field). Both the mathlib form and the
  literal ε-δ form are given.

  Findings. None. No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.Holomorphic

namespace TDLean.Spectral.CDerivUnique

open TDLean.Spectral.Holomorphic

/-- ORACLE: spectral-theory/CDerivUnique.v : is_Cderiv_unique.
Stated over mathlib's `HasDerivAt`; this is `HasDerivAt.unique`. -/
theorem is_Cderiv_unique {F : ℂ → ℂ} {z d1 d2 : ℂ} (h1 : HasDerivAt F d1 z)
    (h2 : HasDerivAt F d2 z) : d1 = d2 :=
  h1.unique h2

/-- The literal Rocq statement, over the ε-δ transcription `Holomorphic.is_Cderiv`. -/
theorem is_Cderiv_unique_eps {F : ℂ → ℂ} {z d1 d2 : ℂ} (h1 : is_Cderiv F z d1)
    (h2 : is_Cderiv F z d2) : d1 = d2 :=
  ((is_Cderiv_iff_hasDerivAt F z d1).1 h1).unique ((is_Cderiv_iff_hasDerivAt F z d2).1 h2)

end TDLean.Spectral.CDerivUnique
