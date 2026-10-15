/-
  TDLean.Spectral.GammaC

  ORACLE: spectral-theory/GammaC.v

  WHAT IS PROVED. Both Rocq theorems and the definition. `GammaC z = gnearCt z + gtailC z`
  (near-0 piece, total wrapper `0` off `Re z > 0`, plus the entire tail piece):
  * `GammaC_entire`: for `Re z > 0`, `GammaC` is complex-differentiable at `z` with derivative
    `dgnearC z + dgtailC z` (`Holomorphic.is_Cderiv`, Rocq's `Cderiv_add` of
    `GammaNearCHolo.gnearC_entire` and `GammaTailC.gtailC_entire`);
  * `GammaC_agree`: `GammaC s = Gam s` for real `s > 0`.

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `RtoC` the cast, `Cadd` is `+`, `is_Cderiv` is
  `Holomorphic.is_Cderiv` (`↔ HasDerivAt`, exact). Rocq's `dgnearC z Hz` and `Gam s Hs` carry
  witnesses; the Lean `dgnearC z`, `Gam s` do not.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * **`GammaC_eq_Gamma`**: `GammaC z = Complex.Gamma z` for `Re z > 0`; `GammaC_eqOn`.
  * `hasDerivAt_GammaC`, `differentiableOn_GammaC`; `GammaC_agree_Gamma`: `GammaC s = Γ(s)`
    (mathlib's `Real.Gamma`) for real `s > 0`.

  FINDINGS. Both true, non-vacuous. `GammaC_entire` is misnamed: it is holomorphy on the open
  right half-plane only. `GammaC` is not Γ off that half-plane: for `Re z ≤ 0` it is the tail
  `gtailC z` alone (`GammaC_of_re_nonpos`), e.g. finite at `z = 0` where Γ has a pole.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaNearCHolo

namespace TDLean.Spectral.GammaC

open Filter Topology
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.GammaTailC (gtailC dgtailC gtailC_agree hasDerivAt_gtailC)
open TDLean.Spectral.GammaNearC (gnearC gnearC_agree)
open TDLean.Spectral.GammaNearCHolo (gnearCt gnearCt_val dgnearC gnearC_entire
  gnearCt_eventuallyEq)

set_option linter.dupNamespace false in
/-- ORACLE: spectral-theory/GammaC.v : GammaC. `gnearCt z + gtailC z`. -/
noncomputable def GammaC (z : ℂ) : ℂ := gnearCt z + gtailC z

/-- ORACLE: spectral-theory/GammaC.v : GammaC_entire.
For `Re z > 0`, `GammaC` has complex derivative `dgnearC z + dgtailC z` at `z`
(holomorphy on the right half-plane; the name "entire" is inherited). -/
theorem GammaC_entire (z : ℂ) (Hz : 0 < z.re) :
    Holomorphic.is_Cderiv GammaC z (dgnearC z + dgtailC z) := by
  rw [Holomorphic.is_Cderiv_iff_hasDerivAt]
  exact ((Holomorphic.is_Cderiv_iff_hasDerivAt _ _ _).1 (gnearC_entire z Hz)).add
    (hasDerivAt_gtailC z)

/-- ORACLE: spectral-theory/GammaC.v : GammaC_agree. `GammaC s = Gam s` for real `s > 0`. -/
theorem GammaC_agree (s : ℝ) (Hs : 0 < s) : GammaC (s : ℂ) = (Gam s : ℂ) := by
  have Hz : 0 < (s : ℂ).re := by simpa using Hs
  rw [GammaC, gnearCt_val _ Hz, gnearC_agree s Hs Hz, gtailC_agree, Gam,
    GammaReal.mellin]
  push_cast; rfl

/-! ## Beyond Rocq: `GammaC` is mathlib's `Complex.Gamma` on the right half-plane -/

/-- **`GammaC z = Γ(z)`** (mathlib's `Complex.Gamma`) for `Re z > 0`. -/
theorem GammaC_eq_Gamma (z : ℂ) (Hz : 0 < z.re) : GammaC z = Complex.Gamma z := by
  rw [GammaC, gnearCt_val _ Hz]; exact GammaNearC.gnearC_add_gtailC z Hz

/-- `GammaC = Γ` on `{Re z > 0}`. -/
theorem GammaC_eqOn : Set.EqOn GammaC Complex.Gamma {z : ℂ | 0 < z.re} :=
  fun z hz => GammaC_eq_Gamma z hz

/-- `HasDerivAt GammaC (dgnearC z + dgtailC z) z` for `Re z > 0`. -/
theorem hasDerivAt_GammaC (z : ℂ) (Hz : 0 < z.re) :
    HasDerivAt GammaC (dgnearC z + dgtailC z) z :=
  (Holomorphic.is_Cderiv_iff_hasDerivAt _ _ _).1 (GammaC_entire z Hz)

/-- `GammaC` is holomorphic on the right half-plane. -/
theorem differentiableOn_GammaC : DifferentiableOn ℂ GammaC {z : ℂ | 0 < z.re} :=
  fun z hz => (hasDerivAt_GammaC z hz).differentiableAt.differentiableWithinAt

/-- `GammaC s = Γ(s)` (mathlib's `Real.Gamma`) for real `s > 0`. -/
theorem GammaC_agree_Gamma (s : ℝ) (Hs : 0 < s) : GammaC (s : ℂ) = (Real.Gamma s : ℂ) := by
  rw [GammaC_agree s Hs, Gam_eq_Gamma s Hs]

/-- Off the half-plane `GammaC` is the tail alone (`gnearCt` is `0` there): it is not `Γ`. -/
theorem GammaC_of_re_nonpos (z : ℂ) (Hz : z.re ≤ 0) : GammaC z = gtailC z := by
  rw [GammaC, GammaNearCHolo.gnearCt, if_neg (not_lt.2 Hz), zero_add]

end TDLean.Spectral.GammaC
