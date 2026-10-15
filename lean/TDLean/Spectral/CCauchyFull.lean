/-
  TDLean.Spectral.CCauchyFull

  ORACLE: spectral-theory/CCauchyFull.v

  WHAT THE ROCQ FILE PROVES. One theorem, `cauchy_interior`: for `F` complex-differentiable
  everywhere, `F'(w) = dw`, `0 < R`, `|w| < R`,
    `∫₀^{2π} F(arc R u)(arc R u − w)⁻¹ arc' R u du = 2πi · F(w)`,
  by feeding the removable extension `rphi F w dw` (`CRemovableExt`) into the conditional
  formula `CCauchyInterior.cauchy_interior_cond`. Ported along the same route.

  MATHLIB IDENTIFICATIONS. `rphi F w dw = dslope F w` (`CRemovableExt.rphi_eq_dslope`); the
  loop is `∮ z in C(0, R), F z (z − w)⁻¹` (`CPathIntegral.pathint_arc_eq_circleIntegral`), and
  the formula is mathlib's `DiffContOnCl.circleIntegral_sub_inv_smul`
  (`cauchy_interior_circleIntegral`).

  FINDINGS. True as stated. The Rocq continuity witness `Hf` is not needed (Lean's `pathint`
  carries none). `Hdw` is redundant (`dw = deriv F w` exists by `HFhol`) and so is `0 < R`
  (it follows from `|w| < R`): `cauchy_interior_differentiable` needs only
  `Differentiable ℂ F` and `|w| < R`; `CCauchyInterior.cauchy_interior_pathint` needs only
  holomorphy on the open disc and continuity on its closure.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CCauchyInterior
import TDLean.Spectral.CRemovableExt

namespace TDLean.Spectral.CCauchyFull

open Complex Metric TDLean.Spectral.CPathIntegral TDLean.Spectral.CRemovableExt
  TDLean.Spectral.CCauchyInterior

/-- ORACLE: spectral-theory/CCauchyFull.v : cauchy_interior.
Cauchy's formula at an interior point for an entire `F`, via the removable extension `rphi`:
`∫₀^{2π} F(arc R u)(arc R u − w)⁻¹ arc' R u du = 2πi · F(w)`. -/
theorem cauchy_interior (F : ℂ → ℂ) (Rr : ℝ) (w dw : ℂ)
    (HFhol : ∀ z, ∃ d, HasDerivAt F d z) (Hdw : HasDerivAt F dw w)
    (HR : 0 < Rr) (HwR : ‖w‖ < Rr) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * (z - w)⁻¹) 0 (2 * Real.pi) =
      ⟨0, 2 * Real.pi⟩ * F w := by
  have Harc_ne : ∀ u, arc Rr u ≠ w := fun u h =>
    arc_minus_w_ne HR HwR u (sub_eq_zero.2 h)
  refine cauchy_interior_cond (R2 := Rr + 1) F (rphi F w dw) HR (by linarith) HwR
    (rphi_cc HFhol Hdw) (fun u => rphi_off _ (Harc_ne u))
    (fun z _ hz => rphi_holo_off HFhol z hz) (rphi_bd Hdw) (fun z _ => ?_)
  exact (CPtcontPath.ptcont_hyp_iff _ z).1 (rphi_ptcont HFhol Hdw z)

/-- Honest form: only `Differentiable ℂ F` and `|w| < R` (no `dw`, no `0 < R`). -/
theorem cauchy_interior_differentiable {F : ℂ → ℂ} {Rr : ℝ} {w : ℂ}
    (hF : Differentiable ℂ F) (HwR : ‖w‖ < Rr) :
    pathint (arc Rr) (arc' Rr) (fun z => F z * (z - w)⁻¹) 0 (2 * Real.pi) =
      ⟨0, 2 * Real.pi⟩ * F w :=
  cauchy_interior F Rr w (deriv F w) (fun z => ⟨_, (hF z).hasDerivAt⟩) (hF w).hasDerivAt
    (lt_of_le_of_lt (norm_nonneg w) HwR) HwR

/-- mathlib's form: `∮ z in C(0, R), F z (z − w)⁻¹ = 2πi F(w)` for entire `F`. -/
theorem cauchy_interior_circleIntegral' {F : ℂ → ℂ} {Rr : ℝ} {w : ℂ}
    (hF : Differentiable ℂ F) (HwR : ‖w‖ < Rr) :
    (∮ z in C(0, Rr), F z * (z - w)⁻¹) = 2 * Real.pi * I * F w :=
  cauchy_interior_circleIntegral hF.diffContOnCl HwR

end TDLean.Spectral.CCauchyFull
