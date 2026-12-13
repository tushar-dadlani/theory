/-
  TDLean.Audit.SpectralZerosMathlib -- the critical-line zeros of wave §3.14a, read off for
  mathlib's `riemannZeta`.

  The Spectral zeros (`FirstZero`, `NineZeros`, …) are zeros of `XiC = TDLean.FE.xi` and of the
  repository's from-scratch `ζ = TDLean.Zeta.zetaCont`. Mathlib's `riemannZeta` is banned
  outside `TDLean/Audit/` (LEDGER §1), so the transfer lives here: through
  `BridgeMathlibRH.zetaCont_eq_riemannZeta` (the two functions agree on `Re s > 0`, `s ≠ 1`),
  every one of those zeros is a zero of mathlib's `riemannZeta` on the critical line. This is
  a check that the objects are the standard ones; nothing here bears on RH.
-/
import TDLean.Audit.BridgeMathlibRH
import TDLean.Spectral.NineZeros

namespace TDLean.Audit.SpectralZerosMathlib

open Complex

/-- A zero of the repository's `ζ` at `½ + it` is a zero of mathlib's `riemannZeta`. -/
theorem riemannZeta_crit_of_zetaCont (t : ℝ) (h : TDLean.Zeta.zetaCont (1 / 2 + t * I) = 0) :
    riemannZeta (1 / 2 + t * I) = 0 := by
  have hre : (1 / 2 + t * I : ℂ).re = 1 / 2 := by simp
  have h1 : (1 / 2 + t * I : ℂ) ≠ 1 := fun h1 => by
    have := congrArg Complex.re h1; rw [hre] at this; norm_num at this
  rw [← BridgeMathlibRH.zetaCont_eq_riemannZeta _ (by rw [hre]; norm_num) h1]
  exact h

/-- **A nontrivial zero of mathlib's `riemannZeta` on the critical line**: some `10 < t < 16`
has `riemannZeta (½ + it) = 0` (the Rocq `FirstZero.first_zero_exists`, transported). -/
theorem riemannZeta_first_zero :
    ∃ t : ℝ, (10 < t ∧ t < 16) ∧ riemannZeta (1 / 2 + t * I) = 0 := by
  obtain ⟨t, ht, -, -, hz, -⟩ := TDLean.Spectral.FirstZero.first_zero_exists_zeta
  exact ⟨t, ht, riemannZeta_crit_of_zetaCont t hz⟩

/-- **At least nine distinct `t ∈ (10, 49)` with `riemannZeta (½ + it) = 0`** (mathlib's ζ),
from `NineZeros.nine_le_encard_zeros_10_49`. A lower bound only. -/
theorem riemannZeta_nine_le_encard :
    9 ≤ {t : ℝ | t ∈ Set.Ioo (10 : ℝ) 49 ∧ riemannZeta (1 / 2 + t * I) = 0}.encard := by
  refine le_trans TDLean.Spectral.NineZeros.nine_le_encard_zeros_10_49 (Set.encard_le_encard ?_)
  rintro t ⟨ht, hz⟩
  exact ⟨ht, riemannZeta_crit_of_zetaCont t hz⟩

end TDLean.Audit.SpectralZerosMathlib
