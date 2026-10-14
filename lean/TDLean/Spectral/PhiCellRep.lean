/-
  TDLean.Spectral.PhiCellRep

  ORACLE: spectral-theory/PhiCellRep.v

  WHAT IS PROVED. All 9 Rocq results. For `Re s > 1`, with `ψ = Chebyshev.psi`,
  `gC s x = x^{−s}`, `gderivC s x = −s x^{−s−1}` and `Φ(s) = Σ Λ(n) n^{−s}`
  (`CVonMangoldtSeries.Phi`):
  * helpers `CUn_cv_ext`, `CUn_cv_shift1`, `Cpsum_ext`, `Cpsum_shift1`, `cellpos`, `cellle`;
  * `cell_incr_int`: `gC s (k+2) − gC s (k+1) = CgderivInt s (k+1) (k+2)` (FTC on a cell);
  * `phi_incr_rep`: `−Σ_{k≤M} ψ(k)(gC s (k+1) − gC s k) → Φ(s)`;
  * `phi_cellint_rep`: `−Σ_{k≤M} ψ(k+1) ∫_{k+1}^{k+2} gderivC s → Φ(s)`.
  Rocq's `CUn_cv` is stated as `Tendsto … atTop (𝓝 _)` (`CSeries.CUn_cv_iff`); the helpers
  `CUn_cv_ext`, `CUn_cv_shift1` are kept literally over `CSeries.CUn_cv`.

  MATHLIB IDENTIFICATIONS. `phi_cellint_rep_integral`: the cell integrals are mathlib's
  interval integrals `∫ x in (k+1)..(k+2), gderivC s x` (`CFTC.CgderivInt_eq_integral`);
  `phi_cellint_rep_neg_logDeriv`: the limit is `−ζ'(s)/ζ(s)` for `TDLean.Zeta.zetaSeries`
  (`CVonMangoldtSeries.Phi_eq_neg_logDeriv`).

  FINDINGS. All true as stated, none vacuous; `phi_incr_rep` is `CVonMangoldtIntegral`'s
  `phi_integral_rep` rewritten by `correction_cells`. The trailer's Newman identity
  `g(z) = Φ(z+1)/(z+1) − 1/z` is not proved in this file (only described).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CVonMangoldtIntegral

namespace TDLean.Spectral.PhiCellRep

open Complex Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.CZetaTerm (gC gderivC)
open TDLean.Spectral.CFTC (CgderivInt gC_FTC CgderivInt_eq_integral)
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.CSeries (Cpsum CUn_cv CUn_cv_iff Cpsum_eq)
open TDLean.Spectral.CVonMangoldtSeries (Phi)
open TDLean.Spectral.CAbelSummation (Cabel_correction)

/-- ORACLE: spectral-theory/PhiCellRep.v : CUn_cv_ext. -/
theorem CUn_cv_ext (u v : ℕ → ℂ) (l : ℂ) (h : ∀ n, u n = v n) (hu : CUn_cv u l) :
    CUn_cv v l := by
  rwa [← funext h]

/-- ORACLE: spectral-theory/PhiCellRep.v : CUn_cv_shift1. -/
theorem CUn_cv_shift1 (u : ℕ → ℂ) (l : ℂ) (hu : CUn_cv u l) : CUn_cv (fun k => u (k + 1)) l := by
  rw [CUn_cv_iff] at hu ⊢
  exact hu.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/PhiCellRep.v : Cpsum_ext. -/
theorem Cpsum_ext (f g : ℕ → ℂ) (N : ℕ) (h : ∀ k, f k = g k) : Cpsum f N = Cpsum g N := by
  rw [funext h]

/-- ORACLE: spectral-theory/PhiCellRep.v : Cpsum_shift1. -/
theorem Cpsum_shift1 (f : ℕ → ℂ) (M : ℕ) :
    Cpsum f (M + 1) = f 0 + Cpsum (fun k => f (k + 1)) M := by
  rw [Cpsum_eq, Cpsum_eq, sum_range_succ']; ring

/-- ORACLE: spectral-theory/PhiCellRep.v : cellpos. -/
theorem cellpos (k : ℕ) : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity

/-- ORACLE: spectral-theory/PhiCellRep.v : cellle. -/
theorem cellle (k : ℕ) : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
  exact_mod_cast (by omega : k + 1 ≤ k + 2)

/-- ORACLE: spectral-theory/PhiCellRep.v : cell_incr_int.
Each increment of `gC s` is the cell integral of `gderivC s`. -/
theorem cell_incr_int (s : ℂ) (k : ℕ) :
    gC s ((k + 2 : ℕ) : ℝ) - gC s ((k + 1 : ℕ) : ℝ)
      = CgderivInt s ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) (cellpos k) (cellle k) :=
  (gC_FTC s _ _ _ _).symm

/-- ORACLE: spectral-theory/PhiCellRep.v : phi_incr_rep.
`−Σ_{k≤M} ψ(k)(gC s (k+1) − gC s k) → Φ(s)` for `Re s > 1`. -/
theorem phi_incr_rep (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M => -Cpsum (fun k => ((psi k : ℝ) : ℂ)
        * (gC s ((k + 1 : ℕ) : ℝ) - gC s (k : ℝ))) M) atTop (𝓝 (Phi s)) := by
  refine (CVonMangoldtIntegral.phi_integral_rep s H).congr fun M => ?_
  rw [CVonMangoldtIntegral.correction_cells]

/-- ORACLE: spectral-theory/PhiCellRep.v : phi_cellint_rep.
`−Σ_{k≤M} ψ(k+1) ∫_{k+1}^{k+2} gderivC s → Φ(s)` (the ψ-weighted cell-integral form). -/
theorem phi_cellint_rep (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M => -Cpsum (fun k => ((psi (k + 1) : ℝ) : ℂ)
        * CgderivInt s ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) (cellpos k) (cellle k)) M)
      atTop (𝓝 (Phi s)) := by
  refine ((phi_incr_rep s H).comp (tendsto_add_atTop_nat 1)).congr fun M => ?_
  simp only [Function.comp_apply]
  rw [Cpsum_shift1]
  simp only [ChebyshevBound.psi_0, ofReal_zero, zero_mul, zero_add]
  congr 1
  refine Cpsum_ext _ _ _ fun k => ?_
  rw [← cell_incr_int]

/-- The cell integrals as mathlib interval integrals. -/
theorem phi_cellint_rep_integral (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M => -∑ k ∈ range (M + 1), ((psi (k + 1) : ℝ) : ℂ)
        * ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), gderivC s x) atTop (𝓝 (Phi s)) := by
  refine (phi_cellint_rep s H).congr fun M => ?_
  rw [Cpsum_eq]
  simp only [CgderivInt_eq_integral]

/-- The limit is `−ζ'(s)/ζ(s)`. -/
theorem phi_cellint_rep_neg_logDeriv (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M => -∑ k ∈ range (M + 1), ((psi (k + 1) : ℝ) : ℂ)
        * ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), gderivC s x) atTop
      (𝓝 (-deriv TDLean.Zeta.zetaSeries s / TDLean.Zeta.zetaSeries s)) := by
  rw [← CVonMangoldtSeries.Phi_eq_neg_logDeriv s H]
  exact phi_cellint_rep_integral s H

end TDLean.Spectral.PhiCellRep
