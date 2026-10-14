/-
  TDLean.Spectral.NewmanPhiTerm

  ORACLE: spectral-theory/NewmanPhiTerm.v

  WHAT IS PROVED. Both Rocq results. `Cpsum_scal_l` (a constant factors out of a partial sum)
  and **`newman_phi_term`**: for `Re s > 1`, with `ψ = Chebyshev.psi` and
  `Φ(s) = Σ Λ(n) n^{−s}` (`CVonMangoldtSeries.Phi`),
  `s · Σ_{k≤M} ψ(k+1) ∫_{log(k+1)}^{log(k+2)} e^{−st} dt → Φ(s)` as `M → ∞`.
  The proof is Rocq's: each cell integral `∫_{k+1}^{k+2} −s u^{−s−1} du` is
  `−s ∫_{log(k+1)}^{log(k+2)} e^{−st} dt` (`FusionIntegral.CgderivInt_Laplace`), fed into
  `PhiCellRep.phi_cellint_rep`. Rocq's `CUn_cv` is `Tendsto … atTop (𝓝 _)`
  (`CSeries.CUn_cv_iff`); `Cintf` of the continuous kernel is the interval integral.

  BEYOND ROCQ (mathlib identifications).
  * `newman_phi_term_integral`: the same with `∫ t in log(k+1)..log(k+2), exp (−s t)`.
  * `newman_phi_term_laplace`: the cells assemble into ONE Laplace integral of the step
    function `t ↦ ψ(e^t)` (`ψ = TDLean.PNT.psi`):
    `s ∫_0^{log(M+2)} ψ(e^t) e^{−st} dt → Φ(s)`.
  * `newman_phi_term_neg_logDeriv`: the limit is `−ζ'(s)/ζ(s)` (`TDLean.Zeta.zetaSeries`).

  FINDINGS. True as stated, not vacuous. As the header says, this is only the `Φ(s)/s` term:
  Newman's identity `g(z) = Φ(z+1)/(z+1) − 1/z`, the contour estimate and the Tauberian step
  are not in this file. The convergence is along `M → ∞` (upper limits `log(M+2)`), not
  `T → ∞` through all reals. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FusionIntegral
import TDLean.Spectral.PhiCellRep
import TDLean.Spectral.CVonMangoldtAbel

namespace TDLean.Spectral.NewmanPhiTerm

open Complex Finset Filter Topology MeasureTheory
open TDLean.Spectral.Chebyshev (psi psi_eq_PNT_psi)
open TDLean.Spectral.CSeries (Cpsum Cpsum_eq)
open TDLean.Spectral.CVonMangoldtSeries (Phi)
open TDLean.Spectral.CExpKernel (cexpzt Ccont_cexpzt)
open TDLean.Spectral.CIntegral2 (Cintf Cintf_eq)
open TDLean.Spectral.PhiCellRep (cellpos cellle phi_cellint_rep)

/-- ORACLE: spectral-theory/NewmanPhiTerm.v : Cpsum_scal_l. -/
theorem Cpsum_scal_l (a : ℕ → ℂ) (k : ℂ) (N : ℕ) :
    Cpsum (fun n => k * a n) N = k * Cpsum a N := by
  rw [Cpsum_eq, Cpsum_eq, mul_sum]

/-- ORACLE: spectral-theory/NewmanPhiTerm.v : newman_phi_term.
For `Re s > 1`: `s · Σ_{k≤M} ψ(k+1) ∫_{log(k+1)}^{log(k+2)} e^{−st} dt → Φ(s)`. -/
theorem newman_phi_term (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M => s * Cpsum (fun k => ((psi (k + 1) : ℝ) : ℂ)
        * Cintf (fun t => cexpzt (-s) t) (Real.log ((k + 1 : ℕ) : ℝ))
            (Real.log ((k + 2 : ℕ) : ℝ))) M) atTop (𝓝 (Phi s)) := by
  refine (phi_cellint_rep s H).congr fun M => ?_
  rw [← Cpsum_scal_l, ← neg_one_mul, ← Cpsum_scal_l]
  refine PhiCellRep.Cpsum_ext _ _ _ fun k => ?_
  rw [FusionIntegral.CgderivInt_Laplace]
  ring

/-- `newman_phi_term` with mathlib's interval integral and `exp`. -/
theorem newman_phi_term_integral (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M => s * ∑ k ∈ range (M + 1), ((psi (k + 1) : ℝ) : ℂ)
        * ∫ t in Real.log ((k + 1 : ℕ) : ℝ)..Real.log ((k + 2 : ℕ) : ℝ), exp (-s * t))
      atTop (𝓝 (Phi s)) := by
  refine (newman_phi_term s H).congr fun M => ?_
  rw [Cpsum_eq]
  simp only [Cintf_eq ((CIntegral2.Ccont_iff _).2 (Ccont_cexpzt (-s)))]
  rfl

/-- On the cell `[log(k+1), log(k+2))`, `ψ(e^t) = ψ(k+1)`. -/
theorem psi_exp_cell (k : ℕ) (t : ℝ) (h1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ t)
    (h2 : t < Real.log ((k + 2 : ℕ) : ℝ)) : TDLean.PNT.psi (Real.exp t) = psi (k + 1) := by
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  refine CVonMangoldtAbel.PNT_psi_cell k _ ?_ ?_
  · have := Real.exp_le_exp.2 h1
    rw [Real.exp_log hk1] at this; push_cast at this; exact this
  · have := Real.exp_lt_exp.2 h2
    rw [Real.exp_log hk2] at this; push_cast at this; exact this

theorem log_cell_le (k : ℕ) : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
  Real.log_le_log (by positivity) (cellle k)

/-- A cell of the Laplace integral of `ψ(e^t)`. -/
theorem integral_exp_cell (s : ℂ) (k : ℕ) :
    (∫ t in Real.log ((k + 1 : ℕ) : ℝ)..Real.log ((k + 2 : ℕ) : ℝ),
        (TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-s * t))
      = ((psi (k + 1) : ℝ) : ℂ)
        * ∫ t in Real.log ((k + 1 : ℕ) : ℝ)..Real.log ((k + 2 : ℕ) : ℝ), exp (-s * t) := by
  refine (intervalIntegral.integral_congr_ae ?_).trans
    (intervalIntegral.integral_const_mul (((psi (k + 1) : ℝ) : ℂ)) _)
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ Real.log ((k + 2 : ℕ) : ℝ) := by
    rw [ae_iff]; simp
  filter_upwards [hne] with t ht hmem
  rw [Set.uIoc_of_le (log_cell_le k)] at hmem
  rw [psi_exp_cell k t hmem.1.le (lt_of_le_of_ne hmem.2 ht)]

theorem intervalIntegrable_exp_cell (s : ℂ) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ => (TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-s * t)) volume
      (Real.log ((k + 1 : ℕ) : ℝ)) (Real.log ((k + 2 : ℕ) : ℝ)) := by
  have hc : IntervalIntegrable (fun t : ℝ => ((psi (k + 1) : ℝ) : ℂ) * exp (-s * t))
      volume (Real.log ((k + 1 : ℕ) : ℝ)) (Real.log ((k + 2 : ℕ) : ℝ)) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  refine hc.congr_ae ?_
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ Real.log ((k + 2 : ℕ) : ℝ) := by
    rw [ae_iff]; simp
  rw [Set.uIoc_of_le (log_cell_le k)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t hmem ht
  rw [psi_exp_cell k t hmem.1.le (lt_of_le_of_ne hmem.2 ht)]

/-- **The Laplace form** (beyond Rocq): for `Re s > 1`,
`s ∫_0^{log(M+2)} ψ(e^t) e^{−st} dt → Φ(s)`, `ψ = TDLean.PNT.psi`. -/
theorem newman_phi_term_laplace (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M : ℕ => s * ∫ t in (0 : ℝ)..Real.log ((M + 2 : ℕ) : ℝ),
        (TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-s * t)) atTop (𝓝 (Phi s)) := by
  refine (newman_phi_term_integral s H).congr fun M => ?_
  have hint := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t : ℝ => (TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-s * t))
    (a := fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ)) (n := M + 1) (fun k _ => by
      simpa [add_assoc, one_add_one_eq_two] using intervalIntegrable_exp_cell s k)
  simp only [zero_add, Nat.cast_one, Real.log_one] at hint
  rw [show M + 1 + 1 = M + 2 by omega] at hint
  rw [← hint]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← integral_exp_cell s k]

/-- The limit is `−ζ'(s)/ζ(s)` (`TDLean.Zeta.zetaSeries`). -/
theorem newman_phi_term_neg_logDeriv (s : ℂ) (H : 1 < s.re) :
    Tendsto (fun M : ℕ => s * ∫ t in (0 : ℝ)..Real.log ((M + 2 : ℕ) : ℝ),
        (TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-s * t)) atTop
      (𝓝 (-deriv TDLean.Zeta.zetaSeries s / TDLean.Zeta.zetaSeries s)) := by
  rw [← CVonMangoldtSeries.Phi_eq_neg_logDeriv s H]
  exact newman_phi_term_laplace s H

end TDLean.Spectral.NewmanPhiTerm
