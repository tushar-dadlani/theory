/-
  TDLean.Spectral.NewmanIdentity

  ORACLE: spectral-theory/NewmanIdentity.v

  WHAT IS PROVED. Newman's transform identity in Rocq's cell form (`newman_identity`): for
  `Re z > 0`, with `StepSum M = Σ_{k≤M} ψ(k+1) ∫_{log(k+1)}^{log(k+2)} e^{−(z+1)t} dt` and
  `OneSum M = Σ_{k≤M} ∫_{log(k+1)}^{log(k+2)} e^{−zt} dt`,
  `StepSum M − OneSum M → Φ(z+1)/(z+1) − 1/z` as `M → ∞`. Helpers: `Un_cv_ext'`, `CV_minus_C`
  (limits of differences), `cv_infty_ln_INR` (`log(M+2) → ∞`), `OneSum_reduce`
  (`OneSum M = (e^{−z log(M+2)} − 1)/(−z)`), `OneSum_cv` (`OneSum → 1/z`). All 6 Rocq results
  and the definitions `StepSum`, `OneSum` are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `CUn_cv` is `CSeries.CUn_cv` (`Tendsto`, `CUn_cv_iff`),
  `Un_cv`/`cv_infty` are `CoqReals`'s, `Cpsum` is `CSeries.Cpsum` (`Σ_{i ≤ M}`), `Cintf` is
  `CIntegral2.Cintf` (`= ∫` for continuous integrands), `cexpzt z t = exp (z t)`, `psi` is
  `Chebyshev.psi`, `Phi` is `CVonMangoldtSeries.Phi = Σ Λ(n) n^{−s}` (no proof argument, so
  Rocq's `H1 : 1 < Re (z+1)` disappears), `INR (S (S M))` is `((M + 2 : ℕ) : ℝ)`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `StepSum M − OneSum M` is the truncated Laplace
  transform `∫_0^{log(M+2)} (ψ(e^t) e^{−t} − 1) e^{−zt} dt` of Newman's
  `f(t) = ψ(e^t)e^{−t} − 1` (`StepSum_sub_OneSum_eq`, `ψ = TDLean.PNT.psi`), so
  `newman_identity` is `NewmanG.newman_g_cv`; with `Φ = −ζ'/ζ` (`Phi_eq_neg_logDeriv`) the
  limit is `−ζ'(z+1)/((z+1) ζ(z+1)) − 1/z` (`newman_identity_neg_logDeriv`,
  `ζ = TDLean.Zeta.zetaSeries`).

  FINDINGS. True as stated, not vacuous. `newman_identity` is the identity of the truncated
  transforms in the half-plane `Re z > 0` of absolute convergence: the closing comment's
  "analytic continuation to `Re z ≥ 0`" is not proved here (no statement at `Re z = 0`), nor
  the contour estimate or the Tauberian step; the complete Newman proof of the PNT is
  `TDLean.Newman.*`/`TDLean.PNT.*`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.NewmanG
import TDLean.Spectral.LaplacePhi
import TDLean.Spectral.CellAdditivity
import TDLean.Spectral.CoqReals

namespace TDLean.Spectral.NewmanIdentity

open Complex Finset Filter Topology MeasureTheory
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.CSeries (Cpsum Cpsum_eq CUn_cv CUn_cv_iff)
open TDLean.Spectral.CVonMangoldtSeries (Phi)
open TDLean.Spectral.CExpKernel (cexpzt Ccont_cexpzt)
open TDLean.Spectral.CIntegral2 (Cintf Cintf_eq Ccont_iff)
open TDLean.Spectral.CoqReals (Un_cv cv_infty)

/-- ORACLE: spectral-theory/NewmanIdentity.v : Un_cv_ext'. -/
theorem Un_cv_ext' (u v : ℕ → ℝ) (l : ℝ) (heq : ∀ n, u n = v n) (hu : Un_cv u l) :
    Un_cv v l := by
  have : u = v := funext heq
  exact this ▸ hu

/-- ORACLE: spectral-theory/NewmanIdentity.v : CV_minus_C. -/
theorem CV_minus_C (u v : ℕ → ℂ) (lu lv : ℂ) (hu : CUn_cv u lu) (hv : CUn_cv v lv) :
    CUn_cv (fun n => u n - v n) (lu - lv) := by
  rw [CUn_cv_iff] at *; exact hu.sub hv

/-- `log(M+2) → ∞` (mathlib form). -/
theorem tendsto_log_add_two :
    Tendsto (fun M : ℕ => Real.log ((M + 2 : ℕ) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))

/-- ORACLE: spectral-theory/NewmanIdentity.v : cv_infty_ln_INR. `log(M+2) → ∞`. -/
theorem cv_infty_ln_INR : cv_infty fun M : ℕ => Real.log ((M + 2 : ℕ) : ℝ) :=
  (CoqReals.cv_infty_iff _).2 tendsto_log_add_two

section Identity

variable (z : ℂ)

/-- ORACLE: spectral-theory/NewmanIdentity.v : StepSum.
`Σ_{k≤M} ψ(k+1) ∫_{log(k+1)}^{log(k+2)} e^{−(z+1)t} dt`. -/
noncomputable def StepSum (M : ℕ) : ℂ :=
  Cpsum (fun k => ((psi (k + 1) : ℝ) : ℂ)
    * Cintf (fun t => cexpzt (-(z + 1)) t) (Real.log ((k + 1 : ℕ) : ℝ))
        (Real.log ((k + 2 : ℕ) : ℝ))) M

/-- ORACLE: spectral-theory/NewmanIdentity.v : OneSum.
`Σ_{k≤M} ∫_{log(k+1)}^{log(k+2)} e^{−zt} dt`. -/
noncomputable def OneSum (M : ℕ) : ℂ :=
  Cpsum (fun k => Cintf (fun t => cexpzt (-z) t) (Real.log ((k + 1 : ℕ) : ℝ))
    (Real.log ((k + 2 : ℕ) : ℝ))) M

/-- `OneSum M = ∫_0^{log(M+2)} e^{−zt} dt` (cell additivity). -/
theorem OneSum_eq_integral (M : ℕ) :
    OneSum z M = ∫ t in (0 : ℝ)..Real.log ((M + 2 : ℕ) : ℝ), cexpzt (-z) t := by
  rw [OneSum, Cpsum_eq, CellAdditivity.logpart_additive _ (Ccont_cexpzt (-z)) M]
  simp only [Cintf_eq ((Ccont_iff _).2 (Ccont_cexpzt (-z)))]

/-- `StepSum M = ∫_0^{log(M+2)} ψ(e^t) e^{−(z+1)t} dt` (`ψ = TDLean.PNT.psi`). -/
theorem StepSum_eq_integral (M : ℕ) :
    StepSum z M = ∫ t in (0 : ℝ)..Real.log ((M + 2 : ℕ) : ℝ),
      (TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-(z + 1) * t) := by
  have hint := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t : ℝ => (TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-(z + 1) * t))
    (a := fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ)) (n := M + 1) (fun k _ => by
      simpa [add_assoc, one_add_one_eq_two] using
        NewmanPhiTerm.intervalIntegrable_exp_cell (z + 1) k)
  simp only [zero_add, Nat.cast_one, Real.log_one] at hint
  rw [show M + 1 + 1 = M + 2 by omega] at hint
  rw [← hint, StepSum, Cpsum_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [NewmanPhiTerm.integral_exp_cell (z + 1) k,
    Cintf_eq ((Ccont_iff _).2 (Ccont_cexpzt _))]
  rfl

/-- `StepSum M − OneSum M` is the truncated Laplace transform of Newman's
`f(t) = ψ(e^t) e^{−t} − 1`. -/
theorem StepSum_sub_OneSum_eq (M : ℕ) :
    StepSum z M - OneSum z M = ∫ t in (0 : ℝ)..Real.log ((M + 2 : ℕ) : ℝ),
      ((TDLean.PNT.psi (Real.exp t) : ℂ) * exp (-(t : ℂ)) - 1) * exp (-z * t) := by
  rw [StepSum_eq_integral, OneSum_eq_integral, ← intervalIntegral.integral_sub
    (NewmanG.intervalIntegrable_psi_exp (z + 1) M)
    ((Ccont_cexpzt (-z)).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [cexpzt]
  rw [sub_mul, mul_assoc, ← Complex.exp_add, one_mul]
  congr 3
  ring

/-- ORACLE: spectral-theory/NewmanIdentity.v : OneSum_reduce.
`OneSum M = (e^{−z log(M+2)} − 1)/(−z)` (for `Re z > 0`; `z ≠ 0` suffices). -/
theorem OneSum_reduce (Hz : 0 < z.re) (M : ℕ) :
    OneSum z M = (cexpzt (-z) (Real.log ((M + 2 : ℕ) : ℝ)) - 1) * (-z)⁻¹ := by
  rw [OneSum_eq_integral]
  exact LaplacePhi.Cint_cexpzt_all z (LaplacePhi.z_ne0 z Hz) _

/-- ORACLE: spectral-theory/NewmanIdentity.v : OneSum_cv. `OneSum M → 1/z` for `Re z > 0`. -/
theorem OneSum_cv (Hz : 0 < z.re) : CUn_cv (OneSum z) z⁻¹ := by
  rw [CUn_cv_iff, ← one_div]
  exact (NewmanG.integral_exp_neg_tendsto z Hz).congr fun M =>
    (OneSum_eq_integral z M).symm

/-- ORACLE: spectral-theory/NewmanIdentity.v : newman_identity.
**Newman's transform identity**, cell form: for `Re z > 0`,
`StepSum M − OneSum M → (z+1)⁻¹ Φ(z+1) − z⁻¹`. -/
theorem newman_identity (Hz : 0 < z.re) :
    CUn_cv (fun M => StepSum z M - OneSum z M) ((z + 1)⁻¹ * Phi (z + 1) - z⁻¹) := by
  have H1 : 1 < (z + 1).re := by simp; linarith
  exact CV_minus_C _ _ _ _ ((CUn_cv_iff _ _).2 (NewmanG.step_transform_cv (z + 1) H1))
    (OneSum_cv z Hz)

/-- `newman_identity` with `Φ = −ζ'/ζ`: the limit is `−ζ'(z+1)/ζ(z+1)/(z+1) − 1/z`
(`ζ = TDLean.Zeta.zetaSeries`), for `Re z > 0`. -/
theorem newman_identity_neg_logDeriv (Hz : 0 < z.re) :
    Tendsto (fun M => StepSum z M - OneSum z M) atTop
      (𝓝 (-deriv TDLean.Zeta.zetaSeries (z + 1) / TDLean.Zeta.zetaSeries (z + 1) / (z + 1)
        - 1 / z)) := by
  refine (NewmanG.newman_g_cv_neg_logDeriv z Hz).congr fun M => ?_
  exact (StepSum_sub_OneSum_eq z M).symm

end Identity

end TDLean.Spectral.NewmanIdentity
