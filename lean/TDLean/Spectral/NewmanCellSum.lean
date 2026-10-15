/-
  TDLean.Spectral.NewmanCellSum

  ORACLE: spectral-theory/NewmanCellSum.v

  WHAT THE ROCQ FILE PROVES. The honest truncated transform `LTN` of Newman's
  `f(t) = ψ(eᵗ)e⁻ᵗ − 1` (`NewmanTransform.LTN`) equals NewmanIdentity's cell sums:
  `LTN z 0 (log(M+2)) = StepSum z M − OneSum z M` (`LTN_stepsum`). On each open cell
  `(log(k+1), log(k+2))`, `ψ(eᵗ) = ψ(k+1)` is constant, so
  `f(t)e^{−zt} = ψ(k+1)e^{−(z+1)t} − e^{−zt}` (`lintN_cell_id`, via `cexpzt_shift`), and the
  cell integral splits into the `k`-th summands of `StepSum` and `OneSum` (`LTN_cell`); then
  induction on `M` with Chasles (`NewmanTransform.LTN_split`). Helpers: `LTN_endpoint`,
  `ln_SS_nonneg`, `ln_SS_mono`. All 7 Rocq results are ported.

  TRANSCRIPTION. `cexpzt z t = exp (z t)`, `Copp (Cadd z C1)` is `−(z + 1)`, `psi (S k)` is
  `Chebyshev.psi (k + 1)`, `INR (S k)` is `((k + 1 : ℕ) : ℝ)`, `Cintf` is `CIntegral2.Cintf`
  (`= ∫` for continuous integrands); the open-cell rewriting `CintfD_ext_open` is done with
  mathlib's `intervalIntegral.integral_congr_ae` (`integral_congr_open`).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `stepsum_eq_gT`: `StepSum z M − OneSum z M = TDLean.Newman.gT fNewmanC (log(M+2)) z`, Newman's
    truncated Laplace transform of the repository's `TDLean.PNT.fNewmanC`; so
    `NewmanIdentity.newman_identity` is a statement about `gT` along `T = log(M+2)`.

  FINDINGS. All true, none vacuous. `LTN_stepsum` also follows directly from
  `NewmanTransform.LTN_eq` and `NewmanIdentity.StepSum_sub_OneSum_eq` (both sides are
  `∫₀^{log(M+2)} f(t) e^{−zt} dt`); no hypothesis on `z` is needed.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.NewmanTransform
import TDLean.Spectral.NewmanIdentity
import TDLean.Spectral.PiecewiseTransform

namespace TDLean.Spectral.NewmanCellSum

open Complex MeasureTheory Set
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.CExpKernel (cexpzt Ccont_cexpzt)
open TDLean.Spectral.CIntegral2 (Cintf Cintf_eq Ccont_iff)
open TDLean.Spectral.CIntegralD (CintfD_eq)
open TDLean.Spectral.NewmanTransform (LTN lintN nfC LTN_split)
open TDLean.Spectral.NewmanIdentity (StepSum OneSum)

/-- ORACLE: spectral-theory/NewmanCellSum.v : cexpzt_shift. `e^{−(z+1)t} = e^{−t} e^{−zt}`. -/
theorem cexpzt_shift (z : ℂ) (t : ℝ) :
    cexpzt (-(z + 1)) t = ((Real.exp (-t) : ℝ) : ℂ) * cexpzt (-z) t := by
  rw [cexpzt, cexpzt, ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- ORACLE: spectral-theory/NewmanCellSum.v : lintN_cell_id.
On the open cell `(log(k+1), log(k+2))`: `f(t)e^{−zt} = ψ(k+1)e^{−(z+1)t} − e^{−zt}`. -/
theorem lintN_cell_id (z : ℂ) (k : ℕ) (t : ℝ)
    (Ht : Real.log ((k + 1 : ℕ) : ℝ) < t ∧ t < Real.log ((k + 2 : ℕ) : ℝ)) :
    lintN z t = ((psi (k + 1) : ℝ) : ℂ) * cexpzt (-(z + 1)) t - cexpzt (-z) t := by
  have Hpsi : ChebyshevPsiR.psiR (Real.exp t) = psi (k + 1) :=
    PiecewiseTransform.psiRexp_const_cell (k + 1) t (by omega) Ht
  have Hex : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [cexpzt_shift, lintN, nfC, NewmanTransform.nf_closed_form, Hpsi, Real.exp_neg]
  push_cast
  field_simp

/-- Two functions agreeing on the open interval `(a, b)`, `a ≤ b`, have the same integral. -/
theorem integral_congr_open (f g : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (heq : ∀ t, a < t → t < b → f t = g t) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  have hb : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b := by
    rw [ae_iff]; simp [measure_singleton]
  refine intervalIntegral.integral_congr_ae' ?_ ?_
  · filter_upwards [hb] with x hxb hx
    exact heq x hx.1 (lt_of_le_of_ne hx.2 hxb)
  · exact Filter.Eventually.of_forall fun x hx => absurd (hx.1.trans_le (hx.2.trans hab))
      (lt_irrefl b)

/-- ORACLE: spectral-theory/NewmanCellSum.v : ln_SS_mono. `log(k+1) ≤ log(k+2)`. -/
theorem ln_SS_mono (k : ℕ) : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
  Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ k + 2))

/-- ORACLE: spectral-theory/NewmanCellSum.v : ln_SS_nonneg. `0 ≤ log(k+1)`. -/
theorem ln_SS_nonneg (k : ℕ) : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 1))

/-- ORACLE: spectral-theory/NewmanCellSum.v : LTN_cell. The cell integral:
`∫_{log(k+1)}^{log(k+2)} f e^{−z·} = ψ(k+1) ∫ e^{−(z+1)·} − ∫ e^{−z·}`. -/
theorem LTN_cell (z : ℂ) (k : ℕ) (Hk : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ))
    (Hkk : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ)) :
    LTN z (Real.log ((k + 1 : ℕ) : ℝ)) (Real.log ((k + 2 : ℕ) : ℝ)) Hk Hkk
      = ((psi (k + 1) : ℝ) : ℂ) * Cintf (fun t => cexpzt (-(z + 1)) t)
          (Real.log ((k + 1 : ℕ) : ℝ)) (Real.log ((k + 2 : ℕ) : ℝ))
        - Cintf (fun t => cexpzt (-z) t)
          (Real.log ((k + 1 : ℕ) : ℝ)) (Real.log ((k + 2 : ℕ) : ℝ)) := by
  have h1 : IntervalIntegrable (fun t => ((psi (k + 1) : ℝ) : ℂ) * cexpzt (-(z + 1)) t) volume
      (Real.log ((k + 1 : ℕ) : ℝ)) (Real.log ((k + 2 : ℕ) : ℝ)) :=
    (continuous_const.mul (Ccont_cexpzt _)).intervalIntegrable _ _
  rw [LTN, CintfD_eq, Cintf_eq ((Ccont_iff _).2 (Ccont_cexpzt _)),
    Cintf_eq ((Ccont_iff _).2 (Ccont_cexpzt _)),
    integral_congr_open _ (fun t => ((psi (k + 1) : ℝ) : ℂ) * cexpzt (-(z + 1)) t
      - cexpzt (-z) t) _ _ Hkk fun t h1 h2 => lintN_cell_id z k t ⟨h1, h2⟩,
    intervalIntegral.integral_sub h1 ((Ccont_cexpzt (-z)).intervalIntegrable _ _)]
  congr 1
  exact intervalIntegral.integral_const_mul _ _

/-- ORACLE: spectral-theory/NewmanCellSum.v : LTN_endpoint. -/
theorem LTN_endpoint (z : ℂ) (a a' b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Ha' : 0 ≤ a')
    (Hab' : a' ≤ b) (Heq : a = a') : LTN z a b Ha Hab = LTN z a' b Ha' Hab' := by
  subst Heq; rfl

/-- ORACLE: spectral-theory/NewmanCellSum.v : LTN_stepsum.
**`LTN z 0 (log(M+2)) = StepSum z M − OneSum z M`**, every `z`. -/
theorem LTN_stepsum (z : ℂ) (M : ℕ) (H0 : (0 : ℝ) ≤ 0)
    (HT : (0 : ℝ) ≤ Real.log ((M + 2 : ℕ) : ℝ)) :
    LTN z 0 (Real.log ((M + 2 : ℕ) : ℝ)) H0 HT = StepSum z M - OneSum z M := by
  induction M with
  | zero =>
    have Hln1 : (0 : ℝ) = Real.log ((0 + 1 : ℕ) : ℝ) := by simp
    rw [LTN_endpoint z 0 _ _ H0 HT (ln_SS_nonneg 0) (ln_SS_mono 0) Hln1, LTN_cell]
    rfl
  | succ M IH =>
    have HTm : (0 : ℝ) ≤ Real.log ((M + 2 : ℕ) : ℝ) := ln_SS_nonneg (M + 1)
    have Hkk := ln_SS_mono (M + 1)
    rw [← LTN_split z 0 _ _ H0 HTm HTm Hkk HT, IH HTm, LTN_cell]
    simp only [StepSum, OneSum, CSeries.Cpsum]
    ring

/-! ## Beyond Rocq -/

/-- `StepSum z M − OneSum z M` is Newman's truncated transform
`TDLean.Newman.gT fNewmanC (log(M+2)) z = ∫₀^{log(M+2)} f(t) e^{−zt} dt`. -/
theorem stepsum_eq_gT (z : ℂ) (M : ℕ) :
    StepSum z M - OneSum z M
      = TDLean.Newman.gT TDLean.PNT.fNewmanC (Real.log ((M + 2 : ℕ) : ℝ)) z := by
  rw [← LTN_stepsum z M le_rfl (ln_SS_nonneg (M + 1)), NewmanTransform.LTN_eq_gT]

end TDLean.Spectral.NewmanCellSum
