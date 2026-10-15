/-
  TDLean.Spectral.NewmanTransform

  ORACLE: spectral-theory/NewmanTransform.v

  WHAT THE ROCQ FILE PROVES. For Newman's `f = nf` (`TintCoV.nf`, `ψ(eᵗ)e⁻ᵗ − 1`):
  * `cellwise_int_k`, `cellwise_integrable`: a function Riemann integrable on every
    sub-interval of a cell `[log N, log (N+1)]`, `N ≥ 1`, is Riemann integrable on every
    `[a, b] ⊆ [0, ∞)` (the gluing of `TintCoV.nf_int_k`, abstracted; `def`s producing the
    witness, Rocq's `Riemann_integrable` being a `Type`);
  * the integrand `lintN z t = nf t · e^{−zt}`: `Re_lintN`, `Im_lintN`, `Cmod_lintN`
    (`|lintN z t| = |nf t| e^{−Re z · t}`) and the witnesses `lintN_Re_int`, `lintN_Im_int`;
  * the truncated transform `LTN z a b = ∫ₐᵇ lintN z` (`CIntegralD.CintfD`) with `LTN_irrel`
    (proof irrelevance), `LTN_split` (Chasles);
  * `nf_closed_form` (`nf t = ψ(eᵗ)/eᵗ − 1`), `nf_bound` (`|nf t| ≤ Kup + 1`, `t ≥ 0`),
    `Cmod_lintN_bound` (`Re z ≥ 0`), `LTN_ML` (`|LTN| ≤ 2 (Kup + 1)(b − a)`).
  All 13 results and the 3 definitions are ported with the same statements.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `LTN_eq`: `LTN z a b = ∫ₐᵇ fNewman(t) e^{−zt} dt` (mathlib interval integral of the
    repository's `TDLean.PNT.fNewmanC`), every pair of witnesses; `LTN_eq_gT`:
    `LTN z 0 T = TDLean.Newman.gT fNewmanC T z` (Newman's truncated transform).
  * `LTN_tendsto_gNewman`: for `Re z > 0`, `LTN z 0 n → gNewman z` — the full Laplace
    transform `∫₀^∞ f e^{−zt}` is Newman's `g = (Φ⁻(z + 1) − 1)/(z + 1)`
    (`TDLean.PNT.gNewman_eq`), the object Newman's contour argument (done in
    `TDLean.Newman.*`/`TDLean.PNT.*`) continues to `Re z ≥ 0`.
  * `LTN_ML_sharp`: `|LTN| ≤ (Kup + 1)(b − a)` (the factor `2` is the Re/Im splitting).

  FINDINGS. All true, none vacuous. "Honest integral" is accurate: `LTN` is the Lebesgue
  (= Riemann) integral of the discontinuous integrand. Rocq's `Kup + 1` is not sharp
  (`−1 ≤ nf ≤ Kup − 1`), `nf_bound`'s hypothesis `t ≥ 0` is unused (true for all real `t`),
  and the factor `2` in `LTN_ML` is an artifact.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CExpKernel
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.ChebyshevPsiR
import TDLean.Spectral.PsiRIntegrable
import TDLean.Spectral.TintCoV
import TDLean.Spectral.CIntegralD
import TDLean.Spectral.RiemannSumGeneral
import TDLean.PNT.GNewman
import TDLean.Newman.Laplace

namespace TDLean.Spectral.NewmanTransform

open Real Filter Topology MeasureTheory Set TDLean.Spectral.RiemannInt
open TDLean.Spectral.ChebyshevPsiR (floorN psiR psiR_nonneg psiR_upper Kup_pos)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.PsiRIntegrable (tint Riemann_integrable_ext_open Riemann_integrable_chasles
  floorN_INR)
open TDLean.Spectral.TintCoV (nf hu hu_cont cont_exp2 nf_cell_eq floor_exp_ge1 cell_lo cell_hi
  split_point)
open TDLean.Spectral.CExpKernel (cexpzt Cmod_cexpzt Ccont_cexpzt)
open TDLean.Spectral.CIntegralD (CintfD CintfD_eq)

/-! ## The cell gluing, abstracted -/

/-- ORACLE: spectral-theory/NewmanTransform.v : cellwise_int_k.
Riemann integrability on every sub-interval of every cell `[log N, log (N+1)]`, `N ≥ 1`, gives
it on every `[a, b] ⊆ [0, ∞)` spanning at most `k` breakpoints (the witness). -/
noncomputable def cellwise_int_k (F : ℝ → ℝ)
    (Hcell : ∀ (N : ℕ) (a b : ℝ), 1 ≤ N → Real.log N ≤ a → a ≤ b →
      b ≤ Real.log ((N + 1 : ℕ) : ℝ) → Riemann_integrable F a b) :
    ∀ (k : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b →
      floorN (Real.exp b) ≤ floorN (Real.exp a) + k → Riemann_integrable F a b
  | 0, a, b, Ha, Hab, Hk =>
    Hcell (floorN (Real.exp a)) a b (floor_exp_ge1 a Ha) (cell_lo a Ha) Hab
      (cell_hi a b Ha Hab (by omega))
  | k + 1, a, b, Ha, Hab, Hk =>
    if Hle : floorN (Real.exp b) ≤ floorN (Real.exp a) + k then
      cellwise_int_k F Hcell k a b Ha Hab Hle
    else
      have hs := split_point a b Ha Hab (by omega)
      Riemann_integrable_chasles hs.2.1 hs.2.2.1
        (Hcell (floorN (Real.exp a)) a _ (floor_exp_ge1 a Ha) (cell_lo a Ha) hs.2.1 le_rfl)
        (cellwise_int_k F Hcell k _ b hs.1 hs.2.2.1 (by rw [hs.2.2.2, floorN_INR]; omega))

/-- ORACLE: spectral-theory/NewmanTransform.v : cellwise_integrable.
Cellwise Riemann integrability gives it on every `[a, b] ⊆ [0, ∞)` (the witness). -/
noncomputable def cellwise_integrable (F : ℝ → ℝ)
    (Hcell : ∀ (N : ℕ) (a b : ℝ), 1 ≤ N → Real.log N ≤ a → a ≤ b →
      b ≤ Real.log ((N + 1 : ℕ) : ℝ) → Riemann_integrable F a b)
    (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) : Riemann_integrable F a b :=
  cellwise_int_k F Hcell (floorN (Real.exp b)) a b Ha Hab (by omega)

/-! ## Newman's `f` and the Laplace integrand -/

/-- ORACLE (definition): spectral-theory/NewmanTransform.v : nfC. `nf` as a complex number. -/
noncomputable def nfC (t : ℝ) : ℂ := (nf t : ℂ)

/-- ORACLE (definition): spectral-theory/NewmanTransform.v : lintN. `nf t · e^{−zt}`. -/
noncomputable def lintN (z : ℂ) (t : ℝ) : ℂ := nfC t * cexpzt (-z) t

/-- ORACLE: spectral-theory/NewmanTransform.v : Re_lintN. -/
theorem Re_lintN (z : ℂ) (t : ℝ) : (lintN z t).re = nf t * (cexpzt (-z) t).re := by
  simp [lintN, nfC]

/-- ORACLE: spectral-theory/NewmanTransform.v : Im_lintN. -/
theorem Im_lintN (z : ℂ) (t : ℝ) : (lintN z t).im = nf t * (cexpzt (-z) t).im := by
  simp [lintN, nfC]

/-- ORACLE: spectral-theory/NewmanTransform.v : Cmod_lintN.
`|lintN z t| = |nf t| · e^{−Re z · t}`. -/
theorem Cmod_lintN (z : ℂ) (t : ℝ) : ‖lintN z t‖ = |nf t| * Real.exp (-z.re * t) := by
  rw [lintN, norm_mul, nfC, Complex.norm_real, Real.norm_eq_abs, Cmod_cexpzt, Complex.neg_re]

/-! ## Integrability of both components, by the cell argument -/

theorem cell_cont (N : ℕ) (g : ℝ → ℝ) (hg : Continuous g) (c d : ℝ) :
    ContinuousOn (fun t => hu N (Real.exp t) * Real.exp t * g t) (Icc c d) := by
  refine ContinuousOn.mul ?_ hg.continuousOn
  exact TintCoV.hu_exp_continuousOn N c d

/-- ORACLE: spectral-theory/NewmanTransform.v : lintN_Re_int.
`Re (lintN z)` is Riemann integrable on every `[a, b] ⊆ [0, ∞)` (the witness). -/
noncomputable def lintN_Re_int (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) :
    Riemann_integrable (fun t => (lintN z t).re) a b :=
  cellwise_integrable (fun t => (lintN z t).re) (fun N c d HN Hc Hcd Hd =>
    Riemann_integrable_ext_open (fun t => (lintN z t).re)
      (fun t => hu N (Real.exp t) * Real.exp t * (cexpzt (-z) t).re) c d Hcd
      (fun t ht => by dsimp only; rw [Re_lintN, nf_cell_eq N c d t HN Hc Hd ht])
      (RiemannSumGeneral.riemann_integrable_of_continuousOn Hcd
        (cell_cont N _ (Complex.continuous_re.comp (Ccont_cexpzt (-z))) c d))) a b Ha Hab

/-- ORACLE: spectral-theory/NewmanTransform.v : lintN_Im_int.
`Im (lintN z)` is Riemann integrable on every `[a, b] ⊆ [0, ∞)` (the witness). -/
noncomputable def lintN_Im_int (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) :
    Riemann_integrable (fun t => (lintN z t).im) a b :=
  cellwise_integrable (fun t => (lintN z t).im) (fun N c d HN Hc Hcd Hd =>
    Riemann_integrable_ext_open (fun t => (lintN z t).im)
      (fun t => hu N (Real.exp t) * Real.exp t * (cexpzt (-z) t).im) c d Hcd
      (fun t ht => by dsimp only; rw [Im_lintN, nf_cell_eq N c d t HN Hc Hd ht])
      (RiemannSumGeneral.riemann_integrable_of_continuousOn Hcd
        (cell_cont N _ (Complex.continuous_im.comp (Ccont_cexpzt (-z))) c d))) a b Ha Hab

/-! ## The truncated Newman transform -/

/-- ORACLE (definition): spectral-theory/NewmanTransform.v : LTN.
`∫ₐᵇ nf(t) e^{−zt} dt` as Rocq's `CintfD`. -/
noncomputable def LTN (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) : ℂ :=
  CintfD (lintN z) a b (lintN_Re_int z a b Ha Hab) (lintN_Im_int z a b Ha Hab)

/-- ORACLE: spectral-theory/NewmanTransform.v : LTN_irrel. -/
theorem LTN_irrel (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Ha' : 0 ≤ a) (Hab' : a ≤ b) :
    LTN z a b Ha Hab = LTN z a b Ha' Hab' := rfl

/-- ORACLE: spectral-theory/NewmanTransform.v : LTN_split. Chasles. -/
theorem LTN_split (z : ℂ) (a b c : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Hb : 0 ≤ b) (Hbc : b ≤ c)
    (Hac : a ≤ c) : LTN z a b Ha Hab + LTN z b c Hb Hbc = LTN z a c Ha Hac := by
  unfold LTN; exact CIntegralD.CintfD_split _ _ _ _ _ _ _ _ _ _

/-! ## Beyond Rocq: `LTN` is mathlib's integral of `fNewman · e^{−zt}` -/

theorem lintN_eq (z : ℂ) (t : ℝ) :
    lintN z t = TDLean.PNT.fNewmanC t * Complex.exp (-z * (t : ℂ)) := by
  rw [lintN, nfC, TintCoV.nf_eq_fNewman]; rfl

/-- **`LTN z a b = ∫ₐᵇ fNewman(t) e^{−zt} dt`** (every pair of witnesses). -/
theorem LTN_eq (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) :
    LTN z a b Ha Hab = ∫ t in a..b, TDLean.PNT.fNewmanC t * Complex.exp (-z * (t : ℂ)) := by
  rw [LTN, CintfD_eq]; simp only [lintN_eq]

/-- `LTN z 0 T` is Newman's truncated transform `TDLean.Newman.gT fNewmanC T z`. -/
theorem LTN_eq_gT (z : ℂ) (T : ℝ) (HT : 0 ≤ T) :
    LTN z 0 T le_rfl HT = TDLean.Newman.gT TDLean.PNT.fNewmanC T z := by
  rw [LTN_eq]; rfl

/-- **`LTN z 0 n → gNewman z`** for `Re z > 0`: the full Laplace transform of Newman's `f` is
`g(z) = (Φ⁻(z + 1) − 1)/(z + 1)` (`TDLean.PNT.gNewman_eq`). -/
theorem LTN_tendsto_gNewman (z : ℂ) (Hz : 0 < z.re) :
    Tendsto (fun n : ℕ => LTN z 0 n le_rfl n.cast_nonneg) atTop
      (𝓝 (TDLean.PNT.gNewman z)) := by
  simp only [LTN_eq]
  rw [TDLean.PNT.gNewman_eq Hz]
  exact intervalIntegral_tendsto_integral_Ioi 0 (TDLean.PNT.integrableOn_fNewman_exp Hz)
    tendsto_natCast_atTop_atTop

/-! ## `|f|` is bounded, hence so is the integrand for `Re z ≥ 0` -/

/-- ORACLE: spectral-theory/NewmanTransform.v : nf_closed_form. `nf t = ψ(eᵗ)/eᵗ − 1`. -/
theorem nf_closed_form (t : ℝ) : nf t = psiR (Real.exp t) / Real.exp t - 1 := by
  unfold nf tint
  have := Real.exp_pos t
  field_simp

/-- ORACLE: spectral-theory/NewmanTransform.v : nf_bound. `|nf t| ≤ Kup + 1` for `t ≥ 0`
(the hypothesis `t ≥ 0` is unused: true for every real `t`). -/
theorem nf_bound (t : ℝ) (_Ht : 0 ≤ t) : |nf t| ≤ Kup + 1 := by
  have He := Real.exp_pos t
  have HK := Kup_pos
  have Hlo := psiR_nonneg (Real.exp t)
  have Hhi := psiR_upper (Real.exp t) He.le
  rw [nf_closed_form]
  have H1 : 0 ≤ psiR (Real.exp t) / Real.exp t := div_nonneg Hlo He.le
  have H2 : psiR (Real.exp t) / Real.exp t ≤ Kup := by
    rw [div_le_iff₀ He]; linarith
  rw [abs_le]; constructor <;> linarith

/-- ORACLE: spectral-theory/NewmanTransform.v : Cmod_lintN_bound.
`|lintN z t| ≤ Kup + 1` for `Re z ≥ 0`, `t ≥ 0`. -/
theorem Cmod_lintN_bound (z : ℂ) (t : ℝ) (Hz : 0 ≤ z.re) (Ht : 0 ≤ t) :
    ‖lintN z t‖ ≤ Kup + 1 := by
  rw [Cmod_lintN]
  have Hex : Real.exp (-z.re * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have Hnf := nf_bound t Ht
  have Hp := abs_nonneg (nf t)
  have := Real.exp_pos (-z.re * t)
  nlinarith

/-- ORACLE: spectral-theory/NewmanTransform.v : LTN_ML.
`|LTN z a b| ≤ 2 (Kup + 1)(b − a)` for `Re z ≥ 0` (sharp form: `LTN_ML_sharp`). -/
theorem LTN_ML (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Hz : 0 ≤ z.re) :
    ‖LTN z a b Ha Hab‖ ≤ 2 * (Kup + 1) * (b - a) := by
  unfold LTN
  exact CIntegralD.CintfD_ML (lintN z) a b _ _ (Kup + 1) Hab
    fun u Hu _ => Cmod_lintN_bound z u Hz (by linarith)

/-- **Sharp ML bound**: `|LTN z a b| ≤ (Kup + 1)(b − a)` for `Re z ≥ 0`. -/
theorem LTN_ML_sharp (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Hz : 0 ≤ z.re) :
    ‖LTN z a b Ha Hab‖ ≤ (Kup + 1) * (b - a) := by
  unfold LTN
  exact CIntegralD.CintfD_ML_sharp (lintN z) a b _ _ (Kup + 1) Hab
    fun u Hu _ => Cmod_lintN_bound z u Hz (by linarith)

end TDLean.Spectral.NewmanTransform
