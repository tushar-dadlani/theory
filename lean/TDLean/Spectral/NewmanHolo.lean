/-
  TDLean.Spectral.NewmanHolo

  ORACLE: spectral-theory/NewmanHolo.v

  WHAT THE ROCQ FILE PROVES. The honest truncated Newman transform
  `LTN z 0 T = ∫₀ᵀ f(t) e^{−zt} dt` (`f = nf`, Newman's discontinuous `ψ(eᵗ)e⁻ᵗ − 1`) is
  holomorphic in `z`, with derivative `LTN' z 0 T = ∫₀ᵀ f(t)(−t)e^{−zt} dt` (`LTN_holo`).
  Infrastructure: `f · K` is Riemann integrable on `[a, b] ⊆ [0, ∞)` for every continuous
  kernel `K` (`nfK_Re_int`, `nfK_Im_int`, by the cell argument), the integral
  `NK K = ∫ₐᵇ f K` with `NK_irrel`, `NK_sub`, `NK_cmul`, `NK_ML`; the kernels `Kz`, `Kd`
  (`Kz_cont`, `Kd_cont`), `LTN_as_NK`, the increment kernel `brk` (`brk_cont`, `brk_id`).
  All 12 Rocq results and the definitions `NK`, `Kz`, `Kd`, `LTN'`, `brk` are ported.

  TRANSCRIPTION. `Ccont K` is `Continuous K` (`CIntegral2.Ccont_iff`), `is_Cderiv` is
  `HasDerivAt`, `Cexpf` is `Complex.exp`, `cexpzt z t = exp (z t)`, `CintfD` is
  `CIntegralD.CintfD` (`= ∫`, `CintfD_eq`); Rocq's `nfK_Re_int`/`nfK_Im_int` produce
  `Riemann_integrable` witnesses (a `Type`), so they are `def`s. `LTN_holo` is proved through
  mathlib's differentiation under the integral sign (`TDLean.Newman.hasDerivAt_gT`) rather
  than Rocq's explicit ε-δ estimate; the statement is the same.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `NK_eq`: `NK K a b = ∫ₐᵇ fNewmanC(t) K(t) dt` (`TDLean.PNT.fNewmanC`), every witness.
  * `LTN'_eq_gT'`: `LTN' z 0 T = TDLean.Newman.gT' fNewmanC T z`, so `LTN_holo` is
    `Newman.hasDerivAt_gT` for Newman's `f`; `LTN_differentiable`: `z ↦ LTN z 0 T` is entire.

  FINDINGS. All true, none vacuous. Newman's `f` is bounded and interval integrable, which is
  all `hasDerivAt_gT` needs; the cell-by-cell Riemann integrability is needed only to state
  things with Rocq's `CintfD` witnesses. `NK_ML`'s factor `2` is the Re/Im splitting
  (`CIntegralD.CintfD_ML_sharp` drops it). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.NewmanTransform
import TDLean.Spectral.CIntegralDLin
import TDLean.Spectral.CLaplace
import TDLean.PNT.NewmanInput

namespace TDLean.Spectral.NewmanHolo

open Complex MeasureTheory Set TDLean.Spectral.RiemannInt
open TDLean.Spectral.PsiRIntegrable (Riemann_integrable_ext_open)
open TDLean.Spectral.TintCoV (nf hu nf_cell_eq)
open TDLean.Spectral.CExpKernel (cexpzt Ccont_cexpzt)
open TDLean.Spectral.CIntegralD (CintfD CintfD_eq intervalIntegrable_of_witness)
open TDLean.Spectral.NewmanTransform (LTN lintN nfC cellwise_integrable cell_cont)

/-! ## `f` times any continuous kernel is integrable -/

/-- ORACLE: spectral-theory/NewmanHolo.v : nfK_Re_int.
`Re (f · K)` is Riemann integrable on every `[a, b] ⊆ [0, ∞)`, `K` continuous (the witness). -/
noncomputable def nfK_Re_int (K : ℝ → ℂ) (HK : Continuous K) (a b : ℝ) (Ha : 0 ≤ a)
    (Hab : a ≤ b) : Riemann_integrable (fun t => (nfC t * K t).re) a b :=
  cellwise_integrable (fun t => (nfC t * K t).re) (fun N c d HN Hc Hcd Hd =>
    Riemann_integrable_ext_open (fun t => (nfC t * K t).re)
      (fun t => hu N (Real.exp t) * Real.exp t * (K t).re) c d Hcd
      (fun t ht => by
        dsimp only
        rw [show (nfC t * K t).re = nf t * (K t).re by simp [nfC], nf_cell_eq N c d t HN Hc Hd ht])
      (RiemannSumGeneral.riemann_integrable_of_continuousOn Hcd
        (cell_cont N _ (Complex.continuous_re.comp HK) c d))) a b Ha Hab

/-- ORACLE: spectral-theory/NewmanHolo.v : nfK_Im_int.
`Im (f · K)` is Riemann integrable on every `[a, b] ⊆ [0, ∞)`, `K` continuous (the witness). -/
noncomputable def nfK_Im_int (K : ℝ → ℂ) (HK : Continuous K) (a b : ℝ) (Ha : 0 ≤ a)
    (Hab : a ≤ b) : Riemann_integrable (fun t => (nfC t * K t).im) a b :=
  cellwise_integrable (fun t => (nfC t * K t).im) (fun N c d HN Hc Hcd Hd =>
    Riemann_integrable_ext_open (fun t => (nfC t * K t).im)
      (fun t => hu N (Real.exp t) * Real.exp t * (K t).im) c d Hcd
      (fun t ht => by
        dsimp only
        rw [show (nfC t * K t).im = nf t * (K t).im by simp [nfC], nf_cell_eq N c d t HN Hc Hd ht])
      (RiemannSumGeneral.riemann_integrable_of_continuousOn Hcd
        (cell_cont N _ (Complex.continuous_im.comp HK) c d))) a b Ha Hab

/-! ## The `f · K` integral -/

/-- ORACLE (definition): spectral-theory/NewmanHolo.v : NK. `∫ₐᵇ f(t) K(t) dt` (`CintfD`). -/
noncomputable def NK (K : ℝ → ℂ) (HK : Continuous K) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) :
    ℂ :=
  CintfD (fun t => nfC t * K t) a b (nfK_Re_int K HK a b Ha Hab) (nfK_Im_int K HK a b Ha Hab)

/-- **`NK K a b = ∫ₐᵇ fNewmanC(t) K(t) dt`** (mathlib's interval integral). -/
theorem NK_eq (K : ℝ → ℂ) (HK : Continuous K) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) :
    NK K HK a b Ha Hab = ∫ t in a..b, TDLean.PNT.fNewmanC t * K t := by
  rw [NK, CintfD_eq]
  simp only [nfC, TintCoV.nf_eq_fNewman]; rfl

theorem intervalIntegrable_nfK (K : ℝ → ℂ) (HK : Continuous K) (a b : ℝ) (Ha : 0 ≤ a)
    (Hab : a ≤ b) : IntervalIntegrable (fun t => nfC t * K t) volume a b :=
  intervalIntegrable_of_witness (nfK_Re_int K HK a b Ha Hab) (nfK_Im_int K HK a b Ha Hab)

/-- ORACLE: spectral-theory/NewmanHolo.v : NK_irrel. -/
theorem NK_irrel (K : ℝ → ℂ) (HK HK' : Continuous K) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b)
    (Ha' : 0 ≤ a) (Hab' : a ≤ b) : NK K HK a b Ha Hab = NK K HK' a b Ha' Hab' := rfl

/-- ORACLE: spectral-theory/NewmanHolo.v : NK_sub. -/
theorem NK_sub (K1 : ℝ → ℂ) (HK1 : Continuous K1) (K2 : ℝ → ℂ) (HK2 : Continuous K2)
    (K3 : ℝ → ℂ) (HK3 : Continuous K3) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b)
    (Heq : ∀ t, K3 t = K1 t - K2 t) :
    NK K3 HK3 a b Ha Hab = NK K1 HK1 a b Ha Hab - NK K2 HK2 a b Ha Hab := by
  rw [NK, NK, NK, CintfD_eq, CintfD_eq, CintfD_eq, ← intervalIntegral.integral_sub
    (intervalIntegrable_nfK K1 HK1 a b Ha Hab) (intervalIntegrable_nfK K2 HK2 a b Ha Hab)]
  simp only [Heq, mul_sub]

/-- ORACLE: spectral-theory/NewmanHolo.v : NK_cmul. -/
theorem NK_cmul (c : ℂ) (K1 : ℝ → ℂ) (HK1 : Continuous K1) (K2 : ℝ → ℂ) (HK2 : Continuous K2)
    (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (Heq : ∀ t, K2 t = c * K1 t) :
    NK K2 HK2 a b Ha Hab = c * NK K1 HK1 a b Ha Hab := by
  rw [NK, NK, CintfD_eq, CintfD_eq]
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans
    (intervalIntegral.integral_const_mul c fun t => nfC t * K1 t)
  simp only [Heq]; ring

/-- ORACLE: spectral-theory/NewmanHolo.v : NK_ML. -/
theorem NK_ML (K : ℝ → ℂ) (HK : Continuous K) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) (M : ℝ)
    (HM : ∀ u, a ≤ u ∧ u ≤ b → ‖nfC u * K u‖ ≤ M) :
    ‖NK K HK a b Ha Hab‖ ≤ 2 * M * (b - a) :=
  CIntegralD.CintfD_ML _ a b _ _ M Hab fun u h1 h2 => HM u ⟨h1, h2⟩

/-! ## The kernels -/

/-- ORACLE (definition): spectral-theory/NewmanHolo.v : Kz. `e^{−zt}`. -/
noncomputable def Kz (z : ℂ) (t : ℝ) : ℂ := cexpzt (-z) t

/-- ORACLE (definition): spectral-theory/NewmanHolo.v : Kd. `−t e^{−zt}`. -/
noncomputable def Kd (z : ℂ) (t : ℝ) : ℂ := -(t : ℂ) * cexpzt (-z) t

/-- ORACLE: spectral-theory/NewmanHolo.v : Kz_cont. -/
theorem Kz_cont (z : ℂ) : Continuous (Kz z) := Ccont_cexpzt (-z)

/-- ORACLE: spectral-theory/NewmanHolo.v : Kd_cont. -/
theorem Kd_cont (z : ℂ) : Continuous (Kd z) := CLaplace.negRtoC_cont.mul (Ccont_cexpzt (-z))

/-- ORACLE: spectral-theory/NewmanHolo.v : LTN_as_NK. -/
theorem LTN_as_NK (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) :
    LTN z a b Ha Hab = NK (Kz z) (Kz_cont z) a b Ha Hab := by
  rw [LTN, NK, CintfD_eq, CintfD_eq]; rfl

/-- ORACLE (definition): spectral-theory/NewmanHolo.v : LTN'. `∫ₐᵇ f(t)(−t)e^{−zt} dt`. -/
noncomputable def LTN' (z : ℂ) (a b : ℝ) (Ha : 0 ≤ a) (Hab : a ≤ b) : ℂ :=
  NK (Kd z) (Kd_cont z) a b Ha Hab

/-- ORACLE (definition): spectral-theory/NewmanHolo.v : brk.
The increment kernel `e^{−zt}(e^{−ht} − 1 − (−ht))`. -/
noncomputable def brk (z h : ℂ) (t : ℝ) : ℂ :=
  cexpzt (-z) t * (Complex.exp (-h * t) - 1 - -h * t)

/-- ORACLE: spectral-theory/NewmanHolo.v : brk_cont. -/
theorem brk_cont (z h : ℂ) : Continuous (brk z h) := by
  unfold brk; exact (Ccont_cexpzt (-z)).mul (by fun_prop)

/-- ORACLE: spectral-theory/NewmanHolo.v : brk_id. -/
theorem brk_id (z h : ℂ) (t : ℝ) : brk z h t = Kz (z + h) t - Kz z t - h * Kd z t := by
  unfold brk Kz Kd; rw [CLaplace.cexpzt_add]; ring

/-! ## Holomorphy -/

/-- `LTN' z 0 T` is Newman's `gT' fNewmanC T z = ∫₀ᵀ f(t)(−t)e^{−zt} dt`. -/
theorem LTN'_eq_gT' (z : ℂ) (T : ℝ) (HT : 0 ≤ T) :
    LTN' z 0 T le_rfl HT = TDLean.Newman.gT' TDLean.PNT.fNewmanC T z := by
  rw [LTN', NK_eq]; rfl

/-- ORACLE: spectral-theory/NewmanHolo.v : LTN_holo.
**`z ↦ LTN z 0 T` is holomorphic, with derivative `LTN' z 0 T`**, every `z`, `T ≥ 0`. -/
theorem LTN_holo (T : ℝ) (HT : 0 ≤ T) (z : ℂ) :
    HasDerivAt (fun w => LTN w 0 T le_rfl HT) (LTN' z 0 T le_rfl HT) z := by
  have hfun : (fun w => LTN w 0 T le_rfl HT) = TDLean.Newman.gT TDLean.PNT.fNewmanC T :=
    funext fun w => NewmanTransform.LTN_eq_gT w T HT
  rw [hfun, LTN'_eq_gT']
  refine TDLean.Newman.hasDerivAt_gT (TDLean.PNT.intervalIntegrable_fNewmanC T)
    (M := TDLean.PNT.Ccheb + 1) (fun t ht => ?_) z
  rw [uIcc_of_le HT] at ht
  exact TDLean.PNT.norm_fNewmanC_le ht.1

/-- `z ↦ LTN z 0 T` is entire. -/
theorem LTN_differentiable (T : ℝ) (HT : 0 ≤ T) :
    Differentiable ℂ (fun w => LTN w 0 T le_rfl HT) :=
  fun z => (LTN_holo T HT z).differentiableAt

end TDLean.Spectral.NewmanHolo
