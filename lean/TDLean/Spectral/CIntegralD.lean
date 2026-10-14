/-
  TDLean.Spectral.CIntegralD

  ORACLE: spectral-theory/CIntegralD.v

  WHAT THE ROCQ FILE PROVES. A complex integral for merely Riemann-integrable integrands:
  `CintfD f a b prRe prIm := mkC (RiemannInt prRe) (RiemannInt prIm)`, taking Rocq
  `Riemann_integrable` witnesses for `Re ∘ f` and `Im ∘ f` (CIntegral2's `Cintf` needs
  `Ccont f`). Results: the projections (`Re_CintfD`, `Im_CintfD`); independence of the
  witnesses (`CintfD_irrel`); agreement with `Cintf` for continuous `f` (`CintfD_Cintf`);
  equality of integrals of functions agreeing on the open interval (`CintfD_ext_open`, `a ≤ b`);
  Chasles (`CintfD_split`, any `a b c`); `|Re c|, |Im c| ≤ |c| ≤ |Re c| + |Im c|`
  (`Rabs_Re_le4`, `Rabs_Im_le4`, `Cmod_le_ReIm4`); the real bound `|∫ g| ≤ M(b − a)`
  (`RiemannInt_abs_bound`); the ML bound `|CintfD f| ≤ 2M(b − a)` (`CintfD_ML`).

  MATHLIB IDENTIFICATIONS. `CintfD f a b prRe prIm = ∫ x in a..b, f x` for every pair of
  witnesses (`CintfD_eq`, exact, through `RiemannInt.RiemannInt_eq` and
  `CImproperIntegral.intervalIntegrable_of_re_im`); every statement below is then a mathlib
  statement about `intervalIntegral`: `CintfD_split` is `integral_add_adjacent_intervals`,
  `CintfD_ext_open` is `integral_congr_ae'` (the endpoints are null), the modulus inequalities
  are `Complex.abs_re_le_norm`, `abs_im_le_norm`, `norm_le_abs_re_add_abs_im`.

  FINDINGS. All true as stated. As in `CIntegral2.Cintf_ML`, the factor `2` in `CintfD_ML`
  is an artifact of bounding `Re` and `Im` separately; the sharp `‖CintfD f‖ ≤ M(b − a)` is
  `CintfD_ML_sharp`. The header's point — that `CintfD` covers step functions such as
  Newman's `f` — is right: a Rocq witness gives mathlib interval integrability
  (`Riemann_integrable.intervalIntegrable`), with no continuity.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.PsiRIntegrable

namespace TDLean.Spectral.CIntegralD

open MeasureTheory Set TDLean.Spectral.RiemannInt TDLean.Spectral.CIntegral2
  TDLean.Spectral.CImproperIntegral

/-- ORACLE: spectral-theory/CIntegralD.v : CintfD. Transcription, with the Rocq Riemann
witnesses for the real and imaginary parts. -/
noncomputable def CintfD (f : ℝ → ℂ) (a b : ℝ)
    (prRe : Riemann_integrable (fun t => (f t).re) a b)
    (prIm : Riemann_integrable (fun t => (f t).im) a b) : ℂ :=
  ⟨RiemannInt prRe, RiemannInt prIm⟩

section
variable {f : ℝ → ℂ} {a b : ℝ}

/-- The Rocq witnesses make `f` interval integrable. -/
theorem intervalIntegrable_of_witness (prRe : Riemann_integrable (fun t => (f t).re) a b)
    (prIm : Riemann_integrable (fun t => (f t).im) a b) : IntervalIntegrable f volume a b :=
  intervalIntegrable_of_re_im prRe.intervalIntegrable prIm.intervalIntegrable

/-- Bridge: `CintfD` is mathlib's interval integral, for every pair of witnesses. Exact. -/
theorem CintfD_eq (prRe : Riemann_integrable (fun t => (f t).re) a b)
    (prIm : Riemann_integrable (fun t => (f t).im) a b) :
    CintfD f a b prRe prIm = ∫ x in a..b, f x := by
  rw [← Cintf_eq_of_intervalIntegrable (intervalIntegrable_of_witness prRe prIm), CintfD,
    Cintf, RiemannInt_eq, RiemannInt_eq]

/-- ORACLE: spectral-theory/CIntegralD.v : Re_CintfD. -/
theorem Re_CintfD (prRe : Riemann_integrable (fun t => (f t).re) a b)
    (prIm : Riemann_integrable (fun t => (f t).im) a b) :
    (CintfD f a b prRe prIm).re = RiemannInt prRe := rfl

/-- ORACLE: spectral-theory/CIntegralD.v : Im_CintfD. -/
theorem Im_CintfD (prRe : Riemann_integrable (fun t => (f t).re) a b)
    (prIm : Riemann_integrable (fun t => (f t).im) a b) :
    (CintfD f a b prRe prIm).im = RiemannInt prIm := rfl

/-- ORACLE: spectral-theory/CIntegralD.v : CintfD_irrel. -/
theorem CintfD_irrel (prRe prRe' : Riemann_integrable (fun t => (f t).re) a b)
    (prIm prIm' : Riemann_integrable (fun t => (f t).im) a b) :
    CintfD f a b prRe prIm = CintfD f a b prRe' prIm' := by
  rw [CintfD_eq, CintfD_eq]

/-- ORACLE: spectral-theory/CIntegralD.v : CintfD_Cintf. For continuous `f` (Rocq's
`Ccont f`), `CintfD` agrees with CIntegral2's `Cintf` (both are `∫ x in a..b, f x`). -/
theorem CintfD_Cintf (hf : Ccont f) (prRe : Riemann_integrable (fun t => (f t).re) a b)
    (prIm : Riemann_integrable (fun t => (f t).im) a b) :
    CintfD f a b prRe prIm = Cintf f a b := by
  rw [CintfD_eq, Cintf_eq hf]

end

/-- ORACLE: spectral-theory/CIntegralD.v : CintfD_ext_open. -/
theorem CintfD_ext_open (f g : ℝ → ℂ) (a b : ℝ)
    (prFRe : Riemann_integrable (fun t => (f t).re) a b)
    (prFIm : Riemann_integrable (fun t => (f t).im) a b)
    (prGRe : Riemann_integrable (fun t => (g t).re) a b)
    (prGIm : Riemann_integrable (fun t => (g t).im) a b) (hab : a ≤ b)
    (heq : ∀ t, a < t → t < b → f t = g t) :
    CintfD f a b prFRe prFIm = CintfD g a b prGRe prGIm := by
  rw [CintfD_eq, CintfD_eq]
  have hb : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b := by
    rw [ae_iff]; simp [measure_singleton]
  refine intervalIntegral.integral_congr_ae' ?_ ?_
  · filter_upwards [hb] with x hxb hx
    exact heq x hx.1 (lt_of_le_of_ne hx.2 hxb)
  · exact Filter.Eventually.of_forall fun x hx => absurd (hx.1.trans_le (hx.2.trans hab))
      (lt_irrefl b)

/-- ORACLE: spectral-theory/CIntegralD.v : CintfD_split. Chasles, for any `a b c`. -/
theorem CintfD_split (f : ℝ → ℂ) (a b c : ℝ)
    (pr1Re : Riemann_integrable (fun t => (f t).re) a b)
    (pr1Im : Riemann_integrable (fun t => (f t).im) a b)
    (pr2Re : Riemann_integrable (fun t => (f t).re) b c)
    (pr2Im : Riemann_integrable (fun t => (f t).im) b c)
    (pr3Re : Riemann_integrable (fun t => (f t).re) a c)
    (pr3Im : Riemann_integrable (fun t => (f t).im) a c) :
    CintfD f a b pr1Re pr1Im + CintfD f b c pr2Re pr2Im = CintfD f a c pr3Re pr3Im := by
  rw [CintfD_eq, CintfD_eq, CintfD_eq]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_witness pr1Re pr1Im) (intervalIntegrable_of_witness pr2Re pr2Im)

/-! ## The ML bound -/

/-- ORACLE: spectral-theory/CIntegralD.v : Rabs_Re_le4. (mathlib: `Complex.abs_re_le_norm`.) -/
theorem Rabs_Re_le4 (c : ℂ) : |c.re| ≤ ‖c‖ := Complex.abs_re_le_norm c

/-- ORACLE: spectral-theory/CIntegralD.v : Rabs_Im_le4. (mathlib: `Complex.abs_im_le_norm`.) -/
theorem Rabs_Im_le4 (c : ℂ) : |c.im| ≤ ‖c‖ := Complex.abs_im_le_norm c

/-- ORACLE: spectral-theory/CIntegralD.v : Cmod_le_ReIm4. (mathlib:
`Complex.norm_le_abs_re_add_abs_im`.) -/
theorem Cmod_le_ReIm4 (c : ℂ) : ‖c‖ ≤ |c.re| + |c.im| := Complex.norm_le_abs_re_add_abs_im c

/-- ORACLE: spectral-theory/CIntegralD.v : RiemannInt_abs_bound. -/
theorem RiemannInt_abs_bound (g : ℝ → ℝ) (a b : ℝ) (pr : Riemann_integrable g a b) (M : ℝ)
    (hab : a ≤ b) (hb : ∀ u, a ≤ u → u ≤ b → |g u| ≤ M) :
    |RiemannInt pr| ≤ M * (b - a) := by
  rw [RiemannInt_eq]; exact RInt_abs_bound g a b M hab hb

/-- The sharp ML bound (no factor 2). -/
theorem CintfD_ML_sharp (f : ℝ → ℂ) (a b : ℝ)
    (prRe : Riemann_integrable (fun t => (f t).re) a b)
    (prIm : Riemann_integrable (fun t => (f t).im) a b) (M : ℝ) (hab : a ≤ b)
    (hM : ∀ u, a ≤ u → u ≤ b → ‖f u‖ ≤ M) :
    ‖CintfD f a b prRe prIm‖ ≤ M * (b - a) := by
  rw [CintfD_eq]; exact Cintf_ML_sharp f a b M hab hM

/-- ORACLE: spectral-theory/CIntegralD.v : CintfD_ML. (Sharp form: `CintfD_ML_sharp`.) -/
theorem CintfD_ML (f : ℝ → ℂ) (a b : ℝ)
    (prRe : Riemann_integrable (fun t => (f t).re) a b)
    (prIm : Riemann_integrable (fun t => (f t).im) a b) (M : ℝ) (hab : a ≤ b)
    (hM : ∀ u, a ≤ u → u ≤ b → ‖f u‖ ≤ M) :
    ‖CintfD f a b prRe prIm‖ ≤ 2 * M * (b - a) := by
  rw [CintfD_eq]; exact Cintf_ML f a b M hab hM

end TDLean.Spectral.CIntegralD
