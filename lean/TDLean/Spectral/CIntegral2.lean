/-
  TDLean.Spectral.CIntegral2

  ORACLE: spectral-theory/CIntegral2.v

  What the Rocq file proves. For `f : R → C` with continuous real and imaginary parts
  (`Ccont f`), the finite integral `Cintf f Hf a b := mkC (∫ₐᵇ Re f) (∫ₐᵇ Im f)`
  (componentwise RiemannInt), with: closure of `Ccont` under constants, `+`, negation,
  `·`, scaling; `Re/Im` projections; Chasles additivity for any `a b c`; independence of
  the continuity witness; reversal `∫_b^a = -∫_a^b`; the real bound
  `|∫ₐᵇ g| ≤ M (b-a)` for `|g| ≤ M`; and the ML inequality
  `Cmod (Cintf f a b) ≤ 2 M (b-a)` for `|f| ≤ M` on `[a,b]`.

  mathlib identification.
  * `Ccont f ↔ Continuous f` (`Ccont_iff`) -- exact (via `CoqReals.continuity_iff`).
  * `Cintf f a b = ∫ x in a..b, f x` (`Cintf_eq`) -- exact for `Ccont f` (indeed for any
    `f` that is interval integrable on `[a,b]`, `Cintf_eq_of_intervalIntegrable`), modulo
    the Riemann ↦ interval-integral convention of `CoqReals`.
  * `Cintf_coq` is the literal definition with Coq Riemann witnesses for `Re f`, `Im f`
    (Coq passes `cont_RI _ (proj1 Hf) a b`); `Cintf_coq_eq` identifies it with
    `∫ x in a..b, f x` for every witness, with no further hypothesis (via `RiemannInt`).
  * `Cintf_irrel` has no content in Lean (no witness argument); it is recorded as `rfl`.
  Results are stated with `∫ x in a..b, f x` and `Continuous f`.

  Findings. The factor `2` in `Cintf_ML` is an artifact of bounding `Re` and `Im`
  separately (`|z| ≤ |Re z| + |Im z|`); the sharp ML inequality `‖∫ₐᵇ f‖ ≤ M (b-a)` holds
  (`Cintf_ML_sharp`, from `norm_integral_le_of_norm_le_const`).
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.CImproperIntegral
import TDLean.Spectral.CSeries

namespace TDLean.Spectral.CIntegral2

open Filter Topology MeasureTheory Set TDLean.Spectral.CoqReals
  TDLean.Spectral.CImproperIntegral

/-! ## Transcriptions and bridges -/

/-- ORACLE: spectral-theory/CIntegral2.v : Ccont. Transcribed (Coq `continuity`). -/
def Ccont (f : ℝ → ℂ) : Prop := continuity (fun u => (f u).re) ∧ continuity (fun u => (f u).im)

/-- `Continuous f` iff both components are continuous. -/
theorem continuous_iff_re_im {f : ℝ → ℂ} :
    Continuous f ↔ Continuous (fun u => (f u).re) ∧ Continuous (fun u => (f u).im) := by
  refine ⟨fun h => ⟨Complex.continuous_re.comp h, Complex.continuous_im.comp h⟩,
    fun ⟨hr, hi⟩ => ?_⟩
  have := Complex.equivRealProdCLM.symm.continuous.comp (hr.prodMk hi)
  convert this using 1

/-- Bridge: `Ccont f ↔ Continuous f`. Exact. -/
theorem Ccont_iff (f : ℝ → ℂ) : Ccont f ↔ Continuous f := by
  rw [Ccont, continuity_iff, continuity_iff, continuous_iff_re_im]

/-- ORACLE: spectral-theory/CIntegral2.v : Cintf. Componentwise (no witness argument). -/
noncomputable def Cintf (f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ⟨∫ x in a..b, (f x).re, ∫ x in a..b, (f x).im⟩

/-- Bridge: on an interval where `f` is integrable, `Cintf` is mathlib's interval integral. -/
theorem Cintf_eq_of_intervalIntegrable {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : Cintf f a b = ∫ x in a..b, f x :=
  Complex.ext (intervalIntegral_re hf).symm (intervalIntegral_im hf).symm

/-- Bridge: for `Ccont f` (the Coq hypothesis), `Cintf f a b = ∫ x in a..b, f x`. -/
theorem Cintf_eq {f : ℝ → ℂ} (hf : Ccont f) (a b : ℝ) : Cintf f a b = ∫ x in a..b, f x :=
  Cintf_eq_of_intervalIntegrable (((Ccont_iff f).1 hf).intervalIntegrable a b)

/-- ORACLE: spectral-theory/CIntegral2.v : Cintf. Literal, with Coq Riemann witnesses. -/
noncomputable def Cintf_coq (f : ℝ → ℂ)
    (Hre : ∀ a b, RiemannInt.Riemann_integrable (fun u => (f u).re) a b)
    (Him : ∀ a b, RiemannInt.Riemann_integrable (fun u => (f u).im) a b) (a b : ℝ) : ℂ :=
  ⟨RiemannInt.RiemannInt (Hre a b), RiemannInt.RiemannInt (Him a b)⟩

/-- Bridge: the literal `Cintf` is the interval integral, for every witness. Exact. -/
theorem Cintf_coq_eq (f : ℝ → ℂ)
    (Hre : ∀ a b, RiemannInt.Riemann_integrable (fun u => (f u).re) a b)
    (Him : ∀ a b, RiemannInt.Riemann_integrable (fun u => (f u).im) a b) (a b : ℝ) :
    Cintf_coq f Hre Him a b = ∫ x in a..b, f x := by
  have hf : IntervalIntegrable f volume a b :=
    intervalIntegrable_of_re_im (Hre a b).intervalIntegrable (Him a b).intervalIntegrable
  rw [← Cintf_eq_of_intervalIntegrable hf, Cintf_coq, Cintf,
    RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq]

/-! ## The Coq results -/

/-- ORACLE: spectral-theory/CIntegral2.v : Ccont_const. -/
theorem Ccont_const (c : ℂ) : Continuous fun _ : ℝ => c := continuous_const

/-- ORACLE: spectral-theory/CIntegral2.v : Ccont_add. -/
theorem Ccont_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun u => f u + g u := hf.add hg

/-- ORACLE: spectral-theory/CIntegral2.v : Ccont_opp. -/
theorem Ccont_opp {f : ℝ → ℂ} (hf : Continuous f) : Continuous fun u => -f u := hf.neg

/-- ORACLE: spectral-theory/CIntegral2.v : Ccont_mul. -/
theorem Ccont_mul {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun u => f u * g u := hf.mul hg

/-- ORACLE: spectral-theory/CIntegral2.v : Ccont_scal. -/
theorem Ccont_scal (c : ℂ) {f : ℝ → ℂ} (hf : Continuous f) : Continuous fun u => c * f u :=
  continuous_const.mul hf

/-- ORACLE: spectral-theory/CIntegral2.v : Re_Cintf. -/
theorem Re_Cintf {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re :=
  intervalIntegral_re (hf.intervalIntegrable a b)

/-- ORACLE: spectral-theory/CIntegral2.v : Im_Cintf. -/
theorem Im_Cintf {f : ℝ → ℂ} (hf : Continuous f) (a b : ℝ) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im :=
  intervalIntegral_im (hf.intervalIntegrable a b)

/-- ORACLE: spectral-theory/CIntegral2.v : Cintf_additive. -/
theorem Cintf_additive {f : ℝ → ℂ} (hf : Continuous f) (a b c : ℝ) :
    ∫ x in a..c, f x = (∫ x in a..b, f x) + ∫ x in b..c, f x :=
  (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a b)
    (hf.intervalIntegrable b c)).symm

/-- ORACLE: spectral-theory/CIntegral2.v : Cintf_irrel. Vacuous in Lean: the integral has no
    witness argument, so independence of the witness is `rfl`. -/
theorem Cintf_irrel (f : ℝ → ℂ) (a b : ℝ) : Cintf f a b = Cintf f a b := rfl

/-- ORACLE: spectral-theory/CIntegral2.v : Cintf_swap. -/
theorem Cintf_swap (f : ℝ → ℂ) (a b : ℝ) : ∫ x in b..a, f x = -∫ x in a..b, f x :=
  intervalIntegral.integral_symm a b

/-- ORACLE: spectral-theory/CIntegral2.v : RInt_abs_bound. -/
theorem RInt_abs_bound (g : ℝ → ℝ) (a b M : ℝ) (hab : a ≤ b)
    (hbd : ∀ x, a ≤ x → x ≤ b → |g x| ≤ M) : |∫ x in a..b, g x| ≤ M * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := g)
    (C := M) fun x hx => by
      rw [uIoc_of_le hab] at hx
      rw [Real.norm_eq_abs]; exact hbd x hx.1.le hx.2
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at this

/-- The sharp ML inequality (no factor 2). -/
theorem Cintf_ML_sharp (f : ℝ → ℂ) (a b M : ℝ) (hab : a ≤ b)
    (hbd : ∀ u, a ≤ u → u ≤ b → ‖f u‖ ≤ M) : ‖∫ x in a..b, f x‖ ≤ M * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := f)
    (C := M) fun x hx => by
      rw [uIoc_of_le hab] at hx
      exact hbd x hx.1.le hx.2
  rwa [abs_of_nonneg (sub_nonneg.2 hab)] at this

/-- ORACLE: spectral-theory/CIntegral2.v : Cintf_ML. -/
theorem Cintf_ML (f : ℝ → ℂ) (a b M : ℝ) (hab : a ≤ b)
    (hbd : ∀ u, a ≤ u → u ≤ b → ‖f u‖ ≤ M) : ‖∫ x in a..b, f x‖ ≤ 2 * M * (b - a) := by
  have h := Cintf_ML_sharp f a b M hab hbd
  have hnn : 0 ≤ M * (b - a) := by
    rcases hab.lt_or_eq with hlt | heq
    · exact mul_nonneg ((norm_nonneg _).trans (hbd a le_rfl hab)) (sub_nonneg.2 hab)
    · simp [heq]
  linarith

end TDLean.Spectral.CIntegral2
