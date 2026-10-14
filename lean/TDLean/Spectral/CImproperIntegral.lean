/-
  TDLean.Spectral.CImproperIntegral

  ORACLE: spectral-theory/CImproperIntegral.v

  What the Rocq file proves. Real `ImproperCv1` toolkit additions -- `RI_scal`,
  `improper_mono`, `RiemannInt_scal1`, `improper_scal`, `improper_nonneg` -- and the complex
  improper integral over `[1,∞)`,
      `CImp f Hre Him I := ImproperCv1 (Re ∘ f) (Re I) ∧ ImproperCv1 (Im ∘ f) (Im I)`,
  with the triangle inequality `|∫f| ≤ ∫|f|` (`CImp_triangle`), additivity (`CImp_add`),
  complex scaling (`CImp_cscal`), and "absolute convergence ⇒ convergence" for continuous
  integrands (`abs_conv_component`, `CImp_abs`), with helpers `cont_RI`, `Cmod_Re`,
  `Cmod_Im`, `Rmax_0_eq`, `cont_max0`.

  mathlib identification.
  * `CImp f I ↔ Tendsto (fun A ↦ ∫ x in 1..A, f x) atTop (𝓝 I)` (`CImp_iff`) -- exact when
    `Re ∘ f`, `Im ∘ f` are locally integrable (the Coq witnesses `Hre`, `Him`); the
    complex interval integral is computed componentwise (`intervalIntegral_re/_im`).
  * `CImp_coq` (literal, with the Coq Riemann witnesses `Hre`, `Him`) is the same limit,
    with no further hypothesis (`CImp_coq_iff`, via `RiemannInt`).
  * `IntegrableOn f (Ioi 1) → CImp f (∫ x in Ioi 1, f x)` (`CImp_of_integrableOn`); the
    converse fails for conditionally convergent integrals (as for `ImproperCv1`).
  * `abs_conv_component` / `CImp_abs` are proved the mathlib way: domination by `g ≥ 0`
    with `∫₁^∞ g < ∞` gives `IntegrableOn h (Ioi 1)` (`Integrable.mono'`), and then the
    limit exists and equals `∫ x in Ioi 1, h x`. The Coq `c⁺/c⁻` split is not needed.
  * `cont_RI h : continuity h → Riemann_integrable h x y` ↦ `Continuous.intervalIntegrable`.
  Results are stated with `Tendsto (fun A ↦ ∫ x in 1..A, …) atTop (𝓝 _)`.

  Findings.
  * `improper_mono` needs only `f ≤ g` on `[1,∞)`; as in Coq. `CImp_triangle` needs no
    integrability hypothesis at all in Lean (`‖∫ f‖ ≤ ∫ ‖f‖` holds for every `f`).
  * `pint1_le_improper` (from `MellinElem.v`, which is not ported: its closure pulls in
    `ZetaContinuation`, `JacobiTheta`, `HagedornTransition`) is re-proved locally as a
    helper (`pint1_le_improper`).
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.ImproperCv1
import TDLean.Spectral.Cmodulus
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace TDLean.Spectral.CImproperIntegral

open Filter Topology MeasureTheory Set TDLean.Spectral.ImproperCv1

/-! ## Componentwise interval integrals of `ℂ`-valued functions -/

theorem intervalIntegral_re {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re :=
  (Complex.reCLM.intervalIntegral_comp_comm hf).symm

theorem intervalIntegral_im {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im :=
  (Complex.imCLM.intervalIntegral_comp_comm hf).symm

theorem intervalIntegrable_of_re_im {f : ℝ → ℂ} {a b : ℝ}
    (hre : IntervalIntegrable (fun u => (f u).re) volume a b)
    (him : IntervalIntegrable (fun u => (f u).im) volume a b) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff] at *
  exact Integrable.re_im_iff.1 ⟨hre, him⟩

/-- A `ℂ`-valued map tends to `I` iff its real and imaginary parts do. -/
theorem tendsto_re_im {α : Type*} {l : Filter α} {F : α → ℂ} {I : ℂ} :
    Tendsto F l (𝓝 I) ↔
      Tendsto (fun x => (F x).re) l (𝓝 I.re) ∧ Tendsto (fun x => (F x).im) l (𝓝 I.im) := by
  refine ⟨fun h => ⟨(Complex.continuous_re.tendsto I).comp h,
    (Complex.continuous_im.tendsto I).comp h⟩, fun ⟨hr, hi⟩ => ?_⟩
  have := (Complex.equivRealProdCLM.symm.continuous.tendsto (I.re, I.im)).comp
    (hr.prodMk_nhds hi)
  simpa [Function.comp_def] using this

/-! ## Real toolkit -/

/-- ORACLE: spectral-theory/CImproperIntegral.v : RI_scal. -/
theorem RI_scal (g : ℝ → ℝ) (l a b : ℝ) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x => l * g x) volume a b := hg.const_mul l

/-- ORACLE: spectral-theory/CImproperIntegral.v : improper_mono. -/
theorem improper_mono (f g : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b) {If Ig : ℝ} (hle : ∀ x, 1 ≤ x → f x ≤ g x)
    (hF : Tendsto (fun A => ∫ t in (1 : ℝ)..A, f t) atTop (𝓝 If))
    (hG : Tendsto (fun A => ∫ t in (1 : ℝ)..A, g t) atTop (𝓝 Ig)) : If ≤ Ig :=
  le_of_tendsto_of_tendsto hF hG (by
    filter_upwards [eventually_ge_atTop 1] with A hA
    exact intervalIntegral.integral_mono_on hA (hf 1 A) (hg 1 A) fun x hx => hle x hx.1)

/-- ORACLE: spectral-theory/CImproperIntegral.v : RiemannInt_scal1. -/
theorem RiemannInt_scal1 (g : ℝ → ℝ) (l A : ℝ) (_hA : 1 ≤ A) :
    ∫ x in (1 : ℝ)..A, l * g x = l * ∫ x in (1 : ℝ)..A, g x :=
  intervalIntegral.integral_const_mul l g

/-- ORACLE: spectral-theory/CImproperIntegral.v : improper_scal. -/
theorem improper_scal (g : ℝ → ℝ) (l : ℝ) {Ig : ℝ}
    (hG : Tendsto (fun A => ∫ t in (1 : ℝ)..A, g t) atTop (𝓝 Ig)) :
    Tendsto (fun A => ∫ t in (1 : ℝ)..A, l * g t) atTop (𝓝 (l * Ig)) :=
  (hG.const_mul l).congr fun _ => (intervalIntegral.integral_const_mul l g).symm

/-- ORACLE: spectral-theory/CImproperIntegral.v : improper_nonneg. -/
theorem improper_nonneg (f : ℝ → ℝ) {I : ℝ} (hpos : ∀ x, 1 ≤ x → 0 ≤ f x)
    (hF : Tendsto (fun A => ∫ t in (1 : ℝ)..A, f t) atTop (𝓝 I)) : 0 ≤ I :=
  ge_of_tendsto hF (by
    filter_upwards [eventually_ge_atTop 1] with A hA
    exact intervalIntegral.integral_nonneg hA fun u hu => hpos u hu.1)

/-- Helper (cf. `MellinElem.v : pint1_le_improper`, not ported): for `f ≥ 0` the partial
    integrals never exceed the improper value. -/
theorem pint1_le_improper (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    {I : ℝ} (hF : Tendsto (fun A => ∫ t in (1 : ℝ)..A, f t) atTop (𝓝 I))
    (hpos : ∀ x, 1 ≤ x → 0 ≤ f x) (A : ℝ) (hA : 1 ≤ A) : ∫ t in (1 : ℝ)..A, f t ≤ I :=
  ge_of_tendsto hF (by
    filter_upwards [eventually_ge_atTop A] with B hB
    exact pint1_mono f hf hpos A B hA hB)

/-! ## The complex improper integral -/

/-- ORACLE: spectral-theory/CImproperIntegral.v : CImp. Transcribed (componentwise). -/
def CImp (f : ℝ → ℂ) (I : ℂ) : Prop :=
  ImproperCv1 (fun u => (f u).re) I.re ∧ ImproperCv1 (fun u => (f u).im) I.im

/-- Bridge: `CImp f I` is the limit of `∫₁^A f`, given the Coq witnesses (locally
    integrable real and imaginary parts). Exact. -/
theorem CImp_iff (f : ℝ → ℂ) (hre : ∀ a b, IntervalIntegrable (fun u => (f u).re) volume a b)
    (him : ∀ a b, IntervalIntegrable (fun u => (f u).im) volume a b) (I : ℂ) :
    CImp f I ↔ Tendsto (fun A => ∫ x in (1 : ℝ)..A, f x) atTop (𝓝 I) := by
  rw [CImp, ImproperCv1_iff, ImproperCv1_iff, tendsto_re_im]
  have hf : ∀ a b, IntervalIntegrable f volume a b := fun a b =>
    intervalIntegrable_of_re_im (hre a b) (him a b)
  simp only [intervalIntegral_re (hf _ _), intervalIntegral_im (hf _ _)]

/-- ORACLE: spectral-theory/CImproperIntegral.v : CImp. Literal, with the Coq witnesses. -/
def CImp_coq (f : ℝ → ℂ) (Hre : ∀ a b, RiemannInt.Riemann_integrable (fun u => (f u).re) a b)
    (Him : ∀ a b, RiemannInt.Riemann_integrable (fun u => (f u).im) a b) (I : ℂ) : Prop :=
  ImproperCv1_coq (fun u => (f u).re) Hre I.re ∧ ImproperCv1_coq (fun u => (f u).im) Him I.im

/-- Bridge: the literal `CImp` is the limit of `∫₁^A f`. Exact, every witness. -/
theorem CImp_coq_iff (f : ℝ → ℂ)
    (Hre : ∀ a b, RiemannInt.Riemann_integrable (fun u => (f u).re) a b)
    (Him : ∀ a b, RiemannInt.Riemann_integrable (fun u => (f u).im) a b) (I : ℂ) :
    CImp_coq f Hre Him I ↔ Tendsto (fun A => ∫ x in (1 : ℝ)..A, f x) atTop (𝓝 I) := by
  rw [CImp_coq, ImproperCv1_coq_iff, ImproperCv1_coq_iff, ← ImproperCv1_iff,
    ← ImproperCv1_iff]
  exact CImp_iff f (fun a b => (Hre a b).intervalIntegrable)
    (fun a b => (Him a b).intervalIntegrable) I

/-- Bridge (one direction): Lebesgue integrability on `(1,∞)` gives `CImp` with the
    Lebesgue value. -/
theorem CImp_of_integrableOn {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 1)) :
    Tendsto (fun A => ∫ x in (1 : ℝ)..A, f x) atTop (𝓝 (∫ x in Ioi 1, f x)) :=
  intervalIntegral_tendsto_integral_Ioi 1 hf tendsto_id

/-- ORACLE: spectral-theory/CImproperIntegral.v : CImp_triangle. -/
theorem CImp_triangle (f : ℝ → ℂ) {I : ℂ} {J : ℝ}
    (hI : Tendsto (fun A => ∫ x in (1 : ℝ)..A, f x) atTop (𝓝 I))
    (hJ : Tendsto (fun A => ∫ x in (1 : ℝ)..A, ‖f x‖) atTop (𝓝 J)) : ‖I‖ ≤ J :=
  le_of_tendsto_of_tendsto ((continuous_norm.tendsto I).comp hI) hJ (by
    filter_upwards [eventually_ge_atTop 1] with A hA
    exact intervalIntegral.norm_integral_le_integral_norm hA)

/-- ORACLE: spectral-theory/CImproperIntegral.v : CImp_add. -/
theorem CImp_add (f g : ℝ → ℂ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b) {I J : ℂ}
    (hI : Tendsto (fun A => ∫ x in (1 : ℝ)..A, f x) atTop (𝓝 I))
    (hJ : Tendsto (fun A => ∫ x in (1 : ℝ)..A, g x) atTop (𝓝 J)) :
    Tendsto (fun A => ∫ x in (1 : ℝ)..A, (f x + g x)) atTop (𝓝 (I + J)) :=
  (hI.add hJ).congr fun A => (intervalIntegral.integral_add (hf 1 A) (hg 1 A)).symm

/-- ORACLE: spectral-theory/CImproperIntegral.v : CImp_cscal. -/
theorem CImp_cscal (c : ℂ) (g : ℝ → ℂ) {J : ℂ}
    (hJ : Tendsto (fun A => ∫ x in (1 : ℝ)..A, g x) atTop (𝓝 J)) :
    Tendsto (fun A => ∫ x in (1 : ℝ)..A, c * g x) atTop (𝓝 (c * J)) :=
  (hJ.const_mul c).congr fun _ => (intervalIntegral.integral_const_mul c g).symm

/-! ## Absolute convergence ⇒ convergence -/

/-- ORACLE: spectral-theory/CImproperIntegral.v : cont_RI. -/
theorem cont_RI (h : ℝ → ℝ) (hh : Continuous h) (x y : ℝ) : IntervalIntegrable h volume x y :=
  hh.intervalIntegrable x y

/-- ORACLE: spectral-theory/CImproperIntegral.v : Cmod_Re. -/
theorem Cmod_Re (c : ℂ) : |c.re| ≤ ‖c‖ := Complex.abs_re_le_norm c

/-- ORACLE: spectral-theory/CImproperIntegral.v : Cmod_Im. -/
theorem Cmod_Im (c : ℂ) : |c.im| ≤ ‖c‖ := Complex.abs_im_le_norm c

/-- ORACLE: spectral-theory/CImproperIntegral.v : Rmax_0_eq. -/
theorem Rmax_0_eq (a : ℝ) : max a 0 = (a + |a|) * 2⁻¹ := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring

/-- ORACLE: spectral-theory/CImproperIntegral.v : cont_max0. -/
theorem cont_max0 (h : ℝ → ℝ) (hh : Continuous h) : Continuous fun u => max (h u) 0 :=
  hh.max continuous_const

/-- A nonnegative integrand with a finite improper integral is Lebesgue integrable. -/
theorem integrableOn_of_improper {g : ℝ → ℝ} (hg : ∀ a b, IntervalIntegrable g volume a b)
    (hpos : ∀ x, 1 ≤ x → 0 ≤ g x) {Ig : ℝ}
    (hG : Tendsto (fun A => ∫ t in (1 : ℝ)..A, g t) atTop (𝓝 Ig)) : IntegrableOn g (Ioi 1) :=
  ((ImproperCv1_iff_integral_Ioi hg hpos Ig).1 ((ImproperCv1_iff g Ig).2 hG)).1

/-- ORACLE: spectral-theory/CImproperIntegral.v : abs_conv_component. -/
theorem abs_conv_component (h g : ℝ → ℝ) (hg : ∀ a b, IntervalIntegrable g volume a b)
    {Ig : ℝ} (hh : Continuous h) (hbound : ∀ x, 1 ≤ x → |h x| ≤ g x)
    (hG : Tendsto (fun A => ∫ t in (1 : ℝ)..A, g t) atTop (𝓝 Ig)) :
    ∃ I, Tendsto (fun A => ∫ t in (1 : ℝ)..A, h t) atTop (𝓝 I) := by
  have hpos : ∀ x, 1 ≤ x → 0 ≤ g x := fun x hx => (abs_nonneg _).trans (hbound x hx)
  have hgi := integrableOn_of_improper hg hpos hG
  have hhi : IntegrableOn h (Ioi 1) :=
    hgi.mono' hh.aestronglyMeasurable.restrict
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => by
        rw [Real.norm_eq_abs]; exact hbound x (le_of_lt hx)))
  exact ⟨_, intervalIntegral_tendsto_integral_Ioi 1 hhi tendsto_id⟩

/-- ORACLE: spectral-theory/CImproperIntegral.v : CImp_abs. -/
theorem CImp_abs (f : ℝ → ℂ) (g : ℝ → ℝ) (hg : ∀ a b, IntervalIntegrable g volume a b)
    {Ig : ℝ} (hre : Continuous fun u => (f u).re) (him : Continuous fun u => (f u).im)
    (hbound : ∀ x, 1 ≤ x → ‖f x‖ ≤ g x)
    (hG : Tendsto (fun A => ∫ t in (1 : ℝ)..A, g t) atTop (𝓝 Ig)) :
    ∃ I, Tendsto (fun A => ∫ t in (1 : ℝ)..A, f t) atTop (𝓝 I) := by
  have hpos : ∀ x, 1 ≤ x → 0 ≤ g x := fun x hx => (norm_nonneg _).trans (hbound x hx)
  have hgi := integrableOn_of_improper hg hpos hG
  have hf : Continuous f := by
    have := Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)
    convert this using 1
  have hfi : IntegrableOn f (Ioi 1) :=
    hgi.mono' hf.aestronglyMeasurable.restrict
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => hbound x (le_of_lt hx)))
  exact ⟨_, intervalIntegral_tendsto_integral_Ioi 1 hfi tendsto_id⟩

end TDLean.Spectral.CImproperIntegral
