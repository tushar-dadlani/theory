/-
  TDLean.Spectral.CImpZero

  ORACLE: spectral-theory/CImpZero.v

  What the Rocq file proves. The near-0 analogue of `CImproperIntegral`: real `ImproperCv0`
  toolkit additions -- `RiemannInt_scal01`, `improper_scal0`, `improper_nonneg0`,
  `improper_unique0`, `rint01_le_improper` (`∫_A^1 f ≤ I` for `f ≥ 0`), `RI_opp`, `RI_max0`
  (Riemann integrability of `−f`, `max f 0`), `cont_pos_RI` (continuity on `(0,∞)` gives the
  positivity-gated integrability) -- and the complex improper integral over `(0,1]`,
      `CImp0 f Hre Him I := ImproperCv0 (Re ∘ f) (Re I) ∧ ImproperCv0 (Im ∘ f) (Im I)`,
  with `|∫f| ≤ ∫|f|` (`CImp0_triangle`), `CImp0_add`, `CImp0_cscal`, `CImp0_minus`, and
  absolute convergence ⇒ convergence (`abs_conv_component0` by the `f⁺/f⁻` split, `CImp0_abs`).

  Transcription. `Riemann_integrable` is `IntervalIntegrable` (the Coq witnesses are
  positivity-gated: `∀ x y, 0 < x → x ≤ y → …`), `RiemannInt` is `∫ x in a..b`; real
  improper values are stated in the filter form of `ImproperCv0`
  (`Tendsto (fun ε ↦ ∫ x in ε..1, f x) (𝓝[>] 0) (𝓝 I)`, exact by `ImproperCv0_iff`).
  `{ I | P I }` (sigma) is `∃ I, P I`.

  mathlib identifications.
  * `CImp0 f I ↔ Tendsto (fun ε ↦ ∫ x in ε..1, f x) (𝓝[>] 0) (𝓝 I)` (`CImp0_iff`), exact given
    the gated integrability of `Re ∘ f`, `Im ∘ f`; the literal `CImp0_coq` (with the Riemann
    witnesses) is the same limit with no further hypothesis (`CImp0_coq_iff`). The complex
    results are stated in this form.
  * A Lebesgue-integrable `f` on `(0,1]` has improper value `∫ x in Ioc 0 1, f x`
    (`CImp0_of_integrableOn`, one-way).

  Findings. All true as stated, none vacuous. `CImp0_triangle` needs no integrability in Lean
  (`‖∫ f‖ ≤ ∫ ‖f‖` holds for every `f`); `CImp0_cscal`, `improper_scal0`, `improper_nonneg0`
  need none either. `RiemannInt_scal01` holds for every `e` (`e ≤ 1` unused).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ImproperCv0
import TDLean.Spectral.GammaContinuity
import TDLean.Spectral.CImproperIntegral

namespace TDLean.Spectral.CImpZero

open Filter Topology MeasureTheory Set
open TDLean.Spectral.ImproperCv0 (ImproperCv0 ImproperCv0_iff ImproperCv0_coq ImproperCv0_coq_iff
  rint01_mono improper_bounded_cv0 improper_linear0 improper_ext0)
open TDLean.Spectral.CImproperIntegral (intervalIntegral_re intervalIntegral_im
  intervalIntegrable_of_re_im tendsto_re_im RI_scal Rmax_0_eq)

/-- Eventually in `𝓝[>] 0`, `ε ∈ (0,1)`. -/
theorem eventually_mem_Ioo : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos

/-! ## Real near-0 scalars -/

/-- ORACLE: spectral-theory/CImpZero.v : RiemannInt_scal01. `∫_e^1 l g = l ∫_e^1 g`. -/
theorem RiemannInt_scal01 (g : ℝ → ℝ) (l e : ℝ) (_He : e ≤ 1) :
    ∫ x in e..1, l * g x = l * ∫ x in e..1, g x :=
  intervalIntegral.integral_const_mul l g

/-- ORACLE: spectral-theory/CImpZero.v : improper_scal0. -/
theorem improper_scal0 (g : ℝ → ℝ) (l : ℝ) {Ig : ℝ}
    (hG : Tendsto (fun e => ∫ x in e..1, g x) (𝓝[>] 0) (𝓝 Ig)) :
    Tendsto (fun e => ∫ x in e..1, l * g x) (𝓝[>] 0) (𝓝 (l * Ig)) :=
  (hG.const_mul l).congr fun _ => (intervalIntegral.integral_const_mul l g).symm

/-- ORACLE: spectral-theory/CImpZero.v : improper_nonneg0. -/
theorem improper_nonneg0 (f : ℝ → ℝ) {I : ℝ} (hpos : ∀ x, 0 < x → x ≤ 1 → 0 ≤ f x)
    (hF : Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I)) : 0 ≤ I :=
  ge_of_tendsto hF (by
    filter_upwards [eventually_mem_Ioo] with e he
    exact intervalIntegral.integral_nonneg he.2.le fun u hu =>
      hpos u (he.1.trans_le hu.1) hu.2)

/-- ORACLE: spectral-theory/CImpZero.v : improper_unique0. -/
theorem improper_unique0 (f g : ℝ → ℝ) {I1 I2 : ℝ} (heq : ∀ x, 0 < x → x ≤ 1 → f x = g x)
    (hF : Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I1))
    (hG : Tendsto (fun e => ∫ x in e..1, g x) (𝓝[>] 0) (𝓝 I2)) : I1 = I2 :=
  tendsto_nhds_unique (improper_ext0 f g heq hF) hG

/-- ORACLE: spectral-theory/CImpZero.v : rint01_le_improper.
For `f ≥ 0` on `(0,1]`, `∫_A^1 f ≤ I` (`0 < A ≤ 1`). -/
theorem rint01_le_improper (f : ℝ → ℝ)
    (hf : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable f volume x y) {I : ℝ}
    (hI : Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I))
    (hpos : ∀ x, 0 < x → x ≤ 1 → 0 ≤ f x) (A : ℝ) (hA : 0 < A) (hA1 : A ≤ 1) :
    ∫ x in A..1, f x ≤ I :=
  ge_of_tendsto hI (by
    filter_upwards [Ioo_mem_nhdsGT hA] with e he
    exact rint01_mono f hf hpos e A he.1 he.2.le hA1)

/-! ## Integrability closure -/

/-- ORACLE: spectral-theory/CImpZero.v : RI_opp. -/
theorem RI_opp (f : ℝ → ℝ) (x y : ℝ) (hf : IntervalIntegrable f volume x y) :
    IntervalIntegrable (fun u => -f u) volume x y := hf.neg

/-- ORACLE: spectral-theory/CImpZero.v : RI_max0. -/
theorem RI_max0 (f : ℝ → ℝ) (x y : ℝ) (hf : IntervalIntegrable f volume x y) :
    IntervalIntegrable (fun u => max (f u) 0) volume x y := by
  have h := (hf.add hf.abs).mul_const 2⁻¹
  convert h using 1
  funext u; exact Rmax_0_eq (f u)

/-- ORACLE: spectral-theory/CImpZero.v : cont_pos_RI.
Continuity on `(0,∞)` gives integrability on every `[x,y]`, `0 < x ≤ y`. -/
theorem cont_pos_RI (f : ℝ → ℝ) (hf : ∀ t, 0 < t → ContinuousAt f t) (x y : ℝ) (hx : 0 < x)
    (hxy : x ≤ y) : IntervalIntegrable f volume x y :=
  ContinuousOn.intervalIntegrable_of_Icc hxy fun t ht =>
    (hf t (hx.trans_le ht.1)).continuousWithinAt

/-! ## The complex near-0 integral over `(0,1]` -/

/-- ORACLE: spectral-theory/CImpZero.v : CImp0. Transcribed (componentwise). -/
def CImp0 (f : ℝ → ℂ) (I : ℂ) : Prop :=
  ImproperCv0 (fun u => (f u).re) I.re ∧ ImproperCv0 (fun u => (f u).im) I.im

/-- ORACLE: spectral-theory/CImpZero.v : CImp0. Literal, with the Coq Riemann witnesses. -/
def CImp0_coq (f : ℝ → ℂ)
    (Hre : ∀ x y, 0 < x → x ≤ y → RiemannInt.Riemann_integrable (fun u => (f u).re) x y)
    (Him : ∀ x y, 0 < x → x ≤ y → RiemannInt.Riemann_integrable (fun u => (f u).im) x y)
    (I : ℂ) : Prop :=
  ImproperCv0_coq (fun u => (f u).re) Hre I.re ∧ ImproperCv0_coq (fun u => (f u).im) Him I.im

/-- Bridge: `CImp0 f I` is the limit of `∫_ε^1 f` as `ε → 0⁺`, given gated integrability of
`Re ∘ f`, `Im ∘ f`. Exact. -/
theorem CImp0_iff (f : ℝ → ℂ)
    (hre : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable (fun u => (f u).re) volume x y)
    (him : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable (fun u => (f u).im) volume x y) (I : ℂ) :
    CImp0 f I ↔ Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I) := by
  rw [CImp0, ImproperCv0_iff, ImproperCv0_iff, tendsto_re_im]
  have hf : ∀ e ∈ Ioo (0 : ℝ) 1, IntervalIntegrable f volume e 1 := fun e he =>
    intervalIntegrable_of_re_im (hre e 1 he.1 he.2.le) (him e 1 he.1 he.2.le)
  refine and_congr (tendsto_congr' ?_) (tendsto_congr' ?_)
  · filter_upwards [eventually_mem_Ioo] with e he
    exact (intervalIntegral_re (hf e he)).symm
  · filter_upwards [eventually_mem_Ioo] with e he
    exact (intervalIntegral_im (hf e he)).symm

/-- Bridge: the literal `CImp0` is the limit of `∫_ε^1 f`. Exact, every witness. -/
theorem CImp0_coq_iff (f : ℝ → ℂ)
    (Hre : ∀ x y, 0 < x → x ≤ y → RiemannInt.Riemann_integrable (fun u => (f u).re) x y)
    (Him : ∀ x y, 0 < x → x ≤ y → RiemannInt.Riemann_integrable (fun u => (f u).im) x y)
    (I : ℂ) : CImp0_coq f Hre Him I ↔ Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I) := by
  rw [CImp0_coq, ImproperCv0_coq_iff, ImproperCv0_coq_iff, ← ImproperCv0_iff,
    ← ImproperCv0_iff]
  exact CImp0_iff f (fun x y hx hxy => (Hre x y hx hxy).intervalIntegrable)
    (fun x y hx hxy => (Him x y hx hxy).intervalIntegrable) I

/-- Bridge (one direction): Lebesgue integrability on `(0,1]` gives the improper value
`∫ x in Ioc 0 1, f x`. -/
theorem CImp0_of_integrableOn {f : ℝ → ℂ} (hf : IntegrableOn f (Ioc 0 1)) :
    Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 (∫ x in Ioc 0 1, f x)) := by
  have hI : IntegrableOn f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (integrableOn_Icc_iff_integrableOn_Ioc (f := f) (a := 0) (b := 1)
      (μ := volume) (by simp)).2 hf
  have hc := intervalIntegral.continuousOn_primitive_interval_left hI
  rw [uIcc_of_le zero_le_one] at hc
  have h0 := (hc 0 ⟨le_rfl, zero_le_one⟩).tendsto
  rw [intervalIntegral.integral_of_le zero_le_one] at h0
  exact h0.mono_left (nhdsWithin_le_of_mem
    (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self))

/-- ORACLE: spectral-theory/CImpZero.v : CImp0_triangle. `|∫₀¹ f| ≤ ∫₀¹ |f|`. -/
theorem CImp0_triangle (f : ℝ → ℂ) {I : ℂ} {J : ℝ}
    (hI : Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I))
    (hJ : Tendsto (fun e => ∫ x in e..1, ‖f x‖) (𝓝[>] 0) (𝓝 J)) : ‖I‖ ≤ J :=
  le_of_tendsto_of_tendsto ((continuous_norm.tendsto I).comp hI) hJ (by
    filter_upwards [eventually_mem_Ioo] with e he
    exact intervalIntegral.norm_integral_le_integral_norm he.2.le)

/-- ORACLE: spectral-theory/CImpZero.v : CImp0_add. -/
theorem CImp0_add (f g : ℝ → ℂ) (hf : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable f volume x y)
    (hg : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable g volume x y) {I J : ℂ}
    (hI : Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I))
    (hJ : Tendsto (fun e => ∫ x in e..1, g x) (𝓝[>] 0) (𝓝 J)) :
    Tendsto (fun e => ∫ x in e..1, (f x + g x)) (𝓝[>] 0) (𝓝 (I + J)) := by
  refine (hI.add hJ).congr' ?_
  filter_upwards [eventually_mem_Ioo] with e he
  exact (intervalIntegral.integral_add (hf e 1 he.1 he.2.le) (hg e 1 he.1 he.2.le)).symm

/-- ORACLE: spectral-theory/CImpZero.v : CImp0_cscal. -/
theorem CImp0_cscal (c : ℂ) (g : ℝ → ℂ) {J : ℂ}
    (hJ : Tendsto (fun e => ∫ x in e..1, g x) (𝓝[>] 0) (𝓝 J)) :
    Tendsto (fun e => ∫ x in e..1, c * g x) (𝓝[>] 0) (𝓝 (c * J)) :=
  (hJ.const_mul c).congr fun _ => (intervalIntegral.integral_const_mul c g).symm

/-- ORACLE: spectral-theory/CImpZero.v : CImp0_minus. -/
theorem CImp0_minus (f g : ℝ → ℂ)
    (hf : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable f volume x y)
    (hg : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable g volume x y) {I J : ℂ}
    (hI : Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I))
    (hJ : Tendsto (fun e => ∫ x in e..1, g x) (𝓝[>] 0) (𝓝 J)) :
    Tendsto (fun e => ∫ x in e..1, (f x - g x)) (𝓝[>] 0) (𝓝 (I - J)) := by
  refine (hI.sub hJ).congr' ?_
  filter_upwards [eventually_mem_Ioo] with e he
  exact (intervalIntegral.integral_sub (hf e 1 he.1 he.2.le) (hg e 1 he.1 he.2.le)).symm

/-! ## Absolute convergence ⇒ convergence -/

/-- ORACLE: spectral-theory/CImpZero.v : abs_conv_component0.
A gated-integrable `h` with `|h| ≤ g` on `(0,1]`, `g` improperly integrable, is improperly
integrable on `(0,1]` (the `h⁺/h⁻` split, as in Rocq). -/
theorem abs_conv_component0 (h g : ℝ → ℝ)
    (hg : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable g volume x y) {Ig : ℝ}
    (hh : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable h volume x y)
    (hbound : ∀ x, 0 < x → x ≤ 1 → |h x| ≤ g x)
    (hG : Tendsto (fun e => ∫ x in e..1, g x) (𝓝[>] 0) (𝓝 Ig)) :
    ∃ I, Tendsto (fun e => ∫ x in e..1, h x) (𝓝[>] 0) (𝓝 I) := by
  have hgpos : ∀ x, 0 < x → x ≤ 1 → 0 ≤ g x := fun x hx hx1 =>
    (abs_nonneg _).trans (hbound x hx hx1)
  set hp : ℝ → ℝ := fun u => max (h u) 0
  set hm : ℝ → ℝ := fun u => max (-h u) 0
  have hhp : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable hp volume x y := fun x y hx hxy =>
    RI_max0 h x y (hh x y hx hxy)
  have hhm : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable hm volume x y := fun x y hx hxy =>
    RI_max0 (fun u => -h u) x y (RI_opp h x y (hh x y hx hxy))
  have hpp : ∀ x, 0 < x → x ≤ 1 → 0 ≤ hp x := fun x _ _ => le_max_right _ _
  have hmp : ∀ x, 0 < x → x ≤ 1 → 0 ≤ hm x := fun x _ _ => le_max_right _ _
  have hpg : ∀ x, 0 < x → x ≤ 1 → hp x ≤ g x := fun x hx hx1 =>
    max_le ((le_abs_self _).trans (hbound x hx hx1)) (hgpos x hx hx1)
  have hmg : ∀ x, 0 < x → x ≤ 1 → hm x ≤ g x := fun x hx hx1 =>
    max_le ((neg_le_abs _).trans (hbound x hx hx1)) (hgpos x hx hx1)
  have bnd : ∀ k : ℝ → ℝ, (∀ x y, 0 < x → x ≤ y → IntervalIntegrable k volume x y) →
      (∀ x, 0 < x → x ≤ 1 → k x ≤ g x) →
      ∃ M, ∀ x, 0 < x → x ≤ 1 → ∫ t in x..1, k t ≤ M := fun k hk hkg =>
    ⟨Ig, fun A hA hA1 => (intervalIntegral.integral_mono_on hA1 (hk A 1 hA hA1)
      (hg A 1 hA hA1) fun x hx => hkg x (hA.trans_le hx.1) hx.2).trans
      (rint01_le_improper g hg hG hgpos A hA hA1)⟩
  obtain ⟨Ip, hIp⟩ := improper_bounded_cv0 hp hhp hpp (bnd hp hhp hpg)
  obtain ⟨Im, hIm⟩ := improper_bounded_cv0 hm hhm hmp (bnd hm hhm hmg)
  refine ⟨Ip + -1 * Im, improper_ext0 (fun u => hp u + -1 * hm u) h (fun x _ _ => ?_)
    (improper_linear0 hp hm (-1) hhp hhm hIp hIm)⟩
  simp only [hp, hm]
  rcases le_total (h x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hx, max_eq_right (by linarith)]; ring

/-- ORACLE: spectral-theory/CImpZero.v : CImp0_abs.
A gated-integrable `f : ℝ → ℂ` with `|f| ≤ g` on `(0,1]`, `g` improperly integrable, has a
complex improper integral over `(0,1]`. -/
theorem CImp0_abs (f : ℝ → ℂ) (g : ℝ → ℝ)
    (hg : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable g volume x y) {Ig : ℝ}
    (hre : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable (fun u => (f u).re) volume x y)
    (him : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable (fun u => (f u).im) volume x y)
    (hbound : ∀ x, 0 < x → x ≤ 1 → ‖f x‖ ≤ g x)
    (hG : Tendsto (fun e => ∫ x in e..1, g x) (𝓝[>] 0) (𝓝 Ig)) :
    ∃ I, Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I) := by
  obtain ⟨IR, hIR⟩ := abs_conv_component0 _ g hg hre
    (fun x hx hx1 => (Complex.abs_re_le_norm _).trans (hbound x hx hx1)) hG
  obtain ⟨II, hII⟩ := abs_conv_component0 _ g hg him
    (fun x hx hx1 => (Complex.abs_im_le_norm _).trans (hbound x hx hx1)) hG
  refine ⟨⟨IR, II⟩, (CImp0_iff f hre him _).1 ⟨?_, ?_⟩⟩
  · exact (ImproperCv0_iff _ _).2 hIR
  · exact (ImproperCv0_iff _ _).2 hII

end TDLean.Spectral.CImpZero
