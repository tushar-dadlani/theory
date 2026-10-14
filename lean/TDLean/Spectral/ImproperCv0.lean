/-
  TDLean.Spectral.ImproperCv0

  ORACLE: spectral-theory/ImproperCv0.v

  What the Rocq file proves. The near-0 improper integral `∫₀¹ f = lim_{ε→0⁺} ∫_ε¹ f` for
  integrands singular at `0`: the total partial integral `rint01 f Hf ε` (`∫_ε¹ f` for
  `0 < ε ≤ 1`, else `0`; `Hf : ∀ x y, 0 < x → x ≤ y → Riemann_integrable f x y`),
  `ImproperCv0 f Hf I := ∀ e, (0 < e k ≤ 1) → e → 0 ⇒ rint01 f Hf (e k) → I`, and the toolkit
  `rint01_val`, `rint01_mono` (`f ≥ 0` on `(0,1]`), `improper_welldef0` (one sequence
  suffices for `f ≥ 0`), `improper_bounded_cv0` (`f ≥ 0` and bounded partial integrals ⇒
  the value exists), `improper_linear0`, `improper_ext0` (equal on `(0,1]`), and the
  helpers `cv_infty_recip`, `Un_cv_recip_0`, `inv_ge_1`, `inv_le_1`. All 10 results are
  ported.

  mathlib identifications.
  * `rint01_coq f Hf ε = rint01 f ε` (`rint01_coq_eq`, every witness, via
    `RiemannInt.RiemannInt_eq`), with `rint01 f ε = ∫ x in ε..1, f x` on `(0,1]`.
  * `ImproperCv0 f I ↔ Tendsto (fun ε ↦ ∫ x in ε..1, f x) (𝓝[>] 0) (𝓝 I)` -- exact, no
    hypothesis on `f` (`ImproperCv0_iff`; literal `ImproperCv0_coq_iff`, every witness).
    The Coq results are stated in this filter form.
  * A Lebesgue-integrable `f` on `(0,1]` has improper value `∫ x in Ioc 0 1, f x`
    (`ImproperCv0_of_integrableOn`, one-way; the converse needs `f ≥ 0`, as for
    `ImproperCv1`, and is not formalised).
  * `cv_infty_recip` is `tendsto_inv_nhdsGT_zero`; `Un_cv_recip_0` is
    `Tendsto.inv_tendsto_atTop`. The Coq reparametrisation `ε ↦ 1/ε` through
    `GaussImproper.monotone_seq_transfer` is kept (`tendsto_of_recip`).

  Findings.
  * `Un_cv_recip_0`'s positivity hypothesis `∀ k, 0 < u k` is unnecessary (`u → +∞` already
    forces `u⁻¹ → 0`, with Coq's/mathlib's `0⁻¹ = 0` on the finitely many bad terms).
  * `improper_linear0`, `improper_ext0` need no sign hypothesis (as in the Coq file).
  Lean results report `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ImproperCv1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace TDLean.Spectral.ImproperCv0

open Filter Topology MeasureTheory Set TDLean.Spectral.CoqReals TDLean.Spectral.GaussImproper

/-! ## Reciprocal limit helpers -/

/-- ORACLE: spectral-theory/ImproperCv0.v : cv_infty_recip. -/
theorem cv_infty_recip (e : ℕ → ℝ) (he : ∀ k, 0 < e k) (hcv : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun k => (e k)⁻¹) atTop atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hcv, Eventually.of_forall he⟩)

/-- ORACLE: spectral-theory/ImproperCv0.v : Un_cv_recip_0.
  The positivity hypothesis is not needed. -/
theorem Un_cv_recip_0 (u : ℕ → ℝ) (_hu : ∀ k, 0 < u k) (h : Tendsto u atTop atTop) :
    Tendsto (fun k => (u k)⁻¹) atTop (𝓝 0) :=
  h.inv_tendsto_atTop

/-- ORACLE: spectral-theory/ImproperCv0.v : inv_ge_1. -/
theorem inv_ge_1 (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) : 1 ≤ x⁻¹ := (one_le_inv₀ hx).2 hx1

/-- ORACLE: spectral-theory/ImproperCv0.v : inv_le_1. -/
theorem inv_le_1 (x : ℝ) (hx : 1 ≤ x) : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx

/-! ## The partial integral and the improper predicate -/

/-- ORACLE: spectral-theory/ImproperCv0.v : rint01. `∫_ε¹ f` on `(0,1]`, else `0`. -/
noncomputable def rint01 (f : ℝ → ℝ) (e : ℝ) : ℝ :=
  if 0 < e ∧ e ≤ 1 then ∫ x in e..1, f x else 0

/-- ORACLE: spectral-theory/ImproperCv0.v : rint01. Literal, with the Coq witness `Hf`. -/
noncomputable def rint01_coq (f : ℝ → ℝ)
    (Hf : ∀ x y, 0 < x → x ≤ y → RiemannInt.Riemann_integrable f x y) (e : ℝ) : ℝ :=
  if he : 0 < e then (if he1 : e ≤ 1 then RiemannInt.RiemannInt (Hf e 1 he he1) else 0)
  else 0

/-- ORACLE: spectral-theory/ImproperCv0.v : rint01_val. -/
theorem rint01_val (f : ℝ → ℝ)
    (Hf : ∀ x y, 0 < x → x ≤ y → RiemannInt.Riemann_integrable f x y) (e : ℝ) (he : 0 < e)
    (he1 : e ≤ 1) : rint01_coq f Hf e = RiemannInt.RiemannInt (Hf e 1 he he1) := by
  simp [rint01_coq, he, he1]

/-- Bridge: the literal `rint01` is the interval integral on `(0,1]`, every witness. -/
theorem rint01_coq_eq (f : ℝ → ℝ)
    (Hf : ∀ x y, 0 < x → x ≤ y → RiemannInt.Riemann_integrable f x y) (e : ℝ) :
    rint01_coq f Hf e = rint01 f e := by
  unfold rint01_coq rint01
  by_cases he : 0 < e
  · by_cases he1 : e ≤ 1
    · simp [he, he1, RiemannInt.RiemannInt_eq]
    · simp [he, he1]
  · simp [he]

theorem rint01_of_mem (f : ℝ → ℝ) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    rint01 f e = ∫ x in e..1, f x := if_pos ⟨he, he1⟩

set_option linter.dupNamespace false in
/-- ORACLE: spectral-theory/ImproperCv0.v : ImproperCv0. Transcribed (Coq vocabulary). -/
def ImproperCv0 (f : ℝ → ℝ) (I : ℝ) : Prop :=
  ∀ e : ℕ → ℝ, (∀ k, 0 < e k) → (∀ k, e k ≤ 1) → Un_cv e 0 →
    Un_cv (fun k => rint01 f (e k)) I

/-- ORACLE: spectral-theory/ImproperCv0.v : ImproperCv0. Literal, with the witness. -/
def ImproperCv0_coq (f : ℝ → ℝ)
    (Hf : ∀ x y, 0 < x → x ≤ y → RiemannInt.Riemann_integrable f x y) (I : ℝ) : Prop :=
  ∀ e : ℕ → ℝ, (∀ k, 0 < e k) → (∀ k, e k ≤ 1) → Un_cv e 0 →
    Un_cv (fun k => rint01_coq f Hf (e k)) I

/-- Bridge: `ImproperCv0 f I` is the limit of `∫_ε¹ f` as `ε → 0⁺`. Exact. -/
theorem ImproperCv0_iff (f : ℝ → ℝ) (I : ℝ) :
    ImproperCv0 f I ↔ Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I) := by
  constructor
  · intro h
    rw [tendsto_iff_seq_tendsto]
    intro x hx
    obtain ⟨hx0, hxpos⟩ := tendsto_nhdsWithin_iff.1 hx
    have hx1 : ∀ᶠ k in atTop, x k ≤ 1 := hx0.eventually (Iic_mem_nhds one_pos)
    set x' : ℕ → ℝ := fun k => if 0 < x k ∧ x k ≤ 1 then x k else ((k : ℝ) + 1)⁻¹
    have hin : ∀ k, 0 < x' k ∧ x' k ≤ 1 := fun k => by
      simp only [x']
      split_ifs with hk
      · exact hk
      · exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [k.cast_nonneg (α := ℝ)])⟩
    have heq : ∀ᶠ k in atTop, x' k = x k := by
      filter_upwards [hxpos, hx1] with k hk hk1
      simp [x', show (0 : ℝ) < x k from hk, hk1]
    have h' := (Un_cv_iff _ _).1 (h x' (fun k => (hin k).1) (fun k => (hin k).2)
      ((Un_cv_iff _ _).2 (hx0.congr' (heq.mono fun k hk => hk.symm))))
    refine h'.congr' ?_
    filter_upwards [heq] with k hk
    simp only [Function.comp]
    rw [← hk]; exact rint01_of_mem f (hin k).1 (hin k).2
  · intro h e he0 he1 hcv
    rw [Un_cv_iff] at hcv ⊢
    exact (h.comp (tendsto_nhdsWithin_iff.2 ⟨hcv, Eventually.of_forall he0⟩)).congr
      fun k => (rint01_of_mem f (he0 k) (he1 k)).symm

/-- Bridge: the literal `ImproperCv0` is the limit of `∫_ε¹ f`. Exact, every witness. -/
theorem ImproperCv0_coq_iff (f : ℝ → ℝ)
    (Hf : ∀ x y, 0 < x → x ≤ y → RiemannInt.Riemann_integrable f x y) (I : ℝ) :
    ImproperCv0_coq f Hf I ↔ Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I) := by
  simp only [ImproperCv0_coq, rint01_coq_eq]; exact ImproperCv0_iff f I

/-- Bridge (one direction): a Lebesgue-integrable `f` on `(0,1]` has improper value
  `∫ x in Ioc 0 1, f x`. -/
theorem ImproperCv0_of_integrableOn {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 1)) :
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

/-! ## The Coq results -/

/-- ORACLE: spectral-theory/ImproperCv0.v : rint01_mono. -/
theorem rint01_mono (f : ℝ → ℝ) (hf : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable f volume x y)
    (hpos : ∀ x, 0 < x → x ≤ 1 → 0 ≤ f x) (y x : ℝ) (hy : 0 < y) (hyx : y ≤ x)
    (hx1 : x ≤ 1) : ∫ t in x..1, f t ≤ ∫ t in y..1, f t :=
  intervalIntegral.integral_mono_interval hyx hx1 le_rfl
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hpos t (hy.trans ht.1) ht.2)
    (hf y 1 hy (hyx.trans hx1))

/-- The reparametrisation `F x = ∫_{1/max(1,x)}¹ f`. -/
noncomputable def recipF (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (max 1 x)⁻¹..1, f t

theorem recipF_mono (f : ℝ → ℝ) (hf : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable f volume x y)
    (hpos : ∀ x, 0 < x → x ≤ 1 → 0 ≤ f x) : Monotone (recipF f) := fun x y hxy => by
  have hx : (0 : ℝ) < max 1 x := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hy : (0 : ℝ) < max 1 y := lt_of_lt_of_le one_pos (le_max_left _ _)
  exact rint01_mono f hf hpos _ _ (inv_pos.2 hy) (inv_anti₀ hx (max_le_max le_rfl hxy))
    (inv_le_1 _ (le_max_left _ _))

theorem recipF_inv (f : ℝ → ℝ) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    recipF f e⁻¹ = ∫ t in e..1, f t := by
  simp [recipF, max_eq_right (inv_ge_1 e he he1)]

/-- The limit at `+∞` of `recipF f` is the limit of `∫_ε¹ f` at `0⁺`. -/
theorem tendsto_of_recip (f : ℝ → ℝ) {I : ℝ} (h : Tendsto (recipF f) atTop (𝓝 I)) :
    Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I) := by
  refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  exact recipF_inv f he.1 he.2.le

/-- ORACLE: spectral-theory/ImproperCv0.v : improper_welldef0. -/
theorem improper_welldef0 (f : ℝ → ℝ)
    (hf : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable f volume x y)
    (hpos : ∀ x, 0 < x → x ≤ 1 → 0 ≤ f x) (a : ℕ → ℝ) (I : ℝ) (ha0 : ∀ k, 0 < a k)
    (ha1 : ∀ k, a k ≤ 1) (hacv : Tendsto a atTop (𝓝 0))
    (hI : Tendsto (fun k => ∫ t in a k..1, f t) atTop (𝓝 I)) :
    Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I) := by
  refine tendsto_of_recip f (tendsto_atTop_of_seq (fun x y _ hxy => recipF_mono f hf hpos hxy)
    (a := fun k => (a k)⁻¹) (fun k => (inv_pos.2 (ha0 k)).le) (cv_infty_recip a ha0 hacv) ?_)
  exact hI.congr fun k => (recipF_inv f (ha0 k) (ha1 k)).symm

/-- ORACLE: spectral-theory/ImproperCv0.v : improper_bounded_cv0. -/
theorem improper_bounded_cv0 (f : ℝ → ℝ)
    (hf : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable f volume x y)
    (hpos : ∀ x, 0 < x → x ≤ 1 → 0 ≤ f x)
    (hbnd : ∃ M, ∀ x, 0 < x → x ≤ 1 → ∫ t in x..1, f t ≤ M) :
    ∃ I, Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I) := by
  obtain ⟨M, hM⟩ := hbnd
  have hB : BddAbove (range (recipF f)) := ⟨M, by
    rintro _ ⟨x, rfl⟩
    have hx : (0 : ℝ) < max 1 x := lt_of_lt_of_le one_pos (le_max_left _ _)
    exact hM _ (inv_pos.2 hx) (inv_le_1 _ (le_max_left _ _))⟩
  exact ⟨_, tendsto_of_recip f (tendsto_atTop_ciSup (recipF_mono f hf hpos) hB)⟩

/-- ORACLE: spectral-theory/ImproperCv0.v : improper_linear0. -/
theorem improper_linear0 (f g : ℝ → ℝ) (l : ℝ)
    (hf : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable f volume x y)
    (hg : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable g volume x y) {If Ig : ℝ}
    (hF : Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 If))
    (hG : Tendsto (fun e => ∫ x in e..1, g x) (𝓝[>] 0) (𝓝 Ig)) :
    Tendsto (fun e => ∫ x in e..1, (f x + l * g x)) (𝓝[>] 0) (𝓝 (If + l * Ig)) := by
  refine (hF.add (hG.const_mul l)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  rw [intervalIntegral.integral_add (hf e 1 he.1 he.2.le) ((hg e 1 he.1 he.2.le).const_mul l),
    intervalIntegral.integral_const_mul]

/-- ORACLE: spectral-theory/ImproperCv0.v : improper_ext0. -/
theorem improper_ext0 (f g : ℝ → ℝ) {I : ℝ} (h : ∀ x, 0 < x → x ≤ 1 → f x = g x)
    (hF : Tendsto (fun e => ∫ x in e..1, f x) (𝓝[>] 0) (𝓝 I)) :
    Tendsto (fun e => ∫ x in e..1, g x) (𝓝[>] 0) (𝓝 I) := by
  refine hF.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with e he
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le he.2.le] at hx
  exact h x (he.1.trans_le hx.1) hx.2

end TDLean.Spectral.ImproperCv0
