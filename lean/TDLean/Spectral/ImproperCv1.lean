/-
  TDLean.Spectral.ImproperCv1

  ORACLE: spectral-theory/ImproperCv1.v

  (Ported because `CImproperIntegral.v` requires it.)

  What the Rocq file proves. The base-1 improper integral `∫₁^∞ f = I`, defined as
  `ImproperCv1 f Hf I := ∀ b ≥ 1, b → ∞ ⇒ pint1 f (b k) → I` with `pint1 f A := ∫₁^A f`
  (RiemannInt; `Hf : ∀ a b, Riemann_integrable f a b`), and its toolkit:
  `pint1_mono` (`f ≥ 0`), `improper_welldef1` (one sequence suffices for `f ≥ 0`),
  `improper_bounded_cv` (`f ≥ 0`, bounded partial integrals ⇒ the value exists),
  `improper_linear` (`∫ (f + l g) = ∫ f + l ∫ g`), `improper_ext` (equal on `[1,∞)`), and the
  sequence helpers `Un_cv_ext`, `Un_cv_const`, `cv_infty_1_INR`.

  mathlib identification.
  * `pint1 f A = ∫ x in 1..A, f x`. The literal Coq objects with the witness `Hf` are
    `pint1_coq` / `ImproperCv1_coq`; `ImproperCv1_coq_iff` identifies them with the limit
    of `∫₁^A f`, for every witness (via `RiemannInt.RiemannInt_eq`).
  * `ImproperCv1 f I ↔ Tendsto (fun A ↦ ∫ x in 1..A, f x) atTop (𝓝 I)` -- exact, no
    hypothesis on `f` (`ImproperCv1_iff`).
  * For `f ≥ 0` on `[1,∞)` and locally integrable: `ImproperCv1 f I ↔
    IntegrableOn f (Ioi 1) ∧ ∫ x in Ioi 1, f x = I` (`ImproperCv1_iff_integral_Ioi`) --
    exact under those hypotheses.
  * Gap: for signed `f` the Coq improper integral is the *conditionally* convergent
    improper Riemann integral; it does not imply Lebesgue integrability on `(1,∞)`
    (`sin x / x` is the classical example; not formalised here). The one-directional
    bridge `ImproperCv1_of_integrableOn` (Lebesgue-integrable ⇒ ImproperCv1 with the same
    value) holds unconditionally.
  The Coq results are stated with `Tendsto (fun A ↦ ∫ x in 1..A, f x) atTop (𝓝 I)`; the Coq
  witnesses `Hf` become `IntervalIntegrable` hypotheses where an integral identity needs
  them.

  Findings. None.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.GaussImproper
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace TDLean.Spectral.ImproperCv1

open Filter Topology MeasureTheory Set TDLean.Spectral.CoqReals TDLean.Spectral.GaussImproper

/-! ## Sequence helpers -/

/-- ORACLE: spectral-theory/ImproperCv1.v : Un_cv_ext. -/
theorem Un_cv_ext {u v : ℕ → ℝ} {L : ℝ} (h : ∀ n, u n = v n)
    (hu : Tendsto u atTop (𝓝 L)) : Tendsto v atTop (𝓝 L) := by
  rwa [show v = u from funext fun n => (h n).symm]

/-- ORACLE: spectral-theory/ImproperCv1.v : Un_cv_const. -/
theorem Un_cv_const (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/ImproperCv1.v : cv_infty_1_INR. -/
theorem cv_infty_1_INR : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop :=
  tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop

/-! ## Transcriptions and bridges -/

/-- ORACLE: spectral-theory/ImproperCv1.v : pint1. `∫₁^A f`. -/
noncomputable def pint1 (f : ℝ → ℝ) (A : ℝ) : ℝ := ∫ x in (1 : ℝ)..A, f x

set_option linter.dupNamespace false in
/-- ORACLE: spectral-theory/ImproperCv1.v : ImproperCv1. Transcribed (Coq vocabulary). -/
def ImproperCv1 (f : ℝ → ℝ) (I : ℝ) : Prop :=
  ∀ b : ℕ → ℝ, (∀ k, 1 ≤ b k) → cv_infty b → Un_cv (fun k => pint1 f (b k)) I

/-- Bridge: `ImproperCv1 f I` is the limit of `∫₁^A f` at `+∞`. Exact. -/
theorem ImproperCv1_iff (f : ℝ → ℝ) (I : ℝ) :
    ImproperCv1 f I ↔ Tendsto (fun A => ∫ x in (1 : ℝ)..A, f x) atTop (𝓝 I) :=
  seq_tendsto_iff (pint1 f) 1 I

/-- ORACLE: spectral-theory/ImproperCv1.v : pint1. Literal, with the Coq witness `Hf`. -/
noncomputable def pint1_coq (f : ℝ → ℝ) (Hf : ∀ a b, RiemannInt.Riemann_integrable f a b)
    (A : ℝ) : ℝ :=
  RiemannInt.RiemannInt (Hf 1 A)

/-- Bridge: the literal `pint1` is the interval integral, for every witness. Exact. -/
theorem pint1_coq_eq (f : ℝ → ℝ) (Hf : ∀ a b, RiemannInt.Riemann_integrable f a b) (A : ℝ) :
    pint1_coq f Hf A = pint1 f A :=
  RiemannInt.RiemannInt_eq _

/-- ORACLE: spectral-theory/ImproperCv1.v : ImproperCv1. Literal, with the witness. -/
def ImproperCv1_coq (f : ℝ → ℝ) (Hf : ∀ a b, RiemannInt.Riemann_integrable f a b)
    (I : ℝ) : Prop :=
  ∀ b : ℕ → ℝ, (∀ k, 1 ≤ b k) → cv_infty b → Un_cv (fun k => pint1_coq f Hf (b k)) I

/-- Bridge: the literal `ImproperCv1` is the limit of `∫₁^A f`. Exact, every witness. -/
theorem ImproperCv1_coq_iff (f : ℝ → ℝ) (Hf : ∀ a b, RiemannInt.Riemann_integrable f a b)
    (I : ℝ) :
    ImproperCv1_coq f Hf I ↔ Tendsto (fun A => ∫ x in (1 : ℝ)..A, f x) atTop (𝓝 I) := by
  simp only [ImproperCv1_coq, pint1_coq_eq]; exact ImproperCv1_iff f I

/-- Bridge (one direction, no sign condition): a Lebesgue-integrable `f` on `(1,∞)` has
    Coq improper integral `∫ x in Ioi 1, f x`. -/
theorem ImproperCv1_of_integrableOn {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 1)) :
    ImproperCv1 f (∫ x in Ioi 1, f x) :=
  (ImproperCv1_iff _ _).2 (intervalIntegral_tendsto_integral_Ioi 1 hf tendsto_id)

/-- Bridge (nonnegative integrands): `ImproperCv1` is Lebesgue integrability on `(1,∞)`
    together with the value. Exact under `f ≥ 0` on `[1,∞)` and local integrability. -/
theorem ImproperCv1_iff_integral_Ioi {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hpos : ∀ x, 1 ≤ x → 0 ≤ f x) (I : ℝ) :
    ImproperCv1 f I ↔ IntegrableOn f (Ioi 1) ∧ ∫ x in Ioi 1, f x = I := by
  rw [ImproperCv1_iff]
  constructor
  · intro h
    have hnorm : Tendsto (fun A => ∫ x in (1 : ℝ)..A, ‖f x‖) atTop (𝓝 I) := by
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with A hA
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hA] at hx
      exact (Real.norm_of_nonneg (hpos x hx.1)).symm
    have hint : IntegrableOn f (Ioi 1) :=
      integrableOn_Ioi_of_intervalIntegral_norm_tendsto I 1
        (fun A => (hf 1 A).1.mono_set (Ioc_subset_Ioc le_rfl le_rfl)) tendsto_id hnorm
    exact ⟨hint, tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id) h⟩
  · rintro ⟨hint, rfl⟩
    exact intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id

/-! ## The Coq results -/

/-- ORACLE: spectral-theory/ImproperCv1.v : pint1_mono. -/
theorem pint1_mono (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hpos : ∀ x, 1 ≤ x → 0 ≤ f x) (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    ∫ t in (1 : ℝ)..x, f t ≤ ∫ t in (1 : ℝ)..y, f t :=
  intervalIntegral.integral_mono_interval le_rfl hx hxy
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hpos t ht.1.le) (hf 1 y)

/-- ORACLE: spectral-theory/ImproperCv1.v : improper_welldef1. -/
theorem improper_welldef1 (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hpos : ∀ x, 1 ≤ x → 0 ≤ f x) (a : ℕ → ℝ) (I : ℝ) (ha1 : ∀ k, 1 ≤ a k)
    (ha : Tendsto a atTop atTop)
    (hI : Tendsto (fun k => ∫ t in (1 : ℝ)..a k, f t) atTop (𝓝 I)) :
    Tendsto (fun A => ∫ t in (1 : ℝ)..A, f t) atTop (𝓝 I) := by
  -- clamp to `[1,∞)` and use the base-0 transfer
  set G : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..max 1 x, f t
  have hG : ∀ x y, 0 ≤ x → x ≤ y → G x ≤ G y := fun x y _ hxy =>
    pint1_mono f hf hpos _ _ (le_max_left _ _) (max_le_max le_rfl hxy)
  have hGa : Tendsto (fun k => G (a k)) atTop (𝓝 I) :=
    hI.congr fun k => by simp only [G, max_eq_right (ha1 k)]
  refine (tendsto_atTop_of_seq hG (fun k => zero_le_one.trans (ha1 k)) ha hGa).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp only [G, max_eq_right hx]

/-- ORACLE: spectral-theory/ImproperCv1.v : improper_bounded_cv. -/
theorem improper_bounded_cv (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hpos : ∀ x, 1 ≤ x → 0 ≤ f x) (hbnd : ∃ M, ∀ A, 1 ≤ A → ∫ t in (1 : ℝ)..A, f t ≤ M) :
    ∃ I, Tendsto (fun A => ∫ t in (1 : ℝ)..A, f t) atTop (𝓝 I) := by
  obtain ⟨M, hM⟩ := hbnd
  set G : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..max 1 x, f t
  have hG : Monotone G := fun x y hxy =>
    pint1_mono f hf hpos _ _ (le_max_left _ _) (max_le_max le_rfl hxy)
  have hB : BddAbove (range G) := ⟨M, by rintro _ ⟨x, rfl⟩; exact hM _ (le_max_left _ _)⟩
  refine ⟨_, (tendsto_atTop_ciSup hG hB).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp only [G, max_eq_right hx]

/-- ORACLE: spectral-theory/ImproperCv1.v : improper_linear. -/
theorem improper_linear (f g : ℝ → ℝ) (l : ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b) {If Ig : ℝ}
    (hF : Tendsto (fun A => ∫ t in (1 : ℝ)..A, f t) atTop (𝓝 If))
    (hG : Tendsto (fun A => ∫ t in (1 : ℝ)..A, g t) atTop (𝓝 Ig)) :
    Tendsto (fun A => ∫ t in (1 : ℝ)..A, (f t + l * g t)) atTop (𝓝 (If + l * Ig)) :=
  (hF.add (hG.const_mul l)).congr fun A => by
    rw [intervalIntegral.integral_add (hf 1 A) ((hg 1 A).const_mul l),
      intervalIntegral.integral_const_mul]

/-- ORACLE: spectral-theory/ImproperCv1.v : improper_ext. -/
theorem improper_ext (f g : ℝ → ℝ) {I : ℝ} (h : ∀ x, 1 ≤ x → f x = g x)
    (hF : Tendsto (fun A => ∫ t in (1 : ℝ)..A, f t) atTop (𝓝 I)) :
    Tendsto (fun A => ∫ t in (1 : ℝ)..A, g t) atTop (𝓝 I) := by
  refine hF.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with A hA
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hA] at hx
  exact h x hx.1

end TDLean.Spectral.ImproperCv1
