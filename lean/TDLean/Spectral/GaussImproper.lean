/-
  TDLean.Spectral.GaussImproper

  ORACLE: spectral-theory/GaussImproper.v

  (Ported because `ImproperCv1.v`, required by `CImproperIntegral.v`, requires it.)

  What the Rocq file proves. `monotone_seq_transfer`: if `F` is nondecreasing on `[0,∞)` and
  `F (a k) → I` along one sequence `a k → ∞` (`a k ≥ 0`), then `F (b k) → I` along every
  such sequence. With `pint A := ∫₀^A f` (RiemannInt, `f` integrable on every interval) and
  `ImproperCv I := ∀ b ≥ 0, b → ∞ ⇒ pint (b k) → I`, it proves `pint_mono` (for `f ≥ 0`) and
  `improper_welldef` (one sequence pins the improper integral).

  mathlib identification.
  * `pint f A = ∫ x in 0..A, f x`. The literal Coq objects, with the Riemann witness
    `Hint`, are `pint_coq` / `ImproperCv_coq`; `pint_coq_eq` and `ImproperCv_coq_iff`
    identify them with the interval-integral versions for every witness (via
    `RiemannInt.RiemannInt_eq`).
  * `ImproperCv f I ↔ Tendsto (fun A ↦ ∫ x in 0..A, f x) atTop (𝓝 I)` -- exact, with no
    hypothesis on `f` (`ImproperCv_iff`): the sequential definition is the sequential
    characterisation of a limit at `+∞`, and the side condition `b k ≥ 0` is harmless.
  * The heart, `monotone_seq_transfer`, is the statement that a function monotone on
    `[0,∞)` with a limit along one sequence tending to `∞` has that limit at `atTop`
    (`tendsto_atTop_of_seq`).
  Results are stated with `Tendsto … atTop (𝓝 I)`.

  Findings. None. The Coq `Section` variables `f`, `Hint` become explicit arguments /
  `IntervalIntegrable` hypotheses.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.CoqReals
import TDLean.Spectral.RiemannInt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace TDLean.Spectral.GaussImproper

open Filter Topology MeasureTheory TDLean.Spectral.CoqReals

/-- Sequential limits at `+∞` with sequences bounded below by `c`. Exact. -/
theorem seq_tendsto_iff (P : ℝ → ℝ) (c I : ℝ) :
    (∀ b : ℕ → ℝ, (∀ k, c ≤ b k) → cv_infty b → Un_cv (fun k => P (b k)) I) ↔
      Tendsto P atTop (𝓝 I) := by
  simp only [cv_infty_iff, Un_cv_iff]
  refine ⟨fun h => tendsto_iff_seq_tendsto.2 fun x hx => ?_, fun h b _ hb => h.comp hb⟩
  have hb : Tendsto (fun k => max c (x k)) atTop atTop :=
    tendsto_atTop_mono (fun k => le_max_right _ _) hx
  refine (h _ (fun k => le_max_left _ _) hb).congr' ?_
  filter_upwards [hx.eventually_ge_atTop c] with k hk
  simp [max_eq_right hk]

/-- The core: monotone on `[0,∞)` plus a limit along one sequence gives the limit at `+∞`. -/
theorem tendsto_atTop_of_seq {F : ℝ → ℝ} {I : ℝ}
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → F x ≤ F y) {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha : Tendsto a atTop atTop) (hI : Tendsto (fun k => F (a k)) atTop (𝓝 I)) :
    Tendsto F atTop (𝓝 I) := by
  have hle : ∀ x, 0 ≤ x → F x ≤ I := fun x hx =>
    ge_of_tendsto hI (by
      filter_upwards [ha.eventually_ge_atTop x] with k hk
      exact hmono x (a k) hx hk)
  rw [tendsto_order]
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨k, hk⟩ := (hI.eventually (lt_mem_nhds hl)).exists
    filter_upwards [eventually_ge_atTop (a k)] with x hx
    exact hk.trans_le (hmono _ _ (ha0 k) hx)
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact (hle x hx).trans_lt hu

/-- ORACLE: spectral-theory/GaussImproper.v : monotone_seq_transfer. -/
theorem monotone_seq_transfer (F : ℝ → ℝ) (I : ℝ)
    (hmono : ∀ x y, 0 ≤ x → x ≤ y → F x ≤ F y) (a : ℕ → ℝ) (ha0 : ∀ k, 0 ≤ a k)
    (ha : Tendsto a atTop atTop) (hI : Tendsto (fun k => F (a k)) atTop (𝓝 I))
    (b : ℕ → ℝ) (_hb0 : ∀ k, 0 ≤ b k) (hb : Tendsto b atTop atTop) :
    Tendsto (fun k => F (b k)) atTop (𝓝 I) :=
  (tendsto_atTop_of_seq hmono ha0 ha hI).comp hb

/-- ORACLE: spectral-theory/GaussImproper.v : pint. `∫₀^A f` (Riemann ↦ interval integral). -/
noncomputable def pint (f : ℝ → ℝ) (A : ℝ) : ℝ := ∫ x in (0 : ℝ)..A, f x

/-- ORACLE: spectral-theory/GaussImproper.v : pint_mono. -/
theorem pint_mono (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hpos : ∀ x, 0 ≤ x → 0 ≤ f x) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    pint f x ≤ pint f y :=
  intervalIntegral.integral_mono_interval le_rfl hx hxy
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hpos t ht.1.le) (hf 0 y)

/-- ORACLE: spectral-theory/GaussImproper.v : ImproperCv. Transcribed (Coq vocabulary). -/
def ImproperCv (f : ℝ → ℝ) (I : ℝ) : Prop :=
  ∀ b : ℕ → ℝ, (∀ k, 0 ≤ b k) → cv_infty b → Un_cv (fun k => pint f (b k)) I

/-- Bridge: `ImproperCv f I` is the limit of `∫₀^A f` as `A → ∞`. Exact. -/
theorem ImproperCv_iff (f : ℝ → ℝ) (I : ℝ) :
    ImproperCv f I ↔ Tendsto (fun A => ∫ x in (0 : ℝ)..A, f x) atTop (𝓝 I) :=
  seq_tendsto_iff (pint f) 0 I

/-- ORACLE: spectral-theory/GaussImproper.v : pint. Literal, with the Coq witness `Hint`. -/
noncomputable def pint_coq (f : ℝ → ℝ) (Hint : ∀ a b, RiemannInt.Riemann_integrable f a b)
    (A : ℝ) : ℝ :=
  RiemannInt.RiemannInt (Hint 0 A)

/-- Bridge: the literal `pint` is the interval integral, for every witness. Exact. -/
theorem pint_coq_eq (f : ℝ → ℝ) (Hint : ∀ a b, RiemannInt.Riemann_integrable f a b) (A : ℝ) :
    pint_coq f Hint A = pint f A :=
  RiemannInt.RiemannInt_eq _

/-- ORACLE: spectral-theory/GaussImproper.v : ImproperCv. Literal, with the witness. -/
def ImproperCv_coq (f : ℝ → ℝ) (Hint : ∀ a b, RiemannInt.Riemann_integrable f a b)
    (I : ℝ) : Prop :=
  ∀ b : ℕ → ℝ, (∀ k, 0 ≤ b k) → cv_infty b → Un_cv (fun k => pint_coq f Hint (b k)) I

/-- Bridge: the literal `ImproperCv` is the limit of `∫₀^A f`. Exact, every witness. -/
theorem ImproperCv_coq_iff (f : ℝ → ℝ) (Hint : ∀ a b, RiemannInt.Riemann_integrable f a b)
    (I : ℝ) :
    ImproperCv_coq f Hint I ↔ Tendsto (fun A => ∫ x in (0 : ℝ)..A, f x) atTop (𝓝 I) := by
  simp only [ImproperCv_coq, pint_coq_eq]; exact ImproperCv_iff f I

/-- ORACLE: spectral-theory/GaussImproper.v : improper_welldef. -/
theorem improper_welldef (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hpos : ∀ x, 0 ≤ x → 0 ≤ f x) (a : ℕ → ℝ) (I : ℝ) (ha0 : ∀ k, 0 ≤ a k)
    (ha : Tendsto a atTop atTop) (hI : Tendsto (fun k => ∫ x in (0 : ℝ)..a k, f x) atTop (𝓝 I)) :
    Tendsto (fun A => ∫ x in (0 : ℝ)..A, f x) atTop (𝓝 I) :=
  tendsto_atTop_of_seq (pint_mono f hf hpos) ha0 ha hI

/-- The target the Rocq scaffold was built for: `∫₀^∞ e^{-x²} dx = √π / 2`, as an improper
  integral in the Rocq sense (`integral_gaussian_Ioi`). Not stated in the Rocq file. -/
theorem improperCv_gaussian :
    ImproperCv (fun x : ℝ => Real.exp (-x ^ 2)) (Real.sqrt Real.pi / 2) := by
  rw [ImproperCv_iff]
  have hI : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2)) (Set.Ioi 0) := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Set.Ioi (0:ℝ))
    simpa using this
  have h := intervalIntegral_tendsto_integral_Ioi 0 hI Filter.tendsto_id
  have hv : ∫ x in Set.Ioi (0:ℝ), Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
    have := integral_gaussian_Ioi 1
    simpa using this
  rw [hv] at h
  exact h

end TDLean.Spectral.GaussImproper
