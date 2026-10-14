/-
  TDLean.Spectral.MellinTailBound

  ORACLE: spectral-theory/MellinTailBound.v

  WHAT IS PROVED. The one result `improper_tail_le`: if `∫₁^∞ f = I` and `∫₁^∞ g = J` as
  improper integrals (Rocq `ImproperCv1`), `|f u| ≤ g u` for `u ≥ 1`, and `X ≥ 1`, then the
  truncation error of `f` is bounded by the tail of `g`:
  `|I - ∫₁^X f| ≤ J - ∫₁^X g`.

  MATHLIB IDENTIFICATIONS. `ImproperCv1 f I` is `Tendsto (fun A ↦ ∫ x in 1..A, f x) atTop
  (𝓝 I)` (`ImproperCv1.ImproperCv1_iff`) and `pint1 f X = ∫ x in 1..X, f x`. The Rocq
  witnesses `Hf, Hg : ∀ a b, Riemann_integrable` become `IntervalIntegrable` hypotheses; the
  literal statement with Rocq witnesses is `improper_tail_le_coq` (via
  `RiemannInt.Riemann_integrable.intervalIntegrable` and `ImproperCv1_coq_iff`). The proof
  is `intervalIntegral.abs_integral_le_integral_abs` + `integral_mono_on` on `[X, A]` and
  `le_of_tendsto_of_tendsto`.

  The repository's `TDLean.FE.Mellin` bricks (ORACLE `MellinTail.v`) work with Lebesgue
  integrals on `Ioi 1` directly; this domination lemma is not among them.

  FINDINGS. True as stated; nothing vacuous. Rocq imports `MellinElem`, `CImproperIntegral`,
  `JacobiTheta` but uses none of them.
  Axioms: Rocq classical Reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ImproperCv1

namespace TDLean.Spectral.MellinTailBound

open Filter Topology MeasureTheory Set TDLean.Spectral.ImproperCv1

/-- ORACLE: spectral-theory/MellinTailBound.v : improper_tail_le.
    `|I - ∫₁^X f| ≤ J - ∫₁^X g` under `|f| ≤ g` on `[1,∞)`. -/
theorem improper_tail_le (f g : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : ∀ a b, IntervalIntegrable g volume a b) (I J X : ℝ)
    (HF : Tendsto (fun A => ∫ x in (1 : ℝ)..A, f x) atTop (𝓝 I))
    (HG : Tendsto (fun A => ∫ x in (1 : ℝ)..A, g x) atTop (𝓝 J))
    (Hdom : ∀ u, 1 ≤ u → |f u| ≤ g u) (HX : 1 ≤ X) :
    |I - ∫ x in (1 : ℝ)..X, f x| ≤ J - ∫ x in (1 : ℝ)..X, g x := by
  have hl : Tendsto (fun A => |(∫ x in (1 : ℝ)..A, f x) - ∫ x in (1 : ℝ)..X, f x|) atTop
      (𝓝 |I - ∫ x in (1 : ℝ)..X, f x|) := (HF.sub_const _).abs
  have hr : Tendsto (fun A => (∫ x in (1 : ℝ)..A, g x) - ∫ x in (1 : ℝ)..X, g x) atTop
      (𝓝 (J - ∫ x in (1 : ℝ)..X, g x)) := HG.sub_const _
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [eventually_ge_atTop X] with A hA
  rw [intervalIntegral.integral_interval_sub_left (hf 1 A) (hf 1 X),
    intervalIntegral.integral_interval_sub_left (hg 1 A) (hg 1 X)]
  refine (intervalIntegral.abs_integral_le_integral_abs hA).trans ?_
  exact intervalIntegral.integral_mono_on hA (hf X A).abs (hg X A)
    fun u hu => Hdom u (HX.trans hu.1)

/-- ORACLE: spectral-theory/MellinTailBound.v : improper_tail_le.
    Literal form, with Rocq's Riemann-integrability witnesses and `ImproperCv1`. -/
theorem improper_tail_le_coq (f : ℝ → ℝ) (Hf : ∀ a b, RiemannInt.Riemann_integrable f a b)
    (g : ℝ → ℝ) (Hg : ∀ a b, RiemannInt.Riemann_integrable g a b) (I J X : ℝ)
    (HF : ImproperCv1_coq f Hf I) (HG : ImproperCv1_coq g Hg J)
    (Hdom : ∀ u, 1 ≤ u → |f u| ≤ g u) (HX : 1 ≤ X) :
    |I - pint1_coq f Hf X| ≤ J - pint1_coq g Hg X := by
  rw [pint1_coq_eq, pint1_coq_eq]
  exact improper_tail_le f g (fun a b => (Hf a b).intervalIntegrable)
    (fun a b => (Hg a b).intervalIntegrable) I J X ((ImproperCv1_coq_iff _ _ _).1 HF)
    ((ImproperCv1_coq_iff _ _ _).1 HG) Hdom HX

end TDLean.Spectral.MellinTailBound
