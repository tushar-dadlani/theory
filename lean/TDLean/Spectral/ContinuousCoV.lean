/-
  TDLean.Spectral.ContinuousCoV

  ORACLE: spectral-theory/ContinuousCoV.v

  What the Rocq file proves.
  * `FTC_antideriv`: `f` continuous on `[a,b]`, `antiderivative f G a b` ⇒
    `∫ₐᵇ f = G b - G a`.
  * `cov_continuous`: for a `C1_fun` `g` (differentiable everywhere, continuous
    derivative) with `g a ≤ g t ≤ g b` on `[a,b]` and `f` continuous on `[g a, g b]`,
    `∫ₐᵇ f (g t) g'(t) dt = ∫_{g a}^{g b} f`.

  mathlib identification.
  * `antiderivative f G a b ↔ (∀ x ∈ Icc a b, HasDerivAt G (f x) x) ∧ a ≤ b`
    (`CoqReals.antiderivative_iff`), `continuity_pt ↔ ContinuousAt`; `FTC_antideriv` is
    `intervalIntegral.integral_eq_sub_of_hasDerivAt`.
  * A `C1_fun` is a pair `g, g'` with `∀ t, HasDerivAt g (g' t) t` and `Continuous g'`
    (Coq: `derive g (diff0 g) = g'`, `cont1`). `cov_continuous` is
    `intervalIntegral.integral_comp_mul_deriv''`.
  * The Riemann-integrability witnesses `prL`, `prR` of the Coq statements are dropped:
    under the hypotheses both integrands are continuous on the relevant intervals.

  Findings. The hypothesis `g a ≤ g t ≤ g b` is only used to place `g '' [a,b]` inside
  `[g a, g b]`, where `f` is continuous; mathlib's version needs just continuity of `f` on
  `g '' [a,b]` (so it also covers non-monotone substitutions).
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.CoqReals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace TDLean.Spectral.ContinuousCoV

open Set MeasureTheory TDLean.Spectral.CoqReals

theorem continuousOn_of_forall_continuousAt' {f : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ x ∈ s, ContinuousAt f x) : ContinuousOn f s :=
  fun x hx => (h x hx).continuousWithinAt

/-- ORACLE: spectral-theory/ContinuousCoV.v : FTC_antideriv. -/
theorem FTC_antideriv (f G : ℝ → ℝ) (a b : ℝ) (h : a ≤ b)
    (hc : ∀ x, a ≤ x → x ≤ b → ContinuousAt f x)
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (f x) x) : ∫ x in a..b, f x = G b - G a := by
  rw [← uIcc_of_le h] at hG
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt hG ?_
  refine (continuousOn_of_forall_continuousAt' fun x hx => ?_).intervalIntegrable
  rw [uIcc_of_le h] at hx
  exact hc x hx.1 hx.2

/-- `FTC_antideriv` with the Coq `antiderivative` and `continuity_pt` literally. -/
theorem FTC_antideriv_coq (f G : ℝ → ℝ) (a b : ℝ) (h : a ≤ b)
    (hc : ∀ x, a ≤ x → x ≤ b → continuity_pt f x) (hG : antiderivative f G a b) :
    ∫ x in a..b, f x = G b - G a :=
  FTC_antideriv f G a b h (fun x h1 h2 => (continuity_pt_iff f x).1 (hc x h1 h2))
    ((antiderivative_iff f G a b).1 hG).1

/-- The local change of variables (shared with `LocalCoV.cov_local`). -/
theorem cov_core (g g' f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hg : ∀ t, a ≤ t → t ≤ b → HasDerivAt g (g' t) t)
    (hg' : ∀ t, a ≤ t → t ≤ b → ContinuousAt g' t)
    (hmap : ∀ t, a ≤ t → t ≤ b → g a ≤ g t ∧ g t ≤ g b)
    (hf : ∀ u, g a ≤ u → u ≤ g b → ContinuousAt f u) :
    ∫ t in a..b, f (g t) * g' t = ∫ u in g a..g b, f u := by
  have hI : ∀ {t}, t ∈ uIcc a b → a ≤ t ∧ t ≤ b := fun {t} ht => by
    rw [uIcc_of_le hab] at ht; exact ht
  have := intervalIntegral.integral_comp_mul_deriv'' (f := g) (f' := g') (g := f)
    (continuousOn_of_forall_continuousAt' fun t ht =>
      (hg t (hI ht).1 (hI ht).2).continuousAt)
    (fun t ht => by
      rw [min_eq_left hab, max_eq_right hab] at ht
      exact (hg t ht.1.le ht.2.le).hasDerivWithinAt)
    (continuousOn_of_forall_continuousAt' fun t ht => hg' t (hI ht).1 (hI ht).2)
    (continuousOn_of_forall_continuousAt' fun u hu => by
      obtain ⟨t, ht, rfl⟩ := hu
      exact hf _ (hmap t (hI ht).1 (hI ht).2).1 (hmap t (hI ht).1 (hI ht).2).2)
  simpa [Function.comp_def] using this

/-- ORACLE: spectral-theory/ContinuousCoV.v : cov_continuous. (`g : C1_fun` as `g, g'`.) -/
theorem cov_continuous (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hmap : ∀ t, a ≤ t → t ≤ b → g a ≤ g t ∧ g t ≤ g b)
    (hf : ∀ u, g a ≤ u → u ≤ g b → ContinuousAt f u) :
    ∫ t in a..b, f (g t) * g' t = ∫ u in g a..g b, f u :=
  cov_core g g' f a b hab (fun t _ _ => hg t) (fun _ _ _ => hg'.continuousAt) hmap hf

end TDLean.Spectral.ContinuousCoV
