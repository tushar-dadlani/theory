/-
  TDLean.Spectral.CIdentityRealDom

  ORACLE: spectral-theory/CIdentityRealDom.v

  What the Rocq file proves. `CIdentityReal` with a domain-restricted chain:
  * `chain_vanishes_real_D`: if `fseq (k+1) = (fseq k)'` at the points of a real interval
    `|x − a₀| < ε` and `fseq 0` vanishes there, every `fseq k` vanishes there;
  * `identity_on_disk_D`: for `0 < R`, `0 < ε ≤ R + 1`, a chain differentiable on the disc
    `‖z − a₀‖ < R + 1`, pointwise continuous everywhere, bounded on the circle `‖z − a₀‖ = R`,
    whose head vanishes on `|x − a₀| < ε`, has `fseq 0 (w + a₀) = 0` for `‖w‖ < R`.

  Transcription. `mkC x 0` is `(x : ℂ)`, `is_Cderiv` is `HasDerivAt`, `Cmod` is `‖·‖`,
  `arc` is `CPathIntegral.arc`, `Cadd w (mkC a0 0)` is `w + a0`.

  mathlib identifications (beyond Rocq). The honest conclusion is `fseq 0 = 0` on the whole
  disc `‖z − a₀‖ < R + 1` (`identity_on_ball_D`, by `CIdentityZeroDom.identity_at_zero_ball`,
  i.e. mathlib's Taylor expansion). The genuine identity theorem on a domain
  (`eqOn_zero_of_eq_zero_on_real_interval`): `f` complex-differentiable on an open
  preconnected `U` containing `a₀` and vanishing on a real interval about `a₀` vanishes on `U`
  (mathlib's `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`).

  Findings. Both statements are true and not vacuous (the zero chain satisfies them). The
  conclusion of `identity_on_disk_D` is weaker than its hypotheses give
  (`identity_on_ball_D`), and `0 < R`, the pointwise continuity `Fptc` and the circle bound
  `Hbd` are unused.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CIdentityReal
import TDLean.Spectral.CIdentityZeroDom
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace TDLean.Spectral.CIdentityRealDom

open Complex Metric Filter Topology TDLean.Spectral.CSegInt TDLean.Spectral.CPathIntegral

/-- ORACLE: spectral-theory/CIdentityRealDom.v : chain_vanishes_real_D.
A chain differentiable along a real interval whose head vanishes there vanishes there at every
level. -/
theorem chain_vanishes_real_D (fseq : ℕ → ℂ → ℂ) (a0 eps : ℝ) (_Heps : 0 < eps)
    (Hchain_int : ∀ k (x : ℝ), |x - a0| < eps → HasDerivAt (fseq k) (fseq (k + 1) x) x)
    (Hvan0 : ∀ x : ℝ, |x - a0| < eps → fseq 0 x = 0) :
    ∀ k (x : ℝ), |x - a0| < eps → fseq k x = 0 := by
  intro k
  induction k with
  | zero => exact Hvan0
  | succ k ih =>
    intro x hx
    refine CIdentityReal.real_deriv_zero (fseq k) (fseq (k + 1)) x (eps - |x - a0|)
      (by linarith) (Hchain_int k x hx) fun x' hx' => ih x' ?_
    calc |x' - a0| = |(x' - x) + (x - a0)| := by ring_nf
      _ ≤ |x' - x| + |x - a0| := abs_add_le _ _
      _ < eps := by linarith

/-- Beyond Rocq (honest `identity_on_disk_D`): the disc-restricted chain hypothesis and the
vanishing on the interval alone give `fseq 0 = 0` on the whole disc `‖z − a₀‖ < R + 1`. -/
theorem identity_on_ball_D (fseq : ℕ → ℂ → ℂ) (Rr a0 eps : ℝ) (Heps : 0 < eps)
    (Heps1 : eps ≤ Rr + 1)
    (Hchain_disk : ∀ k (z : ℂ), ‖z - a0‖ < Rr + 1 → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Hvan0 : ∀ x : ℝ, |x - a0| < eps → fseq 0 x = 0) :
    ∀ z : ℂ, ‖z - a0‖ < Rr + 1 → fseq 0 z = 0 := by
  have Hint : ∀ k (x : ℝ), |x - a0| < eps → HasDerivAt (fseq k) (fseq (k + 1) x) x := by
    intro k x hx
    refine Hchain_disk k x ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith
  have Hvan := chain_vanishes_real_D fseq a0 eps Heps Hint Hvan0
  have H := CIdentityZeroDom.identity_at_zero_ball (Rr := Rr)
    (fseq := fun k z => fseq k (z + a0))
    (fun k z hz => (Hchain_disk k (z + a0) (by simpa using hz)).comp_add_const z (a0 : ℂ))
    (fun k => by simpa using Hvan k a0 (by simpa using Heps))
  intro z hz
  simpa using H (z - a0) (mem_ball_zero_iff.2 hz)

/-- ORACLE: spectral-theory/CIdentityRealDom.v : identity_on_disk_D.
The disc-restricted identity theorem about a real point: `fseq 0 (w + a₀) = 0` for `‖w‖ < R`. -/
theorem identity_on_disk_D (fseq : ℕ → ℂ → ℂ) (Rr a0 eps : ℝ) (w : ℂ) (_HR : 0 < Rr)
    (Heps : 0 < eps) (Heps1 : eps ≤ Rr + 1)
    (Hchain_disk : ∀ k (z : ℂ), ‖z - a0‖ < Rr + 1 → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (_Fptc : ∀ k z e, 0 < e → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fseq k z' - fseq k z‖ < e)
    (_Hbd : ∀ k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u + a0)‖ ≤ Mf)
    (Hvan0 : ∀ x : ℝ, |x - a0| < eps → fseq 0 x = 0) (Hw : ‖w‖ < Rr) :
    fseq 0 (w + a0) = 0 :=
  identity_on_ball_D fseq Rr a0 eps Heps Heps1 Hchain_disk Hvan0 _
    (by simpa using Hw.trans (lt_add_one Rr))

/-- Beyond Rocq: **identity theorem from a real interval on a domain** (mathlib form). -/
theorem eqOn_zero_of_eq_zero_on_real_interval {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hf : DifferentiableOn ℂ f U) {a0 eps : ℝ} (ha : (a0 : ℂ) ∈ U)
    (Heps : 0 < eps) (Hvan : ∀ x : ℝ, |x - a0| < eps → f x = 0) : Set.EqOn f 0 U := by
  refine (hf.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero hc ha ?_
  have hT : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] a0) (𝓝[≠] (a0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto a0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact fun h => hx (Complex.ofReal_injective h)
  have hfr : ∃ᶠ x : ℝ in 𝓝[≠] a0, f (x : ℂ) = 0 := by
    refine Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a0 Heps)] with x hx
    exact Hvan x (by simpa [Real.dist_eq] using hx)
  exact hT.frequently hfr

end TDLean.Spectral.CIdentityRealDom
