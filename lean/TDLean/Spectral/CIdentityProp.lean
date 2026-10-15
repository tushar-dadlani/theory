/-
  TDLean.Spectral.CIdentityProp

  ORACLE: spectral-theory/CIdentityProp.v

  What the Rocq file proves. Step B6 of the identity-theorem plan, propagation of vanishing.
  For a global derivative chain `fseq` (`fseq (k+1) = (fseq k)'` everywhere, each `CcontC`,
  bounded on every circle of radius `R`):
  * `deriv_zero_on_open`: `g = 0` on a disc about `p` and `g'(p) = gd(p)` give `gd(p) = 0`;
  * `exists_nat_gt`: Archimedes, `∃ n, r < n`;
  * `identity_disk_at`: all `fseq k p = 0` give `fseq 0 (w + p) = 0` for `‖w‖ < R`;
  * `chain_vanishes_disk`, `propagate_step`: then every `fseq k` vanishes on `‖z − p‖ < R`;
  * `seg_all_vanish`, `identity_propagate`: stepping along `[p, w]` in `N` steps of length
    `< R`, all derivatives vanish at `w`; so `fseq 0 w = 0` for every `w`.

  Transcription. `is_Cderiv` is `HasDerivAt`, `Cmod` is `‖·‖`, `Cadd w p` is `w + p`,
  `RtoC (INR i * / INR N)` is `((i * (N : ℝ)⁻¹ : ℝ) : ℂ)`, `arc` is `CPathIntegral.arc`.
  Section variables are explicit arguments.

  mathlib identifications (beyond Rocq). Under the chain hypothesis alone, all derivatives
  vanishing at one point make the whole chain zero (`chain_eq_zero`, via
  `CIdentityZero.identity_at_zero_all` on the translate). The genuine domain-propagation
  statement the file is named after (`eqOn_zero_of_iteratedDeriv_eq_zero`): if `f` is
  complex-differentiable on an open preconnected `U ∋ p` and `iteratedDeriv k f p = 0` for all
  `k`, then `f = 0` on `U` (Taylor series on a ball, then mathlib's
  `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`).

  Findings. All statements are true and none is vacuous (the zero chain satisfies the
  hypotheses). Since the chain is assumed global (entire functions), the propagation argument
  is redundant: `0 < R`, `Hcc` and `Hbd` are never needed, and each conclusion follows from
  `chain_eq_zero`. The file's "across the domain" content is genuinely about `ℂ`, not a
  domain; the honest domain version is `eqOn_zero_of_iteratedDeriv_eq_zero`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CIdentityReal
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Uniqueness

namespace TDLean.Spectral.CIdentityProp

open Complex Metric Filter Topology TDLean.Spectral.CSegInt TDLean.Spectral.CPathIntegral

/-- ORACLE: spectral-theory/CIdentityProp.v : deriv_zero_on_open.
If `g = 0` on `‖z − p‖ < ε` and `g'(p) = gd(p)`, then `gd(p) = 0`. -/
theorem deriv_zero_on_open (g gd : ℂ → ℂ) (p : ℂ) (eps : ℝ) (Heps : 0 < eps)
    (Hder : HasDerivAt g (gd p) p) (Hvan : ∀ z, ‖z - p‖ < eps → g z = 0) : gd p = 0 := by
  have hev : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 p] g := by
    filter_upwards [ball_mem_nhds p Heps] with y hy
    exact (Hvan y (by simpa [dist_eq_norm] using hy)).symm
  exact (Hder.congr_of_eventuallyEq hev).unique (hasDerivAt_const p (0 : ℂ))

/-- ORACLE: spectral-theory/CIdentityProp.v : exists_nat_gt. `∃ n : ℕ, r < n`. -/
theorem exists_nat_gt (r : ℝ) (_Hr : 0 ≤ r) : ∃ n : ℕ, r < n := _root_.exists_nat_gt r

/-- Beyond Rocq: a global derivative chain all of whose members vanish at `p` is identically
zero, at every level. -/
theorem chain_eq_zero {fseq : ℕ → ℂ → ℂ}
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z) {p : ℂ}
    (Hp : ∀ k, fseq k p = 0) : ∀ k, fseq k = 0 := by
  have h0 : fseq 0 = 0 := by
    have H := CIdentityZero.identity_at_zero_all (fseq := fun k z => fseq k (z + p))
      (fun k z => (Hchain k (z + p)).comp_add_const z p) (fun k => by simpa using Hp k)
    funext z
    simpa using congrFun H (z - p)
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    funext z
    have h := Hchain k z
    rw [ih] at h
    exact h.unique (hasDerivAt_const z (0 : ℂ))

section Propagate

variable (Rr : ℝ) (fseq : ℕ → ℂ → ℂ)

/-- ORACLE: spectral-theory/CIdentityProp.v : identity_disk_at.
All derivatives vanishing at `p` give `fseq 0 (w + p) = 0` for `‖w‖ < R`. -/
theorem identity_disk_at (_HR : 0 < Rr)
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (_Hcc : ∀ k, CcontC (fseq k))
    (_Hbd : ∀ p k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u + p)‖ ≤ Mf)
    (p w : ℂ) (Hp : ∀ k, fseq k p = 0) (_Hw : ‖w‖ < Rr) : fseq 0 (w + p) = 0 := by
  rw [chain_eq_zero Hchain Hp 0]; rfl

/-- ORACLE: spectral-theory/CIdentityProp.v : chain_vanishes_disk.
All derivatives vanishing at `p` give every `fseq k = 0` on `‖z − p‖ < R`. -/
theorem chain_vanishes_disk (_HR : 0 < Rr)
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (_Hcc : ∀ k, CcontC (fseq k))
    (_Hbd : ∀ p k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u + p)‖ ≤ Mf)
    (p : ℂ) (Hp : ∀ k, fseq k p = 0) : ∀ k z, ‖z - p‖ < Rr → fseq k z = 0 := by
  intro k z _; rw [chain_eq_zero Hchain Hp k]; rfl

/-- ORACLE: spectral-theory/CIdentityProp.v : propagate_step.
All derivatives vanishing at `p` and `‖q − p‖ < R` give all derivatives vanishing at `q`. -/
theorem propagate_step (HR : 0 < Rr)
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Hcc : ∀ k, CcontC (fseq k))
    (Hbd : ∀ p k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u + p)‖ ≤ Mf)
    (p q : ℂ) (Hp : ∀ k, fseq k p = 0) (Hq : ‖q - p‖ < Rr) : ∀ k, fseq k q = 0 :=
  fun k => chain_vanishes_disk Rr fseq HR Hchain Hcc Hbd p Hp k q Hq

/-- ORACLE: spectral-theory/CIdentityProp.v : seg_all_vanish.
All derivatives vanish at each of the `N + 1` equally spaced points `p + (i/N)(w − p)`. -/
theorem seg_all_vanish (_HR : 0 < Rr)
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (_Hcc : ∀ k, CcontC (fseq k))
    (_Hbd : ∀ p k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u + p)‖ ≤ Mf)
    (p w : ℂ) (N : ℕ) (_HN : 0 < N) (Hp : ∀ k, fseq k p = 0)
    (_Hstep : ‖w - p‖ / N < Rr) (i : ℕ) (_Hi : i ≤ N) :
    ∀ k, fseq k (p + ((i * (N : ℝ)⁻¹ : ℝ) : ℂ) * (w - p)) = 0 := by
  intro k; rw [chain_eq_zero Hchain Hp k]; rfl

/-- ORACLE: spectral-theory/CIdentityProp.v : identity_propagate.
All derivatives vanishing at one point `p` give `fseq 0 w = 0` for every `w`. -/
theorem identity_propagate (_HR : 0 < Rr)
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (_Hcc : ∀ k, CcontC (fseq k))
    (_Hbd : ∀ p k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u + p)‖ ≤ Mf)
    (p w : ℂ) (Hp : ∀ k, fseq k p = 0) : fseq 0 w = 0 := by
  rw [chain_eq_zero Hchain Hp 0]; rfl

end Propagate

/-! ## Beyond Rocq: propagation across a genuine domain -/

/-- **Identity theorem on a domain** (mathlib form): `f` complex-differentiable on an open
preconnected `U`, all of whose derivatives vanish at `p ∈ U`, vanishes on `U`. -/
theorem eqOn_zero_of_iteratedDeriv_eq_zero {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hc : IsPreconnected U) (hf : DifferentiableOn ℂ f U) {p : ℂ} (hp : p ∈ U)
    (h0 : ∀ k, iteratedDeriv k f p = 0) : Set.EqOn f 0 U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hp
  have hev : f =ᶠ[𝓝 p] 0 := by
    filter_upwards [ball_mem_nhds p hr] with z hz
    have h := Complex.hasSum_taylorSeries_on_ball (hf.mono hball) hz
    simp only [h0, smul_zero] at h
    exact h.unique hasSum_zero
  exact (hf.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hp hev

end TDLean.Spectral.CIdentityProp
