/-
  TDLean.Spectral.CIdentityReal

  ORACLE: spectral-theory/CIdentityReal.v

  What the Rocq file proves. Step B5 of the identity-theorem plan plus a centre shift:
  * `real_deriv_zero`: if `g` vanishes on a real interval `(c − ε, c + ε)` and
    `g'(c) = gd(c)`, then `gd(c) = 0`;
  * `chain_vanishes_real`: a derivative chain (`fseq (k+1) = (fseq k)'` everywhere) whose head
    vanishes on a real interval has every member vanishing there;
  * `identity_on_disk`: such a chain, `CcontC` and bounded on the shifted circle, has
    `fseq 0 (w + a₀) = 0` for `‖w‖ < R` (via `CIdentityZero.identity_at_zero` on the translate);
  * helper `Cmod_mkC_real`: `‖t + 0i‖ = |t|`.

  Transcription. `mkC x 0` is `(x : ℂ)` (`Complex.ofReal`, definitionally `⟨x, 0⟩`),
  `is_Cderiv` is `HasDerivAt`, `Cmod` is `‖·‖`, `Cadd w (mkC a0 0)` is `w + a0`.

  mathlib identifications (beyond Rocq). `real_deriv_zero` is uniqueness of the derivative of
  the restriction `x ↦ g x` (`HasDerivAt.comp_ofReal`). The honest identity theorem on the
  line (`eq_zero_of_eq_zero_on_real_interval`): an entire `f` vanishing on a real interval is
  identically `0` (the chain `k ↦ iteratedDeriv k f` vanishes at `a₀`, then
  `CIdentityZero.identity_at_zero_all`, i.e. the Taylor expansion at `a₀`).

  Findings. All true as stated, none vacuous (the zero chain is the only chain satisfying the
  hypotheses, and it does). The conclusion of `identity_on_disk` is weaker than what its
  hypotheses give: `fseq 0 = 0` on all of `ℂ` (`identity_on_disk_all`), and the hypotheses
  `0 < R`, `Hcc`, `Hbd` are unused.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CIdentityZero
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.CWindingOffCenter

namespace TDLean.Spectral.CIdentityReal

open Complex Filter Topology TDLean.Spectral.CSegInt TDLean.Spectral.CPathIntegral

/-- ORACLE: spectral-theory/CIdentityReal.v : Cmod_mkC_real. `‖t + 0i‖ = |t|`. -/
theorem Cmod_mkC_real (t : ℝ) : ‖(⟨t, 0⟩ : ℂ)‖ = |t| := Complex.norm_real t

/-- ORACLE: spectral-theory/CIdentityReal.v : real_deriv_zero.
If `g = 0` on the real interval `|x − c| < ε` and `g'(c) = gd(c)`, then `gd(c) = 0`. -/
theorem real_deriv_zero (g gd : ℂ → ℂ) (c eps : ℝ) (Heps : 0 < eps)
    (Hder : HasDerivAt g (gd c) c) (Hvan : ∀ x : ℝ, |x - c| < eps → g x = 0) :
    gd c = 0 := by
  have h1 : HasDerivAt (fun y : ℝ => g y) (gd c) c := Hder.comp_ofReal
  have hev : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝 c] fun y : ℝ => g y := by
    filter_upwards [Metric.ball_mem_nhds c Heps] with y hy
    exact (Hvan y (by simpa [Real.dist_eq] using hy)).symm
  exact (h1.congr_of_eventuallyEq hev).unique (hasDerivAt_const c (0 : ℂ))

/-- ORACLE: spectral-theory/CIdentityReal.v : chain_vanishes_real.
A derivative chain whose head vanishes on a real interval vanishes there at every level. -/
theorem chain_vanishes_real (fseq : ℕ → ℂ → ℂ) (a0 eps : ℝ) (_Heps : 0 < eps)
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Hvan0 : ∀ x : ℝ, |x - a0| < eps → fseq 0 x = 0) :
    ∀ k (x : ℝ), |x - a0| < eps → fseq k x = 0 := by
  intro k
  induction k with
  | zero => exact Hvan0
  | succ k ih =>
    intro x hx
    refine real_deriv_zero (fseq k) (fseq (k + 1)) x (eps - |x - a0|) (by linarith)
      (Hchain k x) fun x' hx' => ih x' ?_
    calc |x' - a0| = |(x' - x) + (x - a0)| := by ring_nf
      _ ≤ |x' - x| + |x - a0| := abs_add_le _ _
      _ < eps := by linarith

/-- The chain hypotheses alone: `fseq 0 = 0` on all of `ℂ`. -/
theorem identity_on_disk_all (fseq : ℕ → ℂ → ℂ) (a0 eps : ℝ) (Heps : 0 < eps)
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Hvan0 : ∀ x : ℝ, |x - a0| < eps → fseq 0 x = 0) : fseq 0 = 0 := by
  have Hvan := chain_vanishes_real fseq a0 eps Heps Hchain Hvan0
  have H := CIdentityZero.identity_at_zero_all (fseq := fun k z => fseq k (z + a0))
    (fun k z => (Hchain k (z + a0)).comp_add_const z (a0 : ℂ))
    (fun k => by simpa using Hvan k a0 (by simpa using Heps))
  funext z
  simpa using congrFun H (z - a0)

/-- ORACLE: spectral-theory/CIdentityReal.v : identity_on_disk.
A derivative chain vanishing on a real interval about `a₀` has `fseq 0 (w + a₀) = 0` for
`‖w‖ < R`. -/
theorem identity_on_disk (fseq : ℕ → ℂ → ℂ) (Rr a0 eps : ℝ) (w : ℂ) (_HR : 0 < Rr)
    (Heps : 0 < eps) (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (_Hcc : ∀ k, CcontC (fseq k))
    (_Hbd : ∀ k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u + a0)‖ ≤ Mf)
    (Hvan0 : ∀ x : ℝ, |x - a0| < eps → fseq 0 x = 0) (_Hw : ‖w‖ < Rr) :
    fseq 0 (w + a0) = 0 := by
  rw [identity_on_disk_all fseq a0 eps Heps Hchain Hvan0]; rfl

/-- For `f` entire, the derivative chain `k ↦ iteratedDeriv k f`. -/
theorem hasDerivAt_iteratedDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) (z : ℂ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f z) z := by
  have hd : Differentiable ℂ (iteratedDeriv k f) :=
    (hf.contDiff (n := ⊤)).differentiable_iteratedDeriv k (WithTop.coe_lt_top _)
  rw [iteratedDeriv_succ]; exact (hd z).hasDerivAt

/-- **Identity theorem on the line** (mathlib form): an entire function vanishing on a real
interval `(a₀ − ε, a₀ + ε)` is identically `0`. -/
theorem eq_zero_of_eq_zero_on_real_interval {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a0 eps : ℝ} (Heps : 0 < eps) (Hvan : ∀ x : ℝ, |x - a0| < eps → f x = 0) : f = 0 := by
  have h := identity_on_disk_all (fun k => iteratedDeriv k f) a0 eps Heps
    (hasDerivAt_iteratedDeriv hf) (by simpa using Hvan)
  simpa using h

end TDLean.Spectral.CIdentityReal
