/-
  TDLean.Spectral.CIdentityZeroDom

  ORACLE: spectral-theory/CIdentityZeroDom.v

  What the Rocq file proves. `CIdentityZero.identity_at_zero` with a domain-restricted chain:
  for `0 < R` and `fseq : ℕ → ℂ → ℂ` with `fseq (k+1) = (fseq k)'` only on `‖z‖ < R + 1`
  (`Hchain_disk`), each `fseq k` ε-δ continuous everywhere (`Fptc`) and bounded on `‖z‖ = R`
  (`Hbd`), and `fseq k 0 = 0` for every `k` (`Hvanish`), `fseq 0 w = 0` for `‖w‖ < R`
  (`identity_at_zero_D`). Route: the coefficient integrals
  `A i j = ∫₀^{2π} fseq i (z)/z^{j+1} · z' du` (`z = arc R u`) satisfy `A i 0 = 0` (`A_base`,
  `cauchy_interior_dom`), `A (i+1) m = (m+1) · A i (m+1)` (`A_step`, `coeff_recur_D`), hence
  `A i m = 0` (`A_zero`), and `taylor_center_zero_D` concludes. Helpers: `Hcc`, `Hhol_disk`
  (Prop-valued `Definition`s in Rocq, theorems here), `arc_ne0'`.

  Transcription. `is_Cderiv` is `HasDerivAt`, `Cmod` is `‖·‖`; `Cintf h Hh 0 (2π)` is
  `∫ u in 0..2π, h u` (exact for these continuous integrands); `pki_D` is
  `CTaylorRemDom.pki_D`; `RtoC (INR (S m))` is `((m + 1 : ℕ) : ℂ)`. Section hypotheses are
  explicit arguments; `A` takes no proof arguments.

  mathlib identifications (beyond Rocq). `A i j = 2πi/j! · (fseq i)⁽ʲ⁾(0)`
  (`A_eq_iteratedDeriv`, mathlib's Cauchy formula for derivatives); on the open ball
  `‖z‖ < R + 1` the chain is the derivative tower, `fseq k = iteratedDeriv k (fseq 0)`
  (`fseq_eq_iteratedDeriv_ball`).

  Findings. True as stated, not vacuous (the zero chain satisfies it). The conclusion is
  weaker than the hypotheses give: `Hchain_disk` and `Hvanish` alone force `fseq 0 = 0` on the
  whole ball `‖z‖ < R + 1` (`identity_at_zero_ball`, by mathlib's Taylor expansion
  `Complex.hasSum_taylorSeries_on_ball`); `0 < R`, `Fptc` and `Hbd` are redundant.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CTaylorRemDom
import TDLean.Spectral.CDerivCoeffDom
import TDLean.Spectral.CRemovableExtDom
import TDLean.Spectral.CWindingOffCenter
import TDLean.Spectral.PerronRemovable
import Mathlib.Analysis.Complex.TaylorSeries

namespace TDLean.Spectral.CIdentityZeroDom

open Complex Metric Filter Topology TDLean.Spectral.CSegInt TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CTaylorRemDom (pki_D)

section ChainZeroDom

variable (Rr : ℝ) (fseq : ℕ → ℂ → ℂ)

/-- ORACLE: spectral-theory/CIdentityZeroDom.v : Hcc. Each level is `CcontC`. -/
theorem Hcc (Fptc : ∀ k z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fseq k z' - fseq k z‖ < eps) (k : ℕ) : CcontC (fseq k) :=
  PerronRemovable.ptcont_CcontC (fseq k) (Fptc k)

/-- ORACLE: spectral-theory/CIdentityZeroDom.v : Hhol_disk. Each level is differentiable on
`‖z‖ < R + 1`. -/
theorem Hhol_disk (Hchain_disk : ∀ k z, ‖z‖ < Rr + 1 → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (k : ℕ) : ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt (fseq k) d z :=
  fun z hz => ⟨fseq (k + 1) z, Hchain_disk k z hz⟩

/-- ORACLE: spectral-theory/CIdentityZeroDom.v : A.
The coefficient integral `∫₀^{2π} fseq i (z)/z^{j+1} · z' du`, `z = arc R u`. -/
noncomputable def A (i j : ℕ) : ℂ := ∫ u in (0 : ℝ)..2 * Real.pi, pki_D Rr (fseq i) j u

variable {Rr fseq}

/-- ORACLE: spectral-theory/CIdentityZeroDom.v : arc_ne0'. -/
theorem arc_ne0' (HR : 0 < Rr) (u : ℝ) : arc Rr u ≠ 0 := CTaylorRemDom.arc_ne0_D HR u

/-- `A i j = 2πi/j! · (fseq i)⁽ʲ⁾(0)`. -/
theorem A_eq_iteratedDeriv (HR : 0 < Rr)
    (Hchain_disk : ∀ k z, ‖z‖ < Rr + 1 → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Fptc : ∀ k z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fseq k z' - fseq k z‖ < eps) (i j : ℕ) :
    A Rr fseq i j = 2 * Real.pi * I / j.factorial * iteratedDeriv j (fseq i) 0 :=
  CTaylorRemDom.pki_D_integral_eq_iteratedDeriv HR
    (CTaylorRemDom.diffContOnCl_of_D_hyps (Hhol_disk Rr fseq Hchain_disk i) (Fptc i)) j

/-- ORACLE: spectral-theory/CIdentityZeroDom.v : A_base. `A i 0 = 2πi · fseq i (0) = 0`. -/
theorem A_base (HR : 0 < Rr)
    (Hchain_disk : ∀ k z, ‖z‖ < Rr + 1 → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Fptc : ∀ k z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fseq k z' - fseq k z‖ < eps)
    (Hvanish : ∀ k, fseq k 0 = 0) (i : ℕ) : A Rr fseq i 0 = 0 := by
  rw [A_eq_iteratedDeriv HR Hchain_disk Fptc, iteratedDeriv_zero, Hvanish, mul_zero]

/-- ORACLE: spectral-theory/CIdentityZeroDom.v : A_step.
`A (i+1) m = (m+1) · A i (m+1)` (`CDerivCoeffDom.coeff_recur_D`). -/
theorem A_step (HR : 0 < Rr)
    (Hchain_disk : ∀ k z, ‖z‖ < Rr + 1 → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Fptc : ∀ k z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fseq k z' - fseq k z‖ < eps) (i m : ℕ) :
    A Rr fseq (i + 1) m = ((m + 1 : ℕ) : ℂ) * A Rr fseq i (m + 1) :=
  CDerivCoeffDom.coeff_recur_D HR (Hchain_disk i) (Hcc fseq Fptc i) (Hcc fseq Fptc (i + 1)) m

/-- ORACLE: spectral-theory/CIdentityZeroDom.v : A_zero. All coefficients vanish. -/
theorem A_zero (HR : 0 < Rr)
    (Hchain_disk : ∀ k z, ‖z‖ < Rr + 1 → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Fptc : ∀ k z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fseq k z' - fseq k z‖ < eps)
    (Hvanish : ∀ k, fseq k 0 = 0) : ∀ m i, A Rr fseq i m = 0 := by
  intro m
  induction m with
  | zero => exact A_base HR Hchain_disk Fptc Hvanish
  | succ m ih =>
    intro i
    have hs := A_step HR Hchain_disk Fptc i m
    rw [ih (i + 1)] at hs
    have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact (mul_eq_zero.1 hs.symm).resolve_left hm

/-- ORACLE: spectral-theory/CIdentityZeroDom.v : identity_at_zero_D.
A disc-restricted derivative chain vanishing at `0` has `fseq 0 = 0` on `‖w‖ < R`. -/
theorem identity_at_zero_D (HR : 0 < Rr)
    (Hchain_disk : ∀ k z, ‖z‖ < Rr + 1 → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Fptc : ∀ k z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖fseq k z' - fseq k z‖ < eps)
    (Hbd : ∀ k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u)‖ ≤ Mf)
    (Hvanish : ∀ k, fseq k 0 = 0) (w : ℂ) (Hw : ‖w‖ < Rr) : fseq 0 w = 0 :=
  CTaylorRemDom.taylor_center_zero_D HR (Hhol_disk Rr fseq Hchain_disk 0) (Fptc 0) Hw (Hbd 0)
    fun k => A_zero HR Hchain_disk Fptc Hvanish k 0

end ChainZeroDom

/-! ## Beyond Rocq: the chain is the derivative tower; the honest conclusion -/

section Honest

variable {Rr : ℝ} {fseq : ℕ → ℂ → ℂ}

/-- On the open ball `‖z‖ < R + 1`, `fseq k = iteratedDeriv k (fseq 0)`. -/
theorem fseq_eq_iteratedDeriv_ball
    (Hchain_disk : ∀ k z, ‖z‖ < Rr + 1 → HasDerivAt (fseq k) (fseq (k + 1) z) z) (k : ℕ) :
    ∀ z ∈ ball (0 : ℂ) (Rr + 1), iteratedDeriv k (fseq 0) z = fseq k z := by
  induction k with
  | zero => intro z _; rw [iteratedDeriv_zero]
  | succ k ih =>
    intro z hz
    have hev : iteratedDeriv k (fseq 0) =ᶠ[𝓝 z] fseq k :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) ih
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (Hchain_disk k z (mem_ball_zero_iff.1 hz)).deriv

/-- **Honest `identity_at_zero_D`**: `Hchain_disk` and `Hvanish` alone give `fseq 0 = 0` on
the whole ball `‖z‖ < R + 1` (no `0 < R`, no continuity, no bound). -/
theorem identity_at_zero_ball
    (Hchain_disk : ∀ k z, ‖z‖ < Rr + 1 → HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Hvanish : ∀ k, fseq k 0 = 0) : ∀ z ∈ ball (0 : ℂ) (Rr + 1), fseq 0 z = 0 := by
  intro z hz
  have hd : DifferentiableOn ℂ (fseq 0) (ball 0 (Rr + 1)) := fun w hw =>
    (Hchain_disk 0 w (mem_ball_zero_iff.1 hw)).differentiableAt.differentiableWithinAt
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (Rr + 1) :=
    mem_ball_self ((norm_nonneg z).trans_lt (mem_ball_zero_iff.1 hz))
  have h := Complex.hasSum_taylorSeries_on_ball hd hz
  have hterm : (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (z - 0) ^ n •
      iteratedDeriv n (fseq 0) 0) = 0 := by
    funext n
    rw [fseq_eq_iteratedDeriv_ball Hchain_disk n 0 h0, Hvanish]; simp
  rw [hterm] at h
  exact h.unique hasSum_zero

end Honest

end TDLean.Spectral.CIdentityZeroDom
