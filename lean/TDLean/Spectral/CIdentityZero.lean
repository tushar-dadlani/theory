/-
  TDLean.Spectral.CIdentityZero

  ORACLE: spectral-theory/CIdentityZero.v

  What the Rocq file proves. The identity theorem at the centre from a derivative chain: for
  `0 < R` and `fseq : ℕ → ℂ → ℂ` with `fseq (k+1)` the derivative of `fseq k` everywhere
  (`Hchain`), each `fseq k` `CcontC` and bounded on `|z| = R`, and `fseq k 0 = 0` for all `k`,
  `fseq 0 w = 0` for `|w| < R` (`identity_at_zero`). Route: the coefficient integrals
  `A i j = ∫₀^{2π} fseq i (z)/z^{j+1} · z' du` (`z = arc R u`) satisfy `A i 0 = 0` (`A_base`,
  Cauchy's formula at `0`), `A (i+1) m = (m+1) · A i (m+1)` (`A_step`, `CDerivCoeff.coeff_recur`),
  hence `A i m = 0` (`A_zero`), and `CTaylorRem.taylor_center_zero` concludes. Helper:
  `arc R u ≠ 0` (`arc_ne0'`).

  Transcription. `is_Cderiv` is `HasDerivAt`; `Cintf h Hh 0 (2π)` is `∫ u in 0..2π, h u`
  (exact for the continuous integrands here, `CIntegral2.Cintf_eq`); `pki` is `CTaylorRem.pki`.
  Section hypotheses become explicit arguments, so `Hhol` is a theorem.

  mathlib identifications (beyond Rocq). Under `Hchain`, `fseq k = iteratedDeriv k (fseq 0)`
  (`fseq_eq_iteratedDeriv`), and `A i j = 2πi/j! · (fseq i)⁽ʲ⁾(0)`
  (`A_eq_iteratedDeriv`). The honest statement (`identity_at_zero_entire`): an entire `f`
  with `f⁽ᵏ⁾(0) = 0` for all `k` is identically `0`, via the identity theorem.

  Findings. True as stated, not vacuous (the zero chain satisfies it, and nothing else does).
  The conclusion is weaker than what the hypotheses give: `fseq 0 = 0` on all of `ℂ`
  (`identity_at_zero_all`), not only on `|w| < R`. The hypotheses `Hcc`, `Hbd` are redundant
  (each `fseq k` is differentiable, hence continuous and bounded on the circle).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CTaylorRem
import TDLean.Spectral.CDerivCoeff

namespace TDLean.Spectral.CIdentityZero

open Complex TDLean.Spectral.CSegInt TDLean.Spectral.CPathIntegral TDLean.Spectral.CTaylorRem

/-- ORACLE: spectral-theory/CIdentityZero.v : Hhol. Each level of the chain is entire. -/
theorem Hhol (fseq : ℕ → ℂ → ℂ) (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (k : ℕ) : ∀ z, ∃ d, HasDerivAt (fseq k) d z :=
  fun z => ⟨fseq (k + 1) z, Hchain k z⟩

/-- ORACLE: spectral-theory/CIdentityZero.v : A.
The coefficient integral `a_j(i) = ∫₀^{2π} fseq i (z)/z^{j+1} · z' du`. -/
noncomputable def A (Rr : ℝ) (fseq : ℕ → ℂ → ℂ) (i j : ℕ) : ℂ :=
  ∫ u in (0 : ℝ)..2 * Real.pi, pki Rr (fseq i) j u

/-- ORACLE: spectral-theory/CIdentityZero.v : arc_ne0'. -/
theorem arc_ne0' (Rr : ℝ) (HR : 0 < Rr) (u : ℝ) : arc Rr u ≠ 0 := arc_ne0 HR u

private theorem differentiable_of_chain {fseq : ℕ → ℂ → ℂ}
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z) (k : ℕ) :
    Differentiable ℂ (fseq k) := fun z => (Hchain k z).differentiableAt

/-- `A i j = 2πi/j! · (fseq i)⁽ʲ⁾(0)` (mathlib's Cauchy formula for derivatives). -/
theorem A_eq_iteratedDeriv {Rr : ℝ} {fseq : ℕ → ℂ → ℂ} (HR : 0 < Rr)
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z) (i j : ℕ) :
    A Rr fseq i j = 2 * Real.pi * I / j.factorial * iteratedDeriv j (fseq i) 0 :=
  pki_integral_eq_iteratedDeriv HR (differentiable_of_chain Hchain i) j

/-- ORACLE: spectral-theory/CIdentityZero.v : A_base.
`a_0(i) = ∫ fseq i/z = 2πi · fseq i (0) = 0`. -/
theorem A_base (Rr : ℝ) (fseq : ℕ → ℂ → ℂ) (HR : 0 < Rr)
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (_Hcc : ∀ k, CcontC (fseq k)) (Hvanish : ∀ k, fseq k 0 = 0) (i : ℕ) :
    A Rr fseq i 0 = 0 := by
  rw [A_eq_iteratedDeriv HR Hchain, iteratedDeriv_zero, Hvanish, mul_zero]

/-- ORACLE: spectral-theory/CIdentityZero.v : A_step.
`a_m(i+1) = (m+1) · a_{m+1}(i)` (`CDerivCoeff.coeff_recur`). -/
theorem A_step (Rr : ℝ) (fseq : ℕ → ℂ → ℂ) (HR : 0 < Rr)
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Hcc : ∀ k, CcontC (fseq k)) (i m : ℕ) :
    A Rr fseq (i + 1) m = ((m + 1 : ℕ) : ℂ) * A Rr fseq i (m + 1) :=
  CDerivCoeff.coeff_recur HR (Hchain i) (Hcc i) (Hcc (i + 1)) m

/-- ORACLE: spectral-theory/CIdentityZero.v : A_zero. All coefficients vanish. -/
theorem A_zero (Rr : ℝ) (fseq : ℕ → ℂ → ℂ) (HR : 0 < Rr)
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Hcc : ∀ k, CcontC (fseq k)) (Hvanish : ∀ k, fseq k 0 = 0) :
    ∀ m i, A Rr fseq i m = 0 := by
  intro m
  induction m with
  | zero => exact A_base Rr fseq HR Hchain Hcc Hvanish
  | succ m ih =>
    intro i
    have hs := A_step Rr fseq HR Hchain Hcc i m
    rw [ih (i + 1)] at hs
    have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    exact (mul_eq_zero.1 hs.symm).resolve_left hm

/-- ORACLE: spectral-theory/CIdentityZero.v : identity_at_zero.
A derivative chain vanishing at `0` has `fseq 0 = 0` on `|w| < R`. -/
theorem identity_at_zero (Rr : ℝ) (fseq : ℕ → ℂ → ℂ) (HR : 0 < Rr)
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Hcc : ∀ k, CcontC (fseq k))
    (Hbd : ∀ k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq k (arc Rr u)‖ ≤ Mf)
    (Hvanish : ∀ k, fseq k 0 = 0) (w : ℂ) (Hw : ‖w‖ < Rr) : fseq 0 w = 0 :=
  taylor_center_zero HR (Hhol fseq Hchain 0) (Hcc 0) Hw (Hbd 0)
    fun k => A_zero Rr fseq HR Hchain Hcc Hvanish k 0

/-! ## Beyond Rocq: the chain is the derivative tower, and the honest identity theorem -/

/-- Under `Hchain`, `fseq k = iteratedDeriv k (fseq 0)`. -/
theorem fseq_eq_iteratedDeriv {fseq : ℕ → ℂ → ℂ}
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z) (k : ℕ) :
    fseq k = iteratedDeriv k (fseq 0) := by
  induction k with
  | zero => rw [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ← ih]
    exact funext fun z => (Hchain k z).deriv.symm

/-- Honest identity theorem at `0`: an entire `f` all of whose derivatives vanish at `0` is
identically zero. -/
theorem identity_at_zero_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h0 : ∀ k, iteratedDeriv k f 0 = 0) : f = 0 :=
  eq_zero_of_taylor_coeffs_zero one_pos hf fun k => by
    rw [pki_integral_eq_iteratedDeriv one_pos hf, h0, mul_zero]

/-- The Rocq hypotheses `Hchain`, `Hvanish` alone give `fseq 0 = 0` on all of `ℂ`
(no radius, no `Hcc`, no `Hbd`). -/
theorem identity_at_zero_all {fseq : ℕ → ℂ → ℂ}
    (Hchain : ∀ k z, HasDerivAt (fseq k) (fseq (k + 1) z) z)
    (Hvanish : ∀ k, fseq k 0 = 0) : fseq 0 = 0 :=
  identity_at_zero_entire (differentiable_of_chain Hchain 0) fun k => by
    rw [← fseq_eq_iteratedDeriv Hchain k, Hvanish]

end TDLean.Spectral.CIdentityZero
