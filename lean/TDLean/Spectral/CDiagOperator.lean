/-
  TDLean.Spectral.CDiagOperator

  ORACLE: spectral-theory/CDiagOperator.v

  WHAT IS PROVED. The complex diagonal operator `CDmul a f = (n ↦ a n · f n)` on `ℕ → ℂ` with
  basis vectors `Ce i` (`1` at `i`, else `0`): `Ce_diag`, `Ce_off`; additivity and
  homogeneity (`CDmul_add`, `CDmul_scal`); `CDmul a (Ce i) = a i · Ce i` (`CDmul_eigen`); the
  diagonal entry `Cdiag_elt a n = (CDmul a (Ce n)) n = a n` (`Cdiag_elt_eq`). For the symbol
  `pterm s n = Λ(n+1) (n+1)^{−s}` (`CVonMangoldtSeries`), the "trace"
  `Ctrace s N = Σ_{n ≤ N} Cdiag_elt (pterm s) n` is the partial sum `Cpsum (pterm s) N`
  (`Ctrace_eq`), it converges to `Phi s` for `Re s > 1` (`trace_cv_Phi`) and so to
  `−(Σ dcterm s n) · ζ(s)⁻¹` (`trace_cv_neg_zeta_ratio`, through
  `CVonMangoldtZeta.phi_eq_neg_zeta_ratio`); at real `s = σ`, `‖Cdiag_elt (pterm σ) n‖` is the
  real Mellin–von Mangoldt weight `WLam σ (n+1)` of `Ell2MellinVM` (`Cdiag_elt_Cmod_real`).
  All 10 Rocq results and the 4 definitions are ported.

  TRANSCRIPTION. `C` is `ℂ`, `Cmod` is `‖·‖`, `CUn_cv` is `Tendsto … atTop (𝓝 ·)`
  (`CSeries.CUn_cv_iff`), `Cpsum` is `CSeries.Cpsum` (`= Σ_{range (N+1)}`). Rocq's `Phi s H`
  is `CVonMangoldtSeries.Phi s` (no proof argument); `proj1_sig (dcterm_cv s H)` is
  `∑' n, dcterm s n` (as in `CVonMangoldtZeta`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Ce i = Pi.single i 1` (`Ce_eq_single`), `CDmul a f = a * f` in the ℂ-algebra `ℕ → ℂ`
    (`CDmul_eq_mul`); the operator is the ℂ-linear map `CDmulL a = LinearMap.mulLeft ℂ a`.
  * `Ce i` is a mathlib eigenvector, `Module.End.HasEigenvector (CDmulL a) (a i) (Ce i)`
    (`CDmulL_hasEigenvector`), and the eigenvalues are exactly the entries:
    `HasEigenvalue (CDmulL a) μ ↔ μ ∈ Set.range a` (`CDmulL_hasEigenvalue_iff`). So the
    header's "spectrum `{Λ(n) n^{−s}}`" holds for the point spectrum on `ℕ → ℂ` (Rocq proves
    only the eigenvector equation).
  * The trace limit is `−ζ'(s)/ζ(s)` for the repository's `TDLean.Zeta.zetaSeries`
    (`trace_tendsto_logDeriv`, via `CVonMangoldtSeries.Phi_eq_neg_logDeriv`).

  FINDINGS. All true as stated, nothing vacuous. The "trace" is a partial sum of diagonal
  entries on `ℕ → ℂ` (no Hilbert space, no trace-class operator), as the Rocq header says.
  `trace_cv_neg_zeta_ratio`'s `0 < Re s`, `1 − s ≠ 0` only name `zetaC s` (implied by
  `1 < Re s`). Nothing about ζ's zeros. AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CVonMangoldtZeta
import TDLean.Spectral.Ell2MellinVM
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace TDLean.Spectral.CDiagOperator

open Complex Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.CSeries (Cpsum Cpsum_eq CUn_cv CUn_cv_iff Cseries_cv)
open TDLean.Spectral.CVonMangoldtSeries (pterm Phi Phi_spec Cmod_pterm)
open TDLean.Spectral.CZetaDerivDirichlet (dcterm)
open TDLean.Spectral.CZeta (zetaC)
open TDLean.Spectral.Ell2MellinVM (WLam)

/-! ## The complex diagonal operator on `ℕ → ℂ` and its basis -/

/-- ORACLE (definition): spectral-theory/CDiagOperator.v : CDmul. `(CDmul a f) n = a n · f n`. -/
def CDmul (a f : ℕ → ℂ) : ℕ → ℂ := fun n => a n * f n

/-- ORACLE (definition): spectral-theory/CDiagOperator.v : Ce. The `i`-th basis vector. -/
def Ce (i : ℕ) : ℕ → ℂ := fun n => if n = i then 1 else 0

/-- ORACLE: spectral-theory/CDiagOperator.v : Ce_diag. -/
theorem Ce_diag (i : ℕ) : Ce i i = 1 := by simp [Ce]

/-- ORACLE: spectral-theory/CDiagOperator.v : Ce_off. -/
theorem Ce_off (i n : ℕ) (Hn : n ≠ i) : Ce i n = 0 := by simp [Ce, Hn]

/-- ORACLE: spectral-theory/CDiagOperator.v : CDmul_add. -/
theorem CDmul_add (a f g : ℕ → ℂ) :
    CDmul a (fun n => f n + g n) = fun n => CDmul a f n + CDmul a g n := by
  funext n; simp only [CDmul]; ring

/-- ORACLE: spectral-theory/CDiagOperator.v : CDmul_scal. -/
theorem CDmul_scal (a : ℕ → ℂ) (c : ℂ) (f : ℕ → ℂ) :
    CDmul a (fun n => c * f n) = fun n => c * CDmul a f n := by
  funext n; simp only [CDmul]; ring

/-- ORACLE: spectral-theory/CDiagOperator.v : CDmul_eigen. `M (Ce i) = a i · Ce i`. -/
theorem CDmul_eigen (a : ℕ → ℂ) (i n : ℕ) : CDmul a (Ce i) n = a i * Ce i n := by
  by_cases h : n = i
  · subst h; rfl
  · simp [CDmul, Ce, h]

/-- ORACLE (definition): spectral-theory/CDiagOperator.v : Cdiag_elt. `(M e_n)(n)`. -/
def Cdiag_elt (a : ℕ → ℂ) (n : ℕ) : ℂ := CDmul a (Ce n) n

/-- ORACLE: spectral-theory/CDiagOperator.v : Cdiag_elt_eq. -/
theorem Cdiag_elt_eq (a : ℕ → ℂ) (n : ℕ) : Cdiag_elt a n = a n := by
  simp [Cdiag_elt, CDmul, Ce]

/-! ## mathlib: a ℂ-linear map with eigenvectors `Ce i` and eigenvalues `range a` -/

/-- `Ce i` is mathlib's `Pi.single i 1`. -/
theorem Ce_eq_single (i : ℕ) : Ce i = Pi.single i 1 := by
  funext n; simp [Ce, Pi.single_apply]

/-- `CDmul a f` is the product `a * f` in the ℂ-algebra `ℕ → ℂ`. -/
theorem CDmul_eq_mul (a f : ℕ → ℂ) : CDmul a f = a * f := rfl

/-- The diagonal operator as a mathlib ℂ-linear endomorphism of `ℕ → ℂ`. -/
noncomputable def CDmulL (a : ℕ → ℂ) : Module.End ℂ (ℕ → ℂ) := LinearMap.mulLeft ℂ a

theorem CDmulL_apply (a f : ℕ → ℂ) : CDmulL a f = CDmul a f := rfl

/-- `Ce i` is an eigenvector of `CDmulL a` with eigenvalue `a i`. -/
theorem CDmulL_hasEigenvector (a : ℕ → ℂ) (i : ℕ) :
    Module.End.HasEigenvector (CDmulL a) (a i) (Ce i) := by
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => ?_⟩
  · funext n; rw [CDmulL_apply, CDmul_eigen]; rfl
  · have := congrFun h i; simp [Ce] at this

/-- **The point spectrum is the set of diagonal entries**: `μ` is an eigenvalue of
`CDmulL a` iff `μ = a n` for some `n`. -/
theorem CDmulL_hasEigenvalue_iff (a : ℕ → ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (CDmulL a) μ ↔ μ ∈ Set.range a := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    obtain ⟨n, hn⟩ : ∃ n, x n ≠ 0 := by
      by_contra hc; push_neg at hc; exact hx.2 (funext hc)
    have h1 := congrFun (Module.End.mem_eigenspace_iff.1 hx.1) n
    simp only [CDmulL, LinearMap.mulLeft_apply, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    exact ⟨n, mul_right_cancel₀ hn h1⟩
  · rintro ⟨i, rfl⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (CDmulL_hasEigenvector a i)

/-! ## The von Mangoldt–Mellin operator `M_s = CDmul (pterm s)` and its trace -/

/-- ORACLE (definition): spectral-theory/CDiagOperator.v : Ctrace.
`Σ_{n ≤ N} (M_s e_n)(n)`. -/
noncomputable def Ctrace (s : ℂ) (N : ℕ) : ℂ := Cpsum (fun n => Cdiag_elt (pterm s) n) N

/-- ORACLE: spectral-theory/CDiagOperator.v : Ctrace_eq. -/
theorem Ctrace_eq (s : ℂ) (N : ℕ) : Ctrace s N = Cpsum (pterm s) N := by
  rw [Ctrace]; congr 1; funext n; exact Cdiag_elt_eq _ n

/-- `Ctrace s N = Σ_{n=1}^{N+1} Λ(n) n^{−s}` as a `Finset` sum. -/
theorem Ctrace_eq_sum (s : ℂ) (N : ℕ) : Ctrace s N = ∑ n ∈ range (N + 1), pterm s n := by
  rw [Ctrace_eq, Cpsum_eq]

/-- ORACLE: spectral-theory/CDiagOperator.v : trace_cv_Phi. -/
theorem trace_cv_Phi (s : ℂ) (H : 1 < s.re) : Tendsto (Ctrace s) atTop (𝓝 (Phi s)) := by
  have h : Ctrace s = Cpsum (pterm s) := funext (Ctrace_eq s)
  rw [h, ← CUn_cv_iff]; exact Phi_spec s H

/-- ORACLE: spectral-theory/CDiagOperator.v : trace_cv_neg_zeta_ratio. -/
theorem trace_cv_neg_zeta_ratio (s : ℂ) (H0 : 0 < s.re) (H1 : 1 - s ≠ 0) (H : 1 < s.re) :
    Tendsto (Ctrace s) atTop (𝓝 (-((∑' n, dcterm s n) * (zetaC s H0 H1)⁻¹))) := by
  rw [← CVonMangoldtZeta.phi_eq_neg_zeta_ratio s H0 H1 H]; exact trace_cv_Phi s H

/-- **The trace tends to `−ζ'(s)/ζ(s)`** (`TDLean.Zeta.zetaSeries`) for `Re s > 1`. -/
theorem trace_tendsto_logDeriv (s : ℂ) (H : 1 < s.re) :
    Tendsto (Ctrace s) atTop
      (𝓝 (-deriv TDLean.Zeta.zetaSeries s / TDLean.Zeta.zetaSeries s)) := by
  rw [← CVonMangoldtSeries.Phi_eq_neg_logDeriv s H]; exact trace_cv_Phi s H

/-! ## The real bridge to `Ell2MellinVM` -/

/-- ORACLE: spectral-theory/CDiagOperator.v : Cdiag_elt_Cmod_real. -/
theorem Cdiag_elt_Cmod_real (σ : ℝ) (n : ℕ) :
    ‖Cdiag_elt (pterm (σ : ℂ)) n‖ = WLam σ (n + 1) := by
  rw [Cdiag_elt_eq, Cmod_pterm, WLam, VonMangoldtGlobal.Lam_eq_vonMangoldt, ofReal_re]
  push_cast; rfl

end TDLean.Spectral.CDiagOperator
