/-
  TDLean.Spectral.Ell2VonMangoldt

  ORACLE: spectral-theory/Ell2VonMangoldt.v

  WHAT IS PROVED. The diagonal operator `D_Λ = Dmul Lam` on the standard basis `e n` of ℓ²:
  `D_Λ (e i) = Λ(i) e i` (`vm_eigen`, `vm_e_scal`), `D_Λ (e n) ∈ ℓ²` (`Ell2_vm_e`), the diagonal
  matrix element `⟨D_Λ e n, e n⟩ = Λ(n)` (`vm_diag`); the trace over the first `N` basis
  vectors `vm_trace N = Σ_{n=1}^{N} ⟨D_Λ e n, e n⟩` is Chebyshev's `ψ(N)`
  (`vm_trace_eq_psi`), hence by `ChebyshevBound` `vm_trace N ≤ N(2 log 2 + 2)`
  (`vm_trace_upper`) and `2M log 2 − log(2M+1) ≤ vm_trace (2M)` (`vm_trace_lower`); `Λ ≥ 0`
  (`vm_eigenvalue_nonneg`). All 8 Rocq results are ported (and the definition `vm_trace`).

  TRANSCRIPTION. `Lam` is `VonMangoldtGlobal.Lam`; `ip` is the total `Ell2.ip` (no membership
  proofs); Rocq's `fold_right Rplus 0 (map _ (seq 1 N))` is `∑ n ∈ Icc 1 N, _` (as for `psi` in
  `Chebyshev.lean`).

  MATHLIB / REPOSITORY IDENTIFICATIONS. `Lam = ArithmeticFunction.vonMangoldt`
  (`VonMangoldtGlobal.Lam_eq_vonMangoldt`); `vm_trace N = TDLean.PNT.psi N`
  (`vm_trace_eq_PNT_psi`); `e i` is an eigenvector of `D_Λ` restricted to the finitely
  supported vectors (`vm_eigen`); the eigenvalues `Λ(n)` are exactly the values of mathlib's `Λ`.

  FINDINGS. All true as stated. The Rocq header's claim that `D_Λ` is unbounded is proved:
  the symbol is unbounded (`Lam_unbounded`: `Λ(p) = log p` over infinitely many primes), and
  `D_Λ` does not map ℓ² into ℓ² (`not_Ell2_Dmul_Lam`, explicit vector `badVec`), so
  mathlib's bounded `DmulL` does not apply. The "spectral trace" is a partial sum of diagonal entries, not the trace of a
  trace-class operator. Rocq: classical reals + functional extensionality; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2Parseval
import TDLean.Spectral.ChebyshevBound

namespace TDLean.Spectral.Ell2VonMangoldt

open Filter Topology Finset TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Operator
open TDLean.Spectral.Ell2Basis TDLean.Spectral.Ell2Parseval TDLean.Spectral.VonMangoldtGlobal
open TDLean.Spectral.Chebyshev

/-- ORACLE: spectral-theory/Ell2VonMangoldt.v : vm_eigen. `D_Λ (e i) = Λ(i) e i`. -/
theorem vm_eigen (i n : ℕ) : Dmul Lam (e i) n = Lam i * e i n := Dmul_eigen Lam i n

/-- ORACLE: spectral-theory/Ell2VonMangoldt.v : vm_e_scal. -/
theorem vm_e_scal (n m : ℕ) : Dmul Lam (e n) m = Lam n * e n m := Dmul_eigen Lam n m

/-- ORACLE: spectral-theory/Ell2VonMangoldt.v : Ell2_vm_e. -/
theorem Ell2_vm_e (n : ℕ) : Ell2 (Dmul Lam (e n)) :=
  Ell2_ext (fun m => (vm_e_scal n m).symm) (Ell2_scal (Lam n) (Ell2_e n))

/-- ORACLE: spectral-theory/Ell2VonMangoldt.v : vm_diag. `⟨D_Λ e n, e n⟩ = Λ(n)`. -/
theorem vm_diag (n : ℕ) : ip (Dmul Lam (e n)) (e n) = Lam n := by
  rw [ip_coord_any, Dmul, e_diag, mul_one]

/-- ORACLE (definition): spectral-theory/Ell2VonMangoldt.v : vm_trace.
`Σ_{n=1}^{N} ⟨D_Λ e n, e n⟩`. -/
noncomputable def vm_trace (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, ip (Dmul Lam (e n)) (e n)

/-- ORACLE: spectral-theory/Ell2VonMangoldt.v : vm_trace_eq_psi. -/
theorem vm_trace_eq_psi (N : ℕ) : vm_trace N = psi N := by
  rw [vm_trace, psi]
  exact sum_congr rfl fun n _ => by rw [vm_diag, Lam_eq_vonMangoldt]

/-- The trace is the repository's Chebyshev function `TDLean.PNT.psi`. -/
theorem vm_trace_eq_PNT_psi (N : ℕ) : vm_trace N = TDLean.PNT.psi N := by
  rw [vm_trace_eq_psi, psi_eq_PNT_psi]

/-- ORACLE: spectral-theory/Ell2VonMangoldt.v : vm_trace_upper. -/
theorem vm_trace_upper (N : ℕ) : vm_trace N ≤ N * (2 * Real.log 2 + 2) := by
  rw [vm_trace_eq_psi]; exact ChebyshevBound.chebyshev_psi_bound.2.1 N

/-- ORACLE: spectral-theory/Ell2VonMangoldt.v : vm_trace_lower. -/
theorem vm_trace_lower (M : ℕ) :
    ((2 * M : ℕ) : ℝ) * Real.log 2 - Real.log ((2 * M + 1 : ℕ) : ℝ) ≤ vm_trace (2 * M) := by
  rw [vm_trace_eq_psi]; exact ChebyshevBound.chebyshev_psi_bound.2.2.2 M

/-- ORACLE: spectral-theory/Ell2VonMangoldt.v : vm_eigenvalue_nonneg. -/
theorem vm_eigenvalue_nonneg (i : ℕ) : 0 ≤ Lam i := Lam_nonneg i

/-! ## The operator is unbounded -/

/-- The symbol `Λ` is unbounded: `Λ(p) = log p` for the infinitely many primes. -/
theorem Lam_unbounded (M : ℝ) : ∃ n, M < Lam n := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (⌈Real.exp M⌉₊ + 1)
  refine ⟨p, ?_⟩
  rw [Lam_eq_vonMangoldt, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have h1 : Real.exp M < p := by
    have := Nat.le_ceil (Real.exp M)
    have h2 : ((⌈Real.exp M⌉₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp_ge
    push_cast at h2; linarith
  rw [← Real.exp_lt_exp, Real.exp_log (by linarith [Real.exp_pos M])]
  exact h1

/-- Indices with rapidly increasing `Λ`: `Λ(bigIdx (k+1)) > 2^{k+1} + Λ(bigIdx k)`. -/
noncomputable def bigIdx : ℕ → ℕ
  | 0 => Classical.choose (Lam_unbounded 1)
  | k + 1 => Classical.choose (Lam_unbounded (2 ^ (k + 1) + Lam (bigIdx k)))

theorem bigIdx_spec (k : ℕ) : (2 : ℝ) ^ k < Lam (bigIdx k) := by
  cases k with
  | zero => simpa [bigIdx] using Classical.choose_spec (Lam_unbounded 1)
  | succ k =>
    have := Classical.choose_spec (Lam_unbounded (2 ^ (k + 1) + Lam (bigIdx k)))
    have h0 := Lam_nonneg (bigIdx k)
    simp only [bigIdx]; linarith

theorem bigIdx_strictMono : StrictMono (fun k => Lam (bigIdx k)) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have := Classical.choose_spec (Lam_unbounded (2 ^ (k + 1) + Lam (bigIdx k)))
  have h0 : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  simp only [bigIdx]; linarith

theorem bigIdx_injective : Function.Injective bigIdx := fun a b h =>
  bigIdx_strictMono.injective (by simp only [h])

/-- The witness: `f = Λ⁻¹` on the range of `bigIdx`, `0` elsewhere. -/
noncomputable def badVec (n : ℕ) : ℝ := by
  classical exact if n ∈ Set.range bigIdx then (Lam n)⁻¹ else 0

/-- `D_Λ` does not map ℓ² into ℓ²: `badVec ∈ ℓ²` but `Λ · badVec ∉ ℓ²` (it is the indicator
of an infinite set). So `D_Λ` is unbounded and only densely defined. -/
theorem not_Ell2_Dmul_Lam : Ell2 badVec ∧ ¬ Ell2 (Dmul Lam badVec) := by
  classical
  have hpos : ∀ k, 0 < Lam (bigIdx k) := fun k =>
    lt_trans (by positivity) (bigIdx_spec k)
  constructor
  · rw [ell2_iff_summable, ← bigIdx_injective.summable_iff (fun n hn => by
      simp only [badVec, if_neg hn]; ring)]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
    simp only [Function.comp, badVec, Set.mem_range_self, if_true]
    rw [inv_pow, show ((1 : ℝ) / 4) ^ k = (((2 : ℝ) ^ k) ^ 2)⁻¹ by
      rw [← pow_mul, mul_comm, pow_mul, one_div, inv_pow]; norm_num]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (bigIdx_spec k).le 2)
  · rw [ell2_iff_summable, ← bigIdx_injective.summable_iff (fun n hn => by
      simp only [Dmul, badVec, if_neg hn]; ring)]
    intro h
    have h1 : (fun k => (Dmul Lam badVec ∘ bigIdx) k ^ 2) = fun _ => (1 : ℝ) := by
      funext k
      simp only [Function.comp, Dmul, badVec, Set.mem_range_self, if_true]
      rw [mul_inv_cancel₀ (hpos k).ne', one_pow]
    have := h.tendsto_atTop_zero
    simp only [Function.comp_def] at this h1
    rw [h1] at this
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

end TDLean.Spectral.Ell2VonMangoldt
