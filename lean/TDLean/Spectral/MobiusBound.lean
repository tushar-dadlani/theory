/-
  TDLean.Spectral.MobiusBound

  ORACLE: spectral-theory/MobiusBound.v

  WHAT IS PROVED. Exactly the pointwise bound `−1 ≤ μ(n) ≤ 1` for `n ≥ 1` (`mu_abs_le_1`),
  for the Rocq Möbius function `DirichletConv.mu`, via the prime-power values
  `Σ_{j ≤ k} μ(p^j) = [p^k = 1]` (`Ssum_eq`), `μ(p^a) = ε(p^a) − ε(p^{a−1})` (`mu_ppow_val`),
  `μ(p^a) ∈ [−1, 1]` (`mu_ppow_bound`), and two list-sum helpers (`sumf_nil`, `sumf_app`).
  All 6 Rocq results are ported. Despite the file's name and header ("error-control
  foundation for the Selberg main-term assembly"), it bounds no Möbius *sum*.

  MATHLIB IDENTIFICATIONS.
  * `mu_abs_le_1` is mathlib's `ArithmeticFunction.abs_moebius_le_one` through
    `DirichletConv.mu_eq_moebius` (`abs_mu_le_one`, valid for every `n`, including `0`).
  * `mu_ppow_val` is `ArithmeticFunction.moebius_apply_prime_pow`: `μ(p) = −1`,
    `μ(p^a) = 0` for `a ≥ 2` (`mu_ppow_eq`).
  * `Ssum_eq` is `ArithmeticFunction.moebius_mul_coe_zeta` at `p^k` (via
    `DirichletMult.Sigma_mu_div`).

  LINKS (beyond Rocq). The use the header announces — summing `|μ(d)|·|error|` — is
  `abs_sum_mu_mul_le`: `|Σ_{d ∈ s} μ(d) a_d| ≤ Σ_{d ∈ s} |a_d|`. The Möbius-sum bounds
  that the Selberg assembly actually needs were proved in wave 7 (`SumLogSq`):
  `|Σ_{d≤N} μ(d)/d| ≤ 2` (`SumLogSq.abs_sum_moebius_div_le`) and
  `|Σ_{d≤N} μ(d)/d · log(N/d)| ≤ 7` (`SumLogSq.abs_sum_moebius_log_le`); they are collected in
  `moebius_sum_bounds`, and used there to prove Selberg's symmetry formula
  (`SumLogSq.selberg_symmetry_formula`).

  FINDINGS. True as stated; the hypothesis `1 ≤ n` is unnecessary (`μ 0 = 0`). The Rocq
  section hypothesis `nprime p` is kept as `Nat.Prime p` (`VonMangoldtGlobal.nprime_iff_prime`).
  Rocq "axiom-clean"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletMult
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.SumLogSq

namespace TDLean.Spectral.MobiusBound

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open TDLean.Spectral.HopfGroupTensor (sumf sumf_eq)
open TDLean.Spectral.DirichletConv (mu deps mu_eq_moebius sumf_perm)
open TDLean.Spectral.DirichletMult (Sigma_mu_div mu_1)
open TDLean.Spectral.VonMangoldtGlobal (nprime nprime_iff_prime divisors_primepow)

/-- ORACLE: spectral-theory/MobiusBound.v : sumf_nil. -/
theorem sumf_nil (F : ℕ → ℤ) : sumf ([] : List ℕ) F = 0 := rfl

/-- ORACLE: spectral-theory/MobiusBound.v : sumf_app. -/
theorem sumf_app (l1 l2 : List ℕ) (F : ℕ → ℤ) : sumf (l1 ++ l2) F = sumf l1 F + sumf l2 F :=
  HopfGroupTensor.sumf_app l1 l2 F

section PrimePow

variable (p : ℕ) (hp : nprime p)
include hp

/-- ORACLE: spectral-theory/MobiusBound.v : Ssum_eq. `Σ_{j=0}^k μ(p^j) = [p^k = 1]`
(`seq 0 (S k)` is `List.range' 0 (k + 1)`). -/
theorem Ssum_eq (k : ℕ) :
    sumf ((List.range' 0 (k + 1)).map fun j => p ^ j) mu = deps (p ^ k) := by
  have hp2 := hp.1
  rw [← sumf_perm _ _ mu (divisors_primepow p k hp)]
  exact Sigma_mu_div _ (Nat.one_le_pow _ _ (by omega))

/-- ORACLE: spectral-theory/MobiusBound.v : mu_ppow_val.
`μ(p^a) = ε(p^a) − ε(p^{a−1})` for `a ≥ 1`. -/
theorem mu_ppow_val (a : ℕ) (ha : 1 ≤ a) : mu (p ^ a) = deps (p ^ a) - deps (p ^ (a - 1)) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have h1 := Ssum_eq p hp (a' + 1)
  have h0 := Ssum_eq p hp a'
  rw [List.range'_1_concat, List.map_append, sumf_app, h0] at h1
  simp only [zero_add, List.map_cons, List.map_nil] at h1
  rw [Nat.add_sub_cancel, ← h1]
  show mu (p ^ (a' + 1)) = deps (p ^ a') + (mu (p ^ (a' + 1)) + 0) - deps (p ^ a')
  ring

/-- ORACLE: spectral-theory/MobiusBound.v : mu_ppow_bound. -/
theorem mu_ppow_bound (a : ℕ) (ha : 1 ≤ a) : -1 ≤ mu (p ^ a) ∧ mu (p ^ a) ≤ 1 := by
  rw [mu_ppow_val p hp a ha]
  unfold deps
  split_ifs <;> omega

/-- `mu_ppow_val` in closed form (mathlib `moebius_apply_prime_pow`):
`μ(p) = −1` and `μ(p^a) = 0` for `a ≥ 2`. -/
theorem mu_ppow_eq (a : ℕ) (ha : 1 ≤ a) : mu (p ^ a) = if a = 1 then -1 else 0 := by
  rw [mu_eq_moebius, moebius_apply_prime_pow ((nprime_iff_prime p).1 hp) (by omega)]

end PrimePow

/-- ORACLE: spectral-theory/MobiusBound.v : mu_abs_le_1. **`−1 ≤ μ(n) ≤ 1`** for `n ≥ 1`
(mathlib `ArithmeticFunction.abs_moebius_le_one`). -/
theorem mu_abs_le_1 (n : ℕ) (_hn : 1 ≤ n) : -1 ≤ mu n ∧ mu n ≤ 1 := by
  rw [mu_eq_moebius]
  exact abs_le.1 abs_moebius_le_one

/-- `|μ(n)| ≤ 1` for every `n` (no hypothesis). -/
theorem abs_mu_le_one (n : ℕ) : |mu n| ≤ 1 := by
  rw [mu_eq_moebius]; exact abs_moebius_le_one

/-- (beyond Rocq) The use announced in the Rocq header: Möbius-weighted errors are bounded by
the unweighted ones, `|Σ_{d ∈ s} μ(d) a_d| ≤ Σ_{d ∈ s} |a_d|`. -/
theorem abs_sum_mu_mul_le (s : Finset ℕ) (a : ℕ → ℝ) :
    |∑ d ∈ s, (μ d : ℝ) * a d| ≤ ∑ d ∈ s, |a d| := by
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  have : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  nlinarith [abs_nonneg (a d), abs_nonneg ((μ d : ℝ))]

/-- (link, wave 7) The Möbius-sum bounds used for Selberg's formula, proved in `SumLogSq`:
`|Σ_{d≤N} μ(d)/d| ≤ 2` and `|Σ_{d≤N} μ(d)/d · log(N/d)| ≤ 7` for `N ≥ 1`. -/
theorem moebius_sum_bounds (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Icc 1 N, (μ d : ℝ) / d| ≤ 2 ∧
      |∑ d ∈ Icc 1 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d)| ≤ 7 :=
  ⟨SumLogSq.abs_sum_moebius_div_le N, SumLogSq.abs_sum_moebius_log_le N hN⟩

end TDLean.Spectral.MobiusBound
