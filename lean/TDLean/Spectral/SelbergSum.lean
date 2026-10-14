/-
  TDLean.Spectral.SelbergSum

  ORACLE: spectral-theory/SelbergSum.v

  WHAT IS PROVED. Two exact combinatorial identities; no asymptotics.
  * `hyperbola_swap`: `Σ_{n≤N} Σ_{d∣n} F(d, n/d) = Σ_{d≤N} Σ_{m≤N/d} F(d, m)` for every
    `F : ℕ → ℕ → ℝ` (the bijection `(n, d) ↦ (d, n/d)` onto `{(d, m) : dm ≤ N}`).
  * `selberg_sum_eq`: `Σ_{n≤N} Lam2 n = Σ_{d≤N} μ(d) S(N/d)` with `S(y) = Σ_{m≤y} log² m`
    (`Slog2`) and `Lam2 n = Λ(n) log n + Σ_{d∣n} Λ(d)Λ(n/d)` — the summed Selberg identity.
  * `mu_hyperbola`: `Σ_{d≤N} μ(d) ⌊N/d⌋ = 1` for `N ≥ 1`.
  Helpers `Rls_seq_cons`, `Rls_seq_const`. All 5 Rocq results ported (plus the definition
  `Slog2`).

  Not proved in this file (nor in Rocq) — proved downstream in `SumLogSq.selberg_symmetry_formula`
  from the ingredients below: the summatory Selberg formula
  `Σ_{n≤N} Λ(n) log n + Σ_{mn≤N} Λ(m)Λ(n) = 2N log N + O(N)`. The Rocq file's closing note
  lists what is missing: the asymptotic of `S(y)` (`= y log² y − 2y log y + 2y + O(log² y)`)
  and the Möbius-sum bounds that turn `Σ_{d≤N} μ(d) S(N/d)` into `2N log N + O(N)`. The
  statement is `SelbergRForm.SelbergSummatory`, there shown equivalent to its ψ-form.
  This file proves only the exact rewriting of its left side as a Möbius-weighted hyperbola
  sum, plus `mu_hyperbola`, an ingredient of the missing bounds.

  MATHLIB / REPOSITORY IDENTIFICATIONS. Rocq `Rls (seq 1 N) f` = `∑ n ∈ Icc 1 N, f n`
  (`Rls_seq`); `Rls (divisors n)` = `∑ d ∈ n.divisors` (`RealMobius.Rls_divisors`); Rocq `mu`
  = `ArithmeticFunction.moebius` (`DirichletConv.mu_eq_moebius`); `Lam2` =
  `(Λ.pmul log + Λ * Λ) n` (`SelbergSymmetry.Lam2_eq_arith`). `hyperbola_swap` is
  `SelbergSymmetry.sum_Icc_divisors` (wave 5) and `selberg_sum_eq` is
  `SelbergSymmetry.selberg_summatory`; `mu_hyperbola` is the summatory form of `μ * ζ = 1`
  (`ArithmeticFunction.moebius_mul_coe_zeta`), stated over `Icc` as `sum_moebius_mul_div`.

  FINDINGS. All true as stated, none vacuous. `mu_hyperbola` needs `1 ≤ N` (at `N = 0` the
  sum is `0`). The name "SelbergSum" promises the summatory formula; the file contains its
  combinatorial first step only. Rocq "Axiom-clean"; Lean `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.SelbergSymmetry

namespace TDLean.Spectral.SelbergSum

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open TDLean.Spectral.RealMobius (Rls Rls_divisors Rls_eq_finset_sum)
open TDLean.Spectral.VonMangoldtGlobal (divisors)
open TDLean.Spectral.DirichletConv (mu mu_eq_moebius)
open TDLean.Spectral.SelbergSymmetry (Lam2 selberg_summatory sum_Icc_divisors)

/-- Rocq `Rls (seq 1 N) f` is the `Finset` sum over `Icc 1 N`. -/
theorem Rls_seq (f : ℕ → ℝ) (N : ℕ) : Rls (List.range' 1 N) f = ∑ n ∈ Icc 1 N, f n := by
  rw [Rls_eq_finset_sum _ _ List.nodup_range']
  congr 1; ext x; simp only [List.mem_toFinset, List.mem_range'_1, mem_Icc]; omega

/-- ORACLE: spectral-theory/SelbergSum.v : Rls_seq_cons. -/
theorem Rls_seq_cons (f : ℕ → ℝ) (a n : ℕ) :
    Rls (List.range' a (n + 1)) f = f a + Rls (List.range' (a + 1) n) f := by
  simp [Rls, List.range'_succ]

/-- ORACLE: spectral-theory/SelbergSum.v : hyperbola_swap.
    `Σ_{n≤N} Σ_{d∣n} F(d, n/d) = Σ_{d≤N} Σ_{m≤N/d} F(d, m)`. -/
theorem hyperbola_swap (F : ℕ → ℕ → ℝ) (N : ℕ) :
    Rls (List.range' 1 N) (fun n => Rls (divisors n) (fun d => F d (n / d)))
      = Rls (List.range' 1 N) (fun d => Rls (List.range' 1 (N / d)) (fun m => F d m)) := by
  simp only [Rls_seq, Rls_divisors]
  exact sum_Icc_divisors F N

/-- Rocq `Slog2 y = Σ_{m≤y} log² m`. -/
noncomputable def Slog2 (y : ℕ) : ℝ := Rls (List.range' 1 y) (fun m => Real.log m ^ 2)

theorem Slog2_eq (y : ℕ) : Slog2 y = ∑ m ∈ Icc 1 y, Real.log m ^ 2 := Rls_seq _ _

/-- ORACLE: spectral-theory/SelbergSum.v : selberg_sum_eq.
    `Σ_{n≤N} Lam2 n = Σ_{d≤N} μ(d) S(⌊N/d⌋)`, `S(y) = Σ_{m≤y} log² m`. -/
theorem selberg_sum_eq (N : ℕ) :
    Rls (List.range' 1 N) Lam2
      = Rls (List.range' 1 N) (fun d => (mu d : ℝ) * Slog2 (N / d)) := by
  simp only [Rls_seq, Slog2_eq, mu_eq_moebius]
  exact selberg_summatory N

/-- ORACLE: spectral-theory/SelbergSum.v : Rls_seq_const. -/
theorem Rls_seq_const (c : ℝ) (a k : ℕ) : Rls (List.range' a k) (fun _ => c) = c * k := by
  simp [Rls, mul_comm]

/-- mathlib form of `mu_hyperbola`: `Σ_{d≤N} μ(d) ⌊N/d⌋ = 1` (`N ≥ 1`). -/
theorem sum_moebius_mul_div (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) = 1 := by
  have h1 : ∀ d ∈ Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ)
      = ∑ m ∈ Icc 1 (N / d), (fun d (_ : ℕ) => (μ d : ℝ)) d m := fun d _ => by
    simp [mul_comm]
  rw [sum_congr rfl h1, ← sum_Icc_divisors]
  have h2 : ∀ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 :=
    fun n _ => RealMobius.sum_moebius_divisors_real n
  rw [sum_congr rfl h2, sum_ite_eq' (Icc 1 N) 1 (fun _ => (1 : ℝ))]
  simp [mem_Icc, hN]

/-- ORACLE: spectral-theory/SelbergSum.v : mu_hyperbola.
    `Σ_{d≤N} μ(d) ⌊N/d⌋ = 1` for `N ≥ 1`. -/
theorem mu_hyperbola (N : ℕ) (hN : 1 ≤ N) :
    Rls (List.range' 1 N) (fun d => (mu d : ℝ) * ((N / d : ℕ) : ℝ)) = 1 := by
  rw [Rls_seq]; simp only [mu_eq_moebius]; exact sum_moebius_mul_div N hN

end TDLean.Spectral.SelbergSum
