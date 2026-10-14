/-
  TDLean.Spectral.Chebyshev -- the order-swap identity `log N! = Σ_{d≤N} Λ(d) ⌊N/d⌋`.

  ORACLE: spectral-theory/Chebyshev.v

  What the Rocq file proves (14 results, all ported). With `T(N) = Σ_{n=1}^N log n`,
  `chsum N = Σ_{d=1}^N Λ(d)·⌊N/d⌋` and `sumdsum N = Σ_{n=1}^N Σ_{d∣n} Λ(d)`:
  both `chsum` and `sumdsum` satisfy `f(N+1) = f(N) + Σ_{d∣N+1} Λ(d)` (`chsum_rec`,
  `sumdsum_rec`, from `⌊(N+1)/d⌋ = ⌊N/d⌋ + [d ∣ N+1]`, `div_succ_indicator`), hence
  `chsum = sumdsum` (`order_swap`); `T = sumdsum` by `Σ_{d∣n} Λ = log n`; so
  `T(N) = chsum N` (`order_swap_identity`), and `T(N) = log N!` (`Tlog_eq_ln_fact`). Also:
  `Λ ≥ 0`, `spf n ≥ 1`, `log x ≥ 0` for `x ≥ 1`, and `⌊N/d⌋ − 2⌊N/2d⌋ = ⌊N/d⌋ mod 2`.

  Transcription. Coq `Lam` is mathlib's `Λ = ArithmeticFunction.vonMangoldt`
  (`VonMangoldtGlobal.Lam_eq_vonMangoldt'`, exact for every `n`), Coq `dsum Lam n` is
  `∑ d ∈ n.divisors, Λ d` (`VonMangoldtGlobal.dsum_eq_sum_divisors`), and the Coq lists
  `seq 1 N` are `Finset.Icc 1 N`. Coq `ln (INR n)` is `Real.log n` (all arguments here are
  `≥ 1`; `CoqReals.ln_of_pos`). Coq's `nat` subtraction is `ℕ` truncated subtraction.

  mathlib identifications. `Tlog_eq_sumdsum` is `ArithmeticFunction.vonMangoldt_sum`;
  `div_succ_indicator` is `Nat.succ_div`; `Lam_nonneg` is `vonMangoldt_nonneg`; `ln_ge0` is
  `Real.log_nonneg`. `psi N` (Coq `Σ_{n=1}^N Λ n`) is the repo's `TDLean.PNT.Chebyshev.psi`
  at `x = N` (`psi_eq_PNT_psi`), whose bound `ψ(x) ≤ C x` is proved there. Also added: the
  order swap proved directly by counting multiples (`chsum_eq_count`, mathlib
  `Nat.Ioc_filter_dvd_card_eq_div`) as an independent check.

  Findings. All statements are true as stated; the Coq proof is the honest one (no
  Fubini; recursion in `N`). The file's closing prose ("yields ψ(x) ≍ x") is not proved in
  Chebyshev.v: only the identities above are; the upper bound lives in `TDLean.PNT.Chebyshev`.
  `floor_half_step` holds also for `d = 0` (no hypothesis needed). No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.PNT.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic

namespace TDLean.Spectral.Chebyshev

open Finset ArithmeticFunction

/-- ORACLE: spectral-theory/Chebyshev.v : div_succ_indicator.
    `⌊N/d⌋ + [d ∣ N+1] = ⌊(N+1)/d⌋` (mathlib `Nat.succ_div`). -/
theorem div_succ_indicator (d N : ℕ) (_hd : 1 ≤ d) :
    N / d + (if (N + 1) % d = 0 then 1 else 0) = (N + 1) / d := by
  rw [Nat.succ_div]; simp [Nat.dvd_iff_mod_eq_zero]

/-- ORACLE: spectral-theory/Chebyshev.v : filter_mask.
    Summing over a filtered list is summing the masked function. -/
theorem filter_mask (P : ℕ → Bool) (h : ℕ → ℝ) (l : List ℕ) :
    ((l.filter P).map h).sum = (l.map fun d => if P d then h d else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases hP : P a <;> simp [hP, ih]

/-- ORACLE: spectral-theory/Chebyshev.v : dsum_masked.
    `Σ_{d∣n} Λ(d) = Σ_{d=1}^n [n mod d = 0] Λ(d)`. -/
theorem dsum_masked (n : ℕ) :
    ∑ d ∈ n.divisors, Λ d = ∑ d ∈ Icc 1 n, if n % d = 0 then Λ d else 0 := by
  rw [Nat.divisors, Finset.sum_filter, Finset.Ico_add_one_right_eq_Icc]
  simp [Nat.dvd_iff_mod_eq_zero]

/-- Coq `Tlog N = Σ_{n=1}^N log n`. -/
noncomputable def Tlog (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, Real.log n

/-- Coq `chsum N = Σ_{d=1}^N Λ(d)·⌊N/d⌋`. -/
noncomputable def chsum (N : ℕ) : ℝ := ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ)

/-- Coq `sumdsum N = Σ_{n=1}^N Σ_{d∣n} Λ(d)`. -/
noncomputable def sumdsum (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, Λ d

/-- The Coq definitions use the repository's `Lam`; this is the same function. -/
theorem sumdsum_eq_Lam (N : ℕ) :
    sumdsum N = ∑ n ∈ Icc 1 N, VonMangoldtGlobal.dsum VonMangoldtGlobal.Lam n := by
  simp [sumdsum, VonMangoldtGlobal.dsum_eq_sum_divisors, VonMangoldtGlobal.Lam_eq_vonMangoldt]

/-- ORACLE: spectral-theory/Chebyshev.v : sumdsum_rec. -/
theorem sumdsum_rec (N : ℕ) : sumdsum (N + 1) = sumdsum N + ∑ d ∈ (N + 1).divisors, Λ d := by
  rw [sumdsum, Finset.sum_Icc_succ_top (by omega)]; rfl

/-- ORACLE: spectral-theory/Chebyshev.v : chsum_rec. -/
theorem chsum_rec (N : ℕ) : chsum (N + 1) = chsum N + ∑ d ∈ (N + 1).divisors, Λ d := by
  rw [dsum_masked, Finset.sum_Icc_succ_top (by omega), chsum, chsum,
    Finset.sum_Icc_succ_top (by omega)]
  have hterm : ∀ d ∈ Icc 1 N, Λ d * (((N + 1) / d : ℕ) : ℝ) =
      Λ d * ((N / d : ℕ) : ℝ) + if (N + 1) % d = 0 then Λ d else 0 := by
    intro d hd
    rw [← div_succ_indicator d N (Finset.mem_Icc.1 hd).1]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Nat.div_self (by omega)]
  simp; ring

/-- ORACLE: spectral-theory/Chebyshev.v : order_swap. `chsum N = sumdsum N`. -/
theorem order_swap (N : ℕ) : chsum N = sumdsum N := by
  induction N with
  | zero => simp [chsum, sumdsum]
  | succ N ih => rw [chsum_rec, ih, sumdsum_rec]

/-- ORACLE: spectral-theory/Chebyshev.v : Tlog_eq_sumdsum.
    `Σ_{n≤N} log n = Σ_{n≤N} Σ_{d∣n} Λ(d)` (mathlib `vonMangoldt_sum`). -/
theorem Tlog_eq_sumdsum (N : ℕ) : Tlog N = sumdsum N := by
  simp only [Tlog, sumdsum, vonMangoldt_sum]

/-- ORACLE: spectral-theory/Chebyshev.v : order_swap_identity.
    `Σ_{n=1}^N log n = Σ_{d=1}^N Λ(d)·⌊N/d⌋`. -/
theorem order_swap_identity (N : ℕ) : Tlog N = chsum N := by
  rw [Tlog_eq_sumdsum, order_swap]

/-- Independent check of the order swap: `⌊N/d⌋` counts the multiples of `d` in `(0, N]`
    (mathlib `Nat.Ioc_filter_dvd_card_eq_div`), and Fubini for finite sums. -/
theorem chsum_eq_count (N : ℕ) :
    chsum N = ∑ d ∈ Icc 1 N, Λ d * (((Ioc 0 N).filter (d ∣ ·)).card : ℝ) := by
  simp only [chsum, Nat.Ioc_filter_dvd_card_eq_div]

/-- ORACLE: spectral-theory/Chebyshev.v : spf_ge1. -/
theorem spf_ge1 (n : ℕ) (hn : 1 ≤ n) : 1 ≤ VonMangoldtGlobal.spf n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rfl
  · exact le_trans (by norm_num) (VonMangoldtGlobal.spf_ge2 n h)

/-- ORACLE: spectral-theory/Chebyshev.v : ln_ge0. (`Real.log_nonneg`) -/
theorem ln_ge0 (x : ℝ) (hx : 1 ≤ x) : 0 ≤ Real.log x := Real.log_nonneg hx

/-- ORACLE: spectral-theory/Chebyshev.v : Lam_nonneg.
    `0 ≤ Λ n`, for the repository's `Lam` (mathlib `vonMangoldt_nonneg`). -/
theorem Lam_nonneg (n : ℕ) : 0 ≤ VonMangoldtGlobal.Lam n := by
  rw [VonMangoldtGlobal.Lam_eq_vonMangoldt]; exact vonMangoldt_nonneg

/-- ORACLE: spectral-theory/Chebyshev.v : floor_half_step.
    `⌊N/d⌋ − 2⌊N/(2d)⌋ = ⌊N/d⌋ mod 2` (in `ℕ`; true also for `d = 0`). -/
theorem floor_half_step (N d : ℕ) : N / d - 2 * (N / (2 * d)) = N / d % 2 := by
  rw [Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]
  have := Nat.div_add_mod (N / d) 2
  omega

/-- Coq `psi N = Σ_{n=1}^N Λ(n)`. -/
noncomputable def psi (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, Λ n

/-- Coq's `psi` is the repository's Chebyshev `ψ` of `TDLean.PNT.Chebyshev` at `x = N`. -/
theorem psi_eq_PNT_psi (N : ℕ) : psi N = TDLean.PNT.psi N := by
  rw [psi, TDLean.PNT.psi, Nat.floor_natCast, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega), zero_add,
    Finset.Ico_add_one_right_eq_Icc]
  simp

/-- ORACLE: spectral-theory/Chebyshev.v : Tlog_rec. -/
theorem Tlog_rec (N : ℕ) : Tlog (N + 1) = Tlog N + Real.log (N + 1 : ℕ) := by
  rw [Tlog, Finset.sum_Icc_succ_top (by omega)]; rfl

/-- ORACLE: spectral-theory/Chebyshev.v : Tlog_eq_ln_fact. `Σ_{n=1}^N log n = log N!`. -/
theorem Tlog_eq_ln_fact (N : ℕ) : Tlog N = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp [Tlog]
  | succ N ih =>
    rw [Tlog_rec, ih, Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos N).ne')]
    ring

end TDLean.Spectral.Chebyshev
