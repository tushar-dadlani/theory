/-
  TDLean.Spectral.ChebyshevBound

  ORACLE: spectral-theory/ChebyshevBound.v

  WHAT IS PROVED. All thirty-six Rocq results: Chebyshev's two-sided bound on
  `ψ(N) = ∑_{n ≤ N} Λ(n)` with explicit constants, for every `N : ℕ`,
  * `ψ(N) ≤ (2 log 2 + 2) N` (`psi_upper`),
  * `ψ(N) ≥ (N - 1) log 2 - log (N + 1)` (`psi_lower`),
  * `ψ(2M) ≥ 2M log 2 - log (2M + 1)` (`psi_lower_even`),
  packaged with `0 < log 2` as `chebyshev_psi_bound`. The route is Rocq's:
  `D(N) = chsum N - 2 chsum ⌊N/2⌋ = ∑_{d ≤ N} Λ(d)·(⌊N/d⌋ mod 2)` (`coef`, `D_as_sum`)
  is squeezed, `ψ(N) - ψ(⌊N/2⌋) ≤ D(N) ≤ ψ(N)` (`squeeze_lower`, `squeeze_upper`);
  `D(N) = log N! - 2 log ⌊N/2⌋!` (`Dch_eq_ln`, from the order-swap identity of
  `Chebyshev.v`) and the central binomial bounds give `D(2M) ≤ 2M log 2`,
  `D(2M) ≥ 2M log 2 - log(2M+1)`, `D(N) ≤ N log 2 + log(N+1)` (`D_upper_even`,
  `D_lower_even`, `D_upper`); strong induction on `N` closes the upper bound. The list-sum
  toolkit (`Rsum_*`), `coef` facts, and log helpers are transcribed alongside.

  MATHLIB / REPOSITORY IDENTIFICATIONS. Rocq `Lam` is `ArithmeticFunction.vonMangoldt`
  (`VonMangoldtGlobal.Lam_eq_vonMangoldt`); Rocq `psi`, `chsum` are `Chebyshev.psi`,
  `Chebyshev.chsum` (sums over `Icc 1 N`); `Rsum f a n = ∑_{i < n} f (a + i)`
  (`Rsum f 1 N = ∑ n ∈ Icc 1 N, f n`, `Rsum_one_eq`); `ln (INR n) = Real.log n` (`n ≥ 1`;
  `log 0 = 0` in both); `fact = Nat.factorial`; the central binomial bounds are
  `CentralBinomialBound.central_upper/lower`. `psi N` is the repository's
  `TDLean.PNT.psi N` (`Chebyshev.psi_eq_PNT_psi`), so `psi_upper` gives
  `TDLean.PNT.psi x ≤ (2 log 2 + 2) x` for every real `x ≥ 0` (`PNT_psi_le_Kup`), a sharper
  constant than the repository's `TDLean.PNT.Ccheb = log 4 + 40/log 2` (`Kup_le_Ccheb`), and
  the matching lower bound `PNT_psi_ge`. mathlib's `Mathlib.NumberTheory.Chebyshev` is not
  used (banned by the from-scratch rule).

  FINDINGS. All true as stated, none vacuous. `psi_lower` is meaningful only for large `N`
  (for `N ≤ 2` its left side is negative). Axioms: the standard three.
-/
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.CentralBinomialBound
import TDLean.PNT.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace TDLean.Spectral.ChebyshevBound

open Finset ArithmeticFunction TDLean.Spectral.Chebyshev

/-! ## A sum toolkit -/

/-- ORACLE: spectral-theory/ChebyshevBound.v : Rsum. `∑_{i=a}^{a+n-1} f i`. -/
def Rsum (f : ℕ → ℝ) (a n : ℕ) : ℝ := ∑ i ∈ range n, f (a + i)

/-- `Rsum f 1 N` is the sum over `Icc 1 N`. -/
theorem Rsum_one_eq (f : ℕ → ℝ) (N : ℕ) : Rsum f 1 N = ∑ n ∈ Icc 1 N, f n := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Rsum]
  simp

/-- ORACLE: spectral-theory/ChebyshevBound.v : Rsum_split. -/
theorem Rsum_split (f : ℕ → ℝ) (a m k : ℕ) : Rsum f a (m + k) = Rsum f a m + Rsum f (a + m) k := by
  simp only [Rsum, Finset.sum_range_add, add_assoc]

/-- ORACLE: spectral-theory/ChebyshevBound.v : Rsum_le. -/
theorem Rsum_le (f g : ℕ → ℝ) (a n : ℕ) (H : ∀ i, a ≤ i → i < a + n → f i ≤ g i) :
    Rsum f a n ≤ Rsum g a n :=
  Finset.sum_le_sum fun i hi => H _ (by omega) (by simp at hi; omega)

/-- ORACLE: spectral-theory/ChebyshevBound.v : Rsum_ext. -/
theorem Rsum_ext (f g : ℕ → ℝ) (a n : ℕ) (H : ∀ i, a ≤ i → i < a + n → f i = g i) :
    Rsum f a n = Rsum g a n :=
  Finset.sum_congr rfl fun i hi => H _ (by omega) (by simp at hi; omega)

/-- ORACLE: spectral-theory/ChebyshevBound.v : Rsum_nonneg. -/
theorem Rsum_nonneg (f : ℕ → ℝ) (a n : ℕ) (H : ∀ i, a ≤ i → i < a + n → 0 ≤ f i) :
    0 ≤ Rsum f a n :=
  Finset.sum_nonneg fun i hi => H _ (by omega) (by simp at hi; omega)

/-- ORACLE: spectral-theory/ChebyshevBound.v : Rsum_scale. -/
theorem Rsum_scale (c : ℝ) (f : ℕ → ℝ) (a n : ℕ) :
    c * Rsum f a n = Rsum (fun i => c * f i) a n := by
  rw [Rsum, Rsum, Finset.mul_sum]

/-- ORACLE: spectral-theory/ChebyshevBound.v : Rsum_minus. -/
theorem Rsum_minus (f g : ℕ → ℝ) (a n : ℕ) :
    Rsum f a n - Rsum g a n = Rsum (fun i => f i - g i) a n := by
  rw [Rsum, Rsum, Rsum, Finset.sum_sub_distrib]

/-- ORACLE: spectral-theory/ChebyshevBound.v : Rsum_const0. -/
theorem Rsum_const0 (a n : ℕ) : Rsum (fun _ => 0) a n = 0 := by simp [Rsum]

/-- ORACLE: spectral-theory/ChebyshevBound.v : div2_le. -/
theorem div2_le (N : ℕ) : N / 2 ≤ N := Nat.div_le_self N 2

/-! ## The `{0,1}` coefficient -/

/-- ORACLE: spectral-theory/ChebyshevBound.v : coef. `⌊N/d⌋ - 2⌊N/2d⌋`. -/
def coef (N d : ℕ) : ℕ := N / d - 2 * (N / (2 * d))

/-- ORACLE: spectral-theory/ChebyshevBound.v : coef_eq_mod. -/
theorem coef_eq_mod (N d : ℕ) (_hd : 1 ≤ d) : coef N d = N / d % 2 := floor_half_step N d

/-- ORACLE: spectral-theory/ChebyshevBound.v : coef_le1. -/
theorem coef_le1 (N d : ℕ) (hd : 1 ≤ d) : coef N d ≤ 1 := by
  rw [coef_eq_mod N d hd]; have := Nat.mod_lt (N / d) two_pos; omega

/-- ORACLE: spectral-theory/ChebyshevBound.v : coef_tail.
    On the top half `N/2 < d ≤ N` the coefficient is `1`. -/
theorem coef_tail (N d : ℕ) (hlo : N / 2 < d) (hhi : d ≤ N) : coef N d = 1 := by
  have hd : 0 < d := by omega
  have h2d : N < 2 * d := by omega
  have hq : N / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hq2 : N / (2 * d) = 0 := Nat.div_eq_of_lt h2d
  simp [coef, hq, hq2]

/-! ## The squeeze -/

/-- `⌊N/2⌋/d = ⌊N/(2d)⌋`. -/
theorem div_half_div (N d : ℕ) : N / 2 / d = N / (2 * d) := Nat.div_div_eq_div_mul N 2 d

/-- ORACLE: spectral-theory/ChebyshevBound.v : chsum_half.
    `chsum ⌊N/2⌋` re-indexed over `[1, N]` with `⌊N/2d⌋` (zero past `N/2`). -/
theorem chsum_half (N : ℕ) :
    chsum (N / 2) = Rsum (fun d => Λ d * ((N / (2 * d) : ℕ) : ℝ)) 1 N := by
  rw [Rsum_one_eq, chsum]
  simp_rw [div_half_div]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (div2_le N)) fun d hd hnd => ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hd hnd
  have : N / (2 * d) = 0 := Nat.div_eq_of_lt (by have := hnd hd.1; omega)
  simp [this]

/-- ORACLE: spectral-theory/ChebyshevBound.v : psi_Rsum. -/
theorem psi_Rsum (N : ℕ) : psi N = Rsum (fun n => Λ n) 1 N := by rw [Rsum_one_eq, psi]

/-- ORACLE: spectral-theory/ChebyshevBound.v : INR2. -/
theorem INR2 : ((2 : ℕ) : ℝ) = 2 := by norm_num

/-- ORACLE: spectral-theory/ChebyshevBound.v : Rsum_split_half. -/
theorem Rsum_split_half (f : ℕ → ℝ) (N : ℕ) :
    Rsum f 1 N = Rsum f 1 (N / 2) + Rsum f (1 + N / 2) (N - N / 2) := by
  rw [← Rsum_split]; congr 1; have := div2_le N; omega

/-- ORACLE: spectral-theory/ChebyshevBound.v : Dch. `D(N) = chsum N - 2 chsum ⌊N/2⌋`. -/
noncomputable def Dch (N : ℕ) : ℝ := chsum N - 2 * chsum (N / 2)

/-- ORACLE: spectral-theory/ChebyshevBound.v : D_as_sum.
    `D(N) = ∑_{d ≤ N} Λ(d) · coef N d`. -/
theorem D_as_sum (N : ℕ) : Dch N = Rsum (fun d => Λ d * (coef N d : ℝ)) 1 N := by
  have hN : chsum N = Rsum (fun d => Λ d * ((N / d : ℕ) : ℝ)) 1 N := by rw [Rsum_one_eq, chsum]
  rw [Dch, hN, chsum_half, Rsum_scale, Rsum_minus]
  refine Rsum_ext _ _ _ _ fun d _ _ => ?_
  have hge : 2 * (N / (2 * d)) ≤ N / d := by
    rw [show 2 * d = d * 2 by ring, ← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le (N / d) 2
  rw [coef, Nat.cast_sub hge]; push_cast; ring

/-- ORACLE: spectral-theory/ChebyshevBound.v : squeeze_upper. `D(N) ≤ ψ(N)`. -/
theorem squeeze_upper (N : ℕ) : Dch N ≤ psi N := by
  rw [D_as_sum, psi_Rsum]
  refine Rsum_le _ _ _ _ fun d hd _ => ?_
  have hc : (coef N d : ℝ) ≤ 1 := by exact_mod_cast coef_le1 N d hd
  have := vonMangoldt_nonneg (n := d)
  nlinarith

/-- ORACLE: spectral-theory/ChebyshevBound.v : squeeze_lower. `ψ(N) - ψ(⌊N/2⌋) ≤ D(N)`. -/
theorem squeeze_lower (N : ℕ) : psi N - psi (N / 2) ≤ Dch N := by
  rw [D_as_sum]
  have htail : psi N - psi (N / 2) = Rsum (fun n => Λ n) (1 + N / 2) (N - N / 2) := by
    rw [psi_Rsum, psi_Rsum, Rsum_split_half (fun n => Λ n) N]; ring
  rw [htail, Rsum_split_half (fun d => Λ d * (coef N d : ℝ)) N]
  have hhead : 0 ≤ Rsum (fun d => Λ d * (coef N d : ℝ)) 1 (N / 2) :=
    Rsum_nonneg _ _ _ fun d _ _ => mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have heq : Rsum (fun d => Λ d * (coef N d : ℝ)) (1 + N / 2) (N - N / 2)
      = Rsum (fun n => Λ n) (1 + N / 2) (N - N / 2) := by
    refine Rsum_ext _ _ _ _ fun d h1 h2 => ?_
    rw [coef_tail N d (by omega) (by have := div2_le N; omega)]; simp
  linarith

/-! ## The numerical input -/

/-- ORACLE: spectral-theory/ChebyshevBound.v : lnfact_pos. -/
theorem lnfact_pos (n : ℕ) : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos

/-- ORACLE: spectral-theory/ChebyshevBound.v : lpos. -/
theorem lpos (n : ℕ) (hn : 1 ≤ n) : 0 ≤ Real.log n :=
  Real.log_nonneg (by exact_mod_cast hn)

/-- ORACLE: spectral-theory/ChebyshevBound.v : ln_le. -/
theorem ln_le (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log hx hxy

/-- ORACLE: spectral-theory/ChebyshevBound.v : ln4. -/
theorem ln4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by
  rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

/-- ORACLE: spectral-theory/ChebyshevBound.v : half_2M. -/
theorem half_2M (M : ℕ) : 2 * M / 2 = M := by omega

/-- ORACLE: spectral-theory/ChebyshevBound.v : Dch_eq_ln.
    `D(N) = log N! - 2 log ⌊N/2⌋!`. -/
theorem Dch_eq_ln (N : ℕ) :
    Dch N = Real.log (N.factorial : ℝ) - 2 * Real.log ((N / 2).factorial : ℝ) := by
  rw [Dch, ← order_swap_identity, ← order_swap_identity, Tlog_eq_ln_fact, Tlog_eq_ln_fact]

/-- `log (4^M (M!)²) = 2M log 2 + 2 log M!`. -/
theorem log_central (M : ℕ) :
    Real.log ((4 ^ M * (M.factorial * M.factorial) : ℕ) : ℝ)
      = (2 * M : ℕ) * Real.log 2 + 2 * Real.log (M.factorial : ℝ) := by
  have hb := lnfact_pos M
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hb.ne' hb.ne', Real.log_pow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

/-- ORACLE: spectral-theory/ChebyshevBound.v : D_upper_even. `D(2M) ≤ 2M log 2`. -/
theorem D_upper_even (M : ℕ) : Dch (2 * M) ≤ ((2 * M : ℕ) : ℝ) * Real.log 2 := by
  rw [Dch_eq_ln, half_2M]
  have HC : ((2 * M).factorial : ℝ) ≤ ((4 ^ M * (M.factorial * M.factorial) : ℕ) : ℝ) := by
    exact_mod_cast CentralBinomialBound.central_upper M
  have := ln_le _ _ (lnfact_pos _) HC
  rw [log_central] at this
  linarith

/-- ORACLE: spectral-theory/ChebyshevBound.v : D_lower_even.
    `2M log 2 - log (2M + 1) ≤ D(2M)`. -/
theorem D_lower_even (M : ℕ) :
    ((2 * M : ℕ) : ℝ) * Real.log 2 - Real.log ((2 * M + 1 : ℕ) : ℝ) ≤ Dch (2 * M) := by
  rw [Dch_eq_ln, half_2M]
  have HC : ((4 ^ M * (M.factorial * M.factorial) : ℕ) : ℝ)
      ≤ (((2 * M + 1) * (2 * M).factorial : ℕ) : ℝ) := by
    exact_mod_cast CentralBinomialBound.central_lower M
  have hpos : (0 : ℝ) < ((4 ^ M * (M.factorial * M.factorial) : ℕ) : ℝ) := by positivity
  have := ln_le _ _ hpos HC
  rw [log_central, Nat.cast_mul (2 * M + 1) ((2 * M).factorial),
    Real.log_mul (by positivity) (lnfact_pos _).ne'] at this
  push_cast at this ⊢
  linarith

/-- ORACLE: spectral-theory/ChebyshevBound.v : D_upper.
    `D(N) ≤ N log 2 + log (N + 1)` for every `N`. -/
theorem D_upper (N : ℕ) :
    Dch N ≤ (N : ℝ) * Real.log 2 + Real.log ((N + 1 : ℕ) : ℝ) := by
  have hln2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
  · have := D_upper_even M
    have := lpos (2 * M + 1) (by omega)
    push_cast at *; linarith
  · set N := 2 * M + 1 with hNdef
    have hdch : Dch N = Real.log (N.factorial : ℝ) - 2 * Real.log (M.factorial : ℝ) := by
      rw [Dch_eq_ln, show N / 2 = M by omega]
    have hfN : (N.factorial : ℝ) = ((2 * M + 1 : ℕ) : ℝ) * ((2 * M).factorial : ℝ) := by
      rw [show N = 2 * M + 1 from rfl, Nat.factorial_succ]; push_cast; ring
    have HC : ((2 * M).factorial : ℝ) ≤ ((4 ^ M * (M.factorial * M.factorial) : ℕ) : ℝ) := by
      exact_mod_cast CentralBinomialBound.central_upper M
    have h1 := ln_le _ _ (lnfact_pos _) HC
    rw [log_central] at h1
    have hs : (0 : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by positivity
    have h2 : Real.log (N.factorial : ℝ)
        = Real.log ((2 * M + 1 : ℕ) : ℝ) + Real.log ((2 * M).factorial : ℝ) := by
      rw [hfN, Real.log_mul hs.ne' (lnfact_pos _).ne']
    have hmono : Real.log ((2 * M + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      ln_le _ _ hs (by exact_mod_cast (by omega : 2 * M + 1 ≤ N + 1))
    have hNln : ((2 * M : ℕ) : ℝ) * Real.log 2 ≤ (N : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 2 * M ≤ N)) hln2
    rw [hdch]; linarith

/-! ## The Chebyshev bound -/

/-- ORACLE: spectral-theory/ChebyshevBound.v : ln_self1. `log x ≤ x - 1`. -/
theorem ln_self1 (x : ℝ) (hx : 0 < x) : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx

/-- ORACLE: spectral-theory/ChebyshevBound.v : ln_Sn_le. `log (n+1) ≤ n`. -/
theorem ln_Sn_le (n : ℕ) : Real.log ((n + 1 : ℕ) : ℝ) ≤ n := by
  have := ln_self1 ((n + 1 : ℕ) : ℝ) (by positivity)
  push_cast at *; linarith

/-- ORACLE: spectral-theory/ChebyshevBound.v : psi_0. -/
theorem psi_0 : psi 0 = 0 := by simp [psi]

/-- ORACLE: spectral-theory/ChebyshevBound.v : Kup. `2 log 2 + 2`. -/
noncomputable def Kup : ℝ := 2 * Real.log 2 + 2

/-- ORACLE: spectral-theory/ChebyshevBound.v : psi_upper. `ψ(N) ≤ (2 log 2 + 2) N`. -/
theorem psi_upper (N : ℕ) : psi N ≤ N * Kup := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp [psi_0]
    set m := N / 2
    have hm : m < N := Nat.div_lt_self hpos (by norm_num)
    have IHm := IH m hm
    have HS := squeeze_lower N
    have HD := D_upper N
    have HL := ln_Sn_le N
    have H2M : 2 * (m : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * m ≤ N)
    have hln2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hprod : 2 * ((m : ℝ) * Real.log 2) ≤ N * Real.log 2 := by nlinarith
    unfold Kup at *
    nlinarith

/-- ORACLE: spectral-theory/ChebyshevBound.v : psi_lower_even.
    `ψ(2M) ≥ 2M log 2 - log (2M + 1)`. -/
theorem psi_lower_even (M : ℕ) :
    ((2 * M : ℕ) : ℝ) * Real.log 2 - Real.log ((2 * M + 1 : ℕ) : ℝ) ≤ psi (2 * M) :=
  (D_lower_even M).trans (squeeze_upper (2 * M))

/-- ORACLE: spectral-theory/ChebyshevBound.v : psi_succ. -/
theorem psi_succ (n : ℕ) : psi (n + 1) = psi n + Λ (n + 1) := by
  rw [psi, psi, Finset.sum_Icc_succ_top (by omega)]

/-- ORACLE: spectral-theory/ChebyshevBound.v : psi_mono. -/
theorem psi_mono (a b : ℕ) (hab : a ≤ b) : psi a ≤ psi b := by
  refine monotone_nat_of_le_succ (fun n => ?_) hab
  rw [psi_succ]; linarith [vonMangoldt_nonneg (n := n + 1)]

/-- ORACLE: spectral-theory/ChebyshevBound.v : psi_lower.
    `ψ(N) ≥ (N - 1) log 2 - log (N + 1)` for every `N`. -/
theorem psi_lower (N : ℕ) :
    ((N : ℝ) - 1) * Real.log 2 - Real.log ((N + 1 : ℕ) : ℝ) ≤ psi N := by
  have hle : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
  have HM := psi_mono _ _ hle
  have HE := psi_lower_even (N / 2)
  have hln2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have Ha : (N : ℝ) - 1 ≤ ((2 * (N / 2) : ℕ) : ℝ) := by
    have : N ≤ 2 * (N / 2) + 1 := by omega
    have : (N : ℝ) ≤ ((2 * (N / 2) : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hprod := mul_le_mul_of_nonneg_right Ha hln2
  have hmono : Real.log ((2 * (N / 2) + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    ln_le _ _ (by positivity) (by exact_mod_cast (by omega : 2 * (N / 2) + 1 ≤ N + 1))
  linarith

/-- ORACLE: spectral-theory/ChebyshevBound.v : chebyshev_psi_bound.
    `ψ(x) ≍ x`, two-sided, every `N`, explicit constants. -/
theorem chebyshev_psi_bound :
    0 < Real.log 2
    ∧ (∀ N : ℕ, psi N ≤ N * (2 * Real.log 2 + 2))
    ∧ (∀ N : ℕ, ((N : ℝ) - 1) * Real.log 2 - Real.log ((N + 1 : ℕ) : ℝ) ≤ psi N)
    ∧ (∀ M : ℕ, ((2 * M : ℕ) : ℝ) * Real.log 2 - Real.log ((2 * M + 1 : ℕ) : ℝ)
        ≤ psi (2 * M)) :=
  ⟨Real.log_pos (by norm_num), psi_upper, psi_lower, psi_lower_even⟩

/-! ## The repository's `ψ` on the reals -/

theorem PNT_psi_floor (x : ℝ) : TDLean.PNT.psi x = psi ⌊x⌋₊ := by
  rw [psi_eq_PNT_psi, TDLean.PNT.psi, TDLean.PNT.psi, Nat.floor_natCast]

/-- `ψ(x) ≤ (2 log 2 + 2) x` for every real `x ≥ 0` (repository's `TDLean.PNT.psi`). -/
theorem PNT_psi_le_Kup (x : ℝ) (hx : 0 ≤ x) : TDLean.PNT.psi x ≤ Kup * x := by
  rw [PNT_psi_floor]
  have hK : 0 ≤ Kup := by unfold Kup; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  calc psi ⌊x⌋₊ ≤ (⌊x⌋₊ : ℝ) * Kup := psi_upper _
    _ ≤ x * Kup := mul_le_mul_of_nonneg_right (Nat.floor_le hx) hK
    _ = Kup * x := mul_comm _ _

/-- `ψ(x) ≥ (⌊x⌋ - 1) log 2 - log (⌊x⌋ + 1)` (repository's `TDLean.PNT.psi`). -/
theorem PNT_psi_ge (x : ℝ) :
    ((⌊x⌋₊ : ℝ) - 1) * Real.log 2 - Real.log ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ TDLean.PNT.psi x := by
  rw [PNT_psi_floor]; exact psi_lower _

/-- The Rocq constant is sharper than the repository's `Ccheb = log 4 + 40/log 2`. -/
theorem Kup_le_Ccheb : Kup ≤ TDLean.PNT.Ccheb := by
  have h2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith
  have h2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have : 2 ≤ 40 / Real.log 2 := by rw [le_div_iff₀ h2p]; linarith
  unfold Kup TDLean.PNT.Ccheb; linarith

end TDLean.Spectral.ChebyshevBound
