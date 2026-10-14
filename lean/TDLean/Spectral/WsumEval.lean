/-
  TDLean.Spectral.WsumEval

  ORACLE: spectral-theory/WsumEval.v

  WHAT IS PROVED. With `g(m) = 2 log m − 2` (`gfun`) and `W(y) = Σ_{m≤y} g(m)/m`
  (`MobiusMertens.Ginv gfun`):
  * `mu_conv_g`: `(μ ∗ g)(n) = Σ_{d∣n} μ(d)(2 log(n/d) − 2) = 2Λ(n) − 2[n = 1]` (`n ≥ 1`),
    from `Λ = μ ∗ log` (`MuLog.Lam_eq_mulog`) and `Σ_{d∣n} μ(d) = [n = 1]`;
  * `Wsum_eval`: `Σ_{d≤N} (μ(d)/d)·W(⌊N/d⌋) = 2·Σ_{n≤N} Λ(n)/n − 2 = 2·msum N − 2` (`N ≥ 1`),
    by `MobiusMertens.conv_swap`;
  * `Wsum_bound`: `|Σ_{d≤N} (μ(d)/d)·W(⌊N/d⌋) − 2 log N| ≤ 2·Kup + 2`, `Kup = 2 log 2 + 2`,
    from Mertens' `|msum N − log N| ≤ Kup` (`MertensVonMangoldt.mertens_lam`).
  All 3 Rocq results and the definition `gfun` ported. So the "weighted sum" is an exact
  evaluation of a Möbius-weighted sum of the partial sums `W`, plus a Mertens bound — one of
  the `2 log N + O(1)` Möbius-sum estimates on the Selberg route.

  MATHLIB IDENTIFICATIONS. Rocq `mu` = `ArithmeticFunction.moebius`, `Lam` =
  `ArithmeticFunction.vonMangoldt` (`VonMangoldtGlobal.Lam_eq_vonMangoldt`), `Rls (seq 1 N)` =
  `∑ n ∈ Icc 1 N`, `msum N = ∑ n ∈ Icc 1 N, Λ n / n`.
  * `moebius_mul_gArith`: in `ArithmeticFunction ℝ`,
    `μ * 2(log − ζ) = 2(Λ − 1)` — `mu_conv_g` is its value at `n`, i.e. the linear
    combination of `moebius_mul_log_eq_vonMangoldt` and `coe_moebius_mul_coe_zeta`
    (`gArith n = gfun n` for `n ≥ 1`).
  * `Wsum_eval_arith`: `Σ_{d≤N} μ(d)/d · Σ_{m≤N/d} (2 log m − 2)/m = 2 Σ_{n≤N} Λ(n)/n − 2`,
    `MobiusMertens.conv_swap_arith` applied to `gArith`.

  FINDINGS. All true as stated; nothing vacuous. `mu_conv_g` holds for every `n` (at `n = 0`
  both sides are `0`): `mu_conv_g'`. `Wsum_eval` needs `N ≥ 1` (at `N = 0` the left side is
  `0`, the right `−2`). `Wsum_bound`'s constant is not sharp: the proof's one-sided Mertens
  bounds `−1 ≤ msum N − log N ≤ Kup` give `−4 ≤ Σ − 2 log N ≤ 2Kup − 2`, so
  `|Σ − 2 log N| ≤ 4 log 2 + 2 = 2Kup − 2` (`Wsum_bound_sharp`). Rocq "Axiom-clean"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MobiusMertens
import TDLean.Spectral.MertensVonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds

namespace TDLean.Spectral.WsumEval

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open TDLean.Spectral.RealMobius (Rls Rls_divisors)
open TDLean.Spectral.VonMangoldtGlobal (divisors Lam)
open TDLean.Spectral.DirichletConv (mu mu_eq_moebius)
open TDLean.Spectral.SelbergSum (Rls_seq)
open TDLean.Spectral.MobiusMertens (Ginv Ginv_eq conv_swap_arith)
open TDLean.Spectral.MertensVonMangoldt (msum msum_eq mertens_lam_two_sided)
open TDLean.Spectral.ChebyshevBound (Kup)

/-- ORACLE: spectral-theory/WsumEval.v : gfun. `g(m) = 2 log m − 2`. -/
noncomputable def gfun (m : ℕ) : ℝ := 2 * Real.log m - 2

/-- `mu_conv_g` for every `n`. -/
theorem mu_conv_g' (n : ℕ) :
    Rls (divisors n) (fun d => (mu d : ℝ) * gfun (n / d))
      = 2 * Lam n - 2 * (if n = 1 then 1 else 0) := by
  have h1 := MuLog.Lam_eq_mulog' n
  have h2 := RealMobius.mu_real_sum' n
  rw [Rls_divisors] at h1 h2 ⊢
  rw [h1, ← h2, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold gfun; ring

/-- ORACLE: spectral-theory/WsumEval.v : mu_conv_g.
`Σ_{d∣n} μ(d)(2 log(n/d) − 2) = 2Λ(n) − 2[n = 1]`. -/
theorem mu_conv_g (n : ℕ) (_hn : 1 ≤ n) :
    Rls (divisors n) (fun d => (mu d : ℝ) * gfun (n / d))
      = 2 * Lam n - 2 * (if n = 1 then 1 else 0) :=
  mu_conv_g' n

/-! ## mathlib: the convolution in `ArithmeticFunction ℝ` -/

/-- `g` as an arithmetic function: `2·(log − ζ)` (so `gArith 0 = 0`; `2 = 1 + 1` is twice the
Dirichlet unit, so `2 * F = F + F`). -/
noncomputable def gArith : ArithmeticFunction ℝ :=
  2 * (ArithmeticFunction.log - (ζ : ArithmeticFunction ℝ))

theorem sub_apply' (F G : ArithmeticFunction ℝ) (n : ℕ) : (F - G) n = F n - G n := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

theorem two_mul_apply (F : ArithmeticFunction ℝ) (n : ℕ) : (2 * F) n = 2 * F n := by
  rw [two_mul, add_apply, two_mul]

theorem gArith_apply (m : ℕ) (hm : 1 ≤ m) : gArith m = gfun m := by
  rw [gArith, two_mul_apply, sub_apply', log_apply, natCoe_apply, zeta_apply,
    if_neg (by omega), gfun]
  push_cast; ring

/-- `μ ∗ g = 2(Λ − [· = 1])` in `ArithmeticFunction ℝ`. -/
theorem moebius_mul_gArith :
    (μ : ArithmeticFunction ℝ) * gArith = 2 * (Λ - 1) := by
  rw [gArith, mul_left_comm, mul_sub, moebius_mul_log_eq_vonMangoldt, coe_moebius_mul_coe_zeta]

/-- mathlib form of `Wsum_eval`. -/
theorem Wsum_eval_arith (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Icc 1 N, (μ d : ℝ) / d * ∑ m ∈ Icc 1 (N / d), (2 * Real.log m - 2) / (m : ℝ)
      = 2 * ∑ n ∈ Icc 1 N, Λ n / n - 2 := by
  have h := conv_swap_arith gArith N
  have hl : ∀ d ∈ Icc 1 N, (μ d : ℝ) / d * ∑ m ∈ Icc 1 (N / d), gArith m / (m : ℝ)
      = (μ d : ℝ) / d * ∑ m ∈ Icc 1 (N / d), (2 * Real.log m - 2) / (m : ℝ) := by
    intro d _
    congr 1
    refine sum_congr rfl fun m hm => ?_
    rw [gArith_apply m (mem_Icc.1 hm).1, gfun]
  rw [sum_congr rfl hl, moebius_mul_gArith] at h
  rw [h]
  have hr : ∀ n ∈ Icc 1 N, (2 * (Λ - 1)) n / (n : ℝ)
      = 2 * (Λ n / n) - 2 * (if n = 1 then 1 else 0) := by
    intro n _
    rw [two_mul_apply, sub_apply', one_apply]
    split_ifs with h
    · subst h; simp
    · ring
  rw [sum_congr rfl hr, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_ite_eq' (Icc 1 N) 1]
  simp [mem_Icc, hN]

/-- ORACLE: spectral-theory/WsumEval.v : Wsum_eval.
`Σ_{d≤N} (μ(d)/d)·W(⌊N/d⌋) = 2·msum N − 2` for `N ≥ 1`. -/
theorem Wsum_eval (N : ℕ) (hN : 1 ≤ N) :
    Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d * Ginv gfun (N / d)) = 2 * msum N - 2 := by
  simp only [Rls_seq, Ginv_eq, mu_eq_moebius, msum_eq, gfun]
  exact Wsum_eval_arith N hN

/-- The two one-sided bounds behind `Wsum_bound`. -/
theorem Wsum_two_sided (N : ℕ) (hN : 1 ≤ N) :
    -4 ≤ Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d * Ginv gfun (N / d))
          - 2 * Real.log N ∧
      Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d * Ginv gfun (N / d))
          - 2 * Real.log N ≤ 2 * Kup - 2 := by
  rw [Wsum_eval N hN]
  obtain ⟨h1, h2⟩ := mertens_lam_two_sided N hN
  constructor <;> linarith

/-- ORACLE: spectral-theory/WsumEval.v : Wsum_bound.
`|Σ_{d≤N} (μ(d)/d)·W(⌊N/d⌋) − 2 log N| ≤ 2·Kup + 2`, i.e. `= 2 log N + O(1)`. -/
theorem Wsum_bound (N : ℕ) (hN : 1 ≤ N) :
    |Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d * Ginv gfun (N / d))
        - 2 * Real.log N| ≤ 2 * Kup + 2 := by
  obtain ⟨h1, h2⟩ := Wsum_two_sided N hN
  have hK : 1 ≤ Kup := by unfold Kup; linarith [Real.log_two_gt_d9]
  rw [abs_le]; constructor <;> linarith

/-- Sharper constant: `|Σ_{d≤N} (μ(d)/d)·W(⌊N/d⌋) − 2 log N| ≤ 4 log 2 + 2`. -/
theorem Wsum_bound_sharp (N : ℕ) (hN : 1 ≤ N) :
    |Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d * Ginv gfun (N / d))
        - 2 * Real.log N| ≤ 4 * Real.log 2 + 2 := by
  obtain ⟨h1, h2⟩ := Wsum_two_sided N hN
  have hl := Real.log_two_gt_d9
  unfold Kup at h2
  rw [abs_le]; constructor <;> linarith

end TDLean.Spectral.WsumEval
