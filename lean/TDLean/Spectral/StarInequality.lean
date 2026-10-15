/-
  TDLean.Spectral.StarInequality

  ORACLE: spectral-theory/StarInequality.v

  WHAT IS PROVED. All 7 Rocq results. With `Vrem n = |ψ(n) − n|/n` (`SelbergAverage.Vrem`),
  `Λ₂ = Λ·log + Λ∗Λ` (`SelbergSymmetry.Lam2`), `msum N = Σ_{d≤N} Λ(d)/d` and
  `C = 88 + 3 Kup + 1` (the constant of `SelbergAverage.selberg_average`):
  * `msum_Rls`, `Rls_minus'`, `Rls_scal_r`: list-sum bookkeeping;
  * `selberg_iterate_bound`: `selberg_average` applied at every `⌊N/d⌋` and summed;
  * `star_reindex`: the double sum is `Σ_{n≤N} (Λ₂(n)/n) Vrem⌊N/n⌋ − Σ (Λ(n) log n / n)
    Vrem⌊N/n⌋` (`SelbergIterate.selberg2_reindex` and `Λ∗Λ = Λ₂ − Λ·log`);
  * `log_floor_diff`: `|log ⌊N/d⌋ − (log N − log d)| ≤ log 2` for `1 ≤ d ≤ N`;
  * **`star_inequality`** (the log² Selberg inequality): for `N ≥ 1`,
    `Vrem N · log² N ≤ Σ_{n≤N} (Λ₂(n)/n) Vrem⌊N/n⌋ + C log N + C msum N
       + (Kup − 1) log 2 · msum N`.

  BEYOND ROCQ. `star_inequality_sum` (over `Finset.Icc` and mathlib's `Λ`), and
  `star_inequality_log`, the header's "`+ O(log N)`" made explicit with Mertens
  (`MertensVonMangoldt.mertens_lam'`, `msum N ≤ log N + Kup`):
  `Vrem N log² N ≤ Σ (Λ₂(n)/n) Vrem⌊N/n⌋ + (2C + (Kup−1) log 2) log N + (C + (Kup−1) log 2) Kup`.

  FINDINGS. All true as stated, none vacuous; the derivation is exactly the header's (no
  degree-2 symmetry formula is used, only `selberg_average` and the reindexing). The file
  stops at (star): nothing about `limsup Vrem` or the PNT is derived from it.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergAverage
import TDLean.Spectral.SelbergIterate
import TDLean.Spectral.MertensVonMangoldt

namespace TDLean.Spectral.StarInequality

open Finset ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls Rls_cons)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.SelbergSum (Rls_seq)
open TDLean.Spectral.SelbergSymmetry (Lam2)
open TDLean.Spectral.MertensVonMangoldt (msum msum_eq)
open TDLean.Spectral.SelbergAverage (Vrem Vrem_nonneg Vrem_bound_all selberg_average_sum)

/-- ORACLE: spectral-theory/StarInequality.v : msum_Rls. -/
theorem msum_Rls (m : ℕ) : msum m = Rls (List.range' 1 m) (fun d => Λ d / d) := by
  rw [Rls_seq, msum_eq]

/-- ORACLE: spectral-theory/StarInequality.v : Rls_minus'. -/
theorem Rls_minus' (l : List ℕ) (f g : ℕ → ℝ) :
    Rls l (fun x => f x - g x) = Rls l f - Rls l g :=
  SelbergAverageSigned.Rls_minus' l f g

/-- ORACLE: spectral-theory/StarInequality.v : Rls_scal_r. -/
theorem Rls_scal_r (l : List ℕ) (g : ℕ → ℝ) (c : ℝ) :
    Rls l (fun x => g x * c) = Rls l g * c := by
  simp [Rls, List.sum_map_mul_right]

theorem one_le_div (N d : ℕ) (hd : 1 ≤ d) (hdN : d ≤ N) : 1 ≤ N / d :=
  (Nat.one_le_div_iff (by omega)).2 hdN

theorem lam_div_nonneg (d : ℕ) : 0 ≤ Λ d / d := div_nonneg vonMangoldt_nonneg d.cast_nonneg

/-- `selberg_iterate_bound` over `Finset` sums. -/
theorem selberg_iterate_bound_sum (N : ℕ) :
    ∑ d ∈ Icc 1 N, Λ d / d * (Vrem (N / d) * Real.log (N / d : ℕ))
      ≤ ∑ d ∈ Icc 1 N, Λ d / d * ∑ e ∈ Icc 1 (N / d), Λ e / e * Vrem (N / (d * e))
        + (88 + 3 * Kup + 1) * msum N := by
  rw [msum_eq, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  rw [mem_Icc] at hd
  have h := selberg_average_sum (N / d) (one_le_div N d hd.1 hd.2)
  simp only [Nat.div_div_eq_div_mul] at h
  have := mul_le_mul_of_nonneg_left h (lam_div_nonneg d)
  linarith

/-- ORACLE: spectral-theory/StarInequality.v : selberg_iterate_bound. -/
theorem selberg_iterate_bound (N : ℕ) (_hN : 1 ≤ N) :
    Rls (List.range' 1 N) (fun d => Λ d / d * (Vrem (N / d) * Real.log (N / d : ℕ)))
      ≤ Rls (List.range' 1 N) (fun d => Λ d / d *
          Rls (List.range' 1 (N / d)) (fun e => Λ e / e * Vrem (N / (d * e))))
        + (88 + 3 * Kup + 1) * msum N := by
  simp only [Rls_seq]; exact selberg_iterate_bound_sum N

/-- `star_reindex` over `Finset` sums. -/
theorem star_reindex_sum (N : ℕ) :
    ∑ d ∈ Icc 1 N, Λ d / d * ∑ e ∈ Icc 1 (N / d), Λ e / e * Vrem (N / (d * e))
      = ∑ n ∈ Icc 1 N, Lam2 n / n * Vrem (N / n)
        - ∑ n ∈ Icc 1 N, Λ n * Real.log n / n * Vrem (N / n) := by
  rw [SelbergIterate.selberg2_reindex_mathlib N Vrem, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [SelbergIterate.lamlam_eq_Lam2_sub]; ring

/-- ORACLE: spectral-theory/StarInequality.v : star_reindex. -/
theorem star_reindex (N : ℕ) (_hN : 1 ≤ N) :
    Rls (List.range' 1 N) (fun d => Λ d / d *
        Rls (List.range' 1 (N / d)) (fun e => Λ e / e * Vrem (N / (d * e))))
      = Rls (List.range' 1 N) (fun n => Lam2 n / n * Vrem (N / n))
        - Rls (List.range' 1 N) (fun n => Λ n * Real.log n / n * Vrem (N / n)) := by
  simp only [Rls_seq]; exact star_reindex_sum N

/-- ORACLE: spectral-theory/StarInequality.v : log_floor_diff.
    `|log ⌊N/d⌋ − (log N − log d)| ≤ log 2` for `1 ≤ d ≤ N`. -/
theorem log_floor_diff (N d : ℕ) (Hd1 : 1 ≤ d) (HdN : d ≤ N) :
    |Real.log (N / d : ℕ) - (Real.log N - Real.log d)| ≤ Real.log 2 := by
  set m := N / d with hm
  have hm1 : 1 ≤ m := one_le_div N d Hd1 HdN
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmd : m * d ≤ N := Nat.div_mul_le_self N d
  have hNlt : N < 2 * m * d := by
    have := Nat.div_add_mod N d; have := Nat.mod_lt N (show d > 0 by omega)
    rw [← hm] at *; nlinarith
  have hmdR : (m : ℝ) * d ≤ N := by exact_mod_cast hmd
  have hNltR : (N : ℝ) < 2 * m * d := by exact_mod_cast hNlt
  have hN0 : (0 : ℝ) < N := by linarith [mul_pos hm0 hd0]
  rw [← Real.log_div hN0.ne' hd0.ne']
  have hup : (m : ℝ) ≤ N / d := by rw [le_div_iff₀ hd0]; exact hmdR
  have hlo : (N : ℝ) / d < 2 * m := by rw [div_lt_iff₀ hd0]; exact hNltR
  have h1 : Real.log m ≤ Real.log (N / d) := Real.log_le_log hm0 hup
  have h2 : Real.log (N / d) ≤ Real.log 2 + Real.log m := by
    rw [← Real.log_mul (by norm_num) hm0.ne']
    exact Real.log_le_log (div_pos hN0 hd0) hlo.le
  rw [abs_le]; constructor <;> linarith

/-- `star_inequality` over `Finset` sums and mathlib's `Λ`. -/
theorem star_inequality_sum (N : ℕ) (HN : 1 ≤ N) :
    Vrem N * (Real.log N * Real.log N)
      ≤ ∑ n ∈ Icc 1 N, Lam2 n / n * Vrem (N / n)
        + (88 + 3 * Kup + 1) * Real.log N
        + (88 + 3 * Kup + 1) * msum N
        + (Kup - 1) * Real.log 2 * msum N := by
  set C : ℝ := 88 + 3 * Kup + 1
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK1 := SelbergAverageSigned.Kup_sub_one_nonneg
  have hln0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have HS1 := selberg_average_sum N HN
  have Hiter := selberg_iterate_bound_sum N
  rw [star_reindex_sum N] at Hiter
  set S1 := ∑ d ∈ Icc 1 N, Λ d / d * Vrem (N / d)
  set E1 := ∑ d ∈ Icc 1 N, Λ d / d * Vrem (N / d) *
    (Real.log (N / d : ℕ) - (Real.log N - Real.log d))
  have HLGT : ∑ d ∈ Icc 1 N, Λ d / d * (Vrem (N / d) * Real.log (N / d : ℕ))
      = Real.log N * S1 - ∑ n ∈ Icc 1 N, Λ n * Real.log n / n * Vrem (N / n) + E1 := by
    simp only [S1, E1, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => by ring
  have HE1 : |E1| ≤ (Kup - 1) * Real.log 2 * msum N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [msum_eq, mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [mem_Icc] at hd
    have hgap := log_floor_diff N d hd.1 hd.2
    have hV := Vrem_bound_all (N / d)
    have hV0 := Vrem_nonneg (N / d)
    have hLd := lam_div_nonneg d
    rw [abs_mul, abs_mul, abs_of_nonneg hLd, abs_of_nonneg hV0]
    have : Vrem (N / d) * |Real.log (N / d : ℕ) - (Real.log N - Real.log d)|
        ≤ (Kup - 1) * Real.log 2 := mul_le_mul hV hgap (abs_nonneg _) hK1
    have := mul_le_mul_of_nonneg_left this hLd
    linarith
  have Hmult : Vrem N * (Real.log N * Real.log N) - C * Real.log N ≤ Real.log N * S1 := by
    have := mul_le_mul_of_nonneg_left HS1 hln0; nlinarith
  linarith [neg_abs_le E1]

/-- ORACLE: spectral-theory/StarInequality.v : star_inequality.
    The log² Selberg inequality: `Vrem N log² N ≤ Σ_{n≤N} (Λ₂(n)/n) Vrem⌊N/n⌋
    + C log N + C msum N + (Kup − 1) log 2 · msum N`, `C = 88 + 3 Kup + 1`, `N ≥ 1`. -/
theorem star_inequality (N : ℕ) (HN : 1 ≤ N) :
    Vrem N * (Real.log N * Real.log N)
      ≤ Rls (List.range' 1 N) (fun n => Lam2 n / n * Vrem (N / n))
        + (88 + 3 * Kup + 1) * Real.log N
        + (88 + 3 * Kup + 1) * msum N
        + (Kup - 1) * Real.log 2 * msum N := by
  rw [Rls_seq]; exact star_inequality_sum N HN

/-- The header's "`+ O(log N)`" made explicit with Mertens (`msum N ≤ log N + Kup`). -/
theorem star_inequality_log (N : ℕ) (HN : 1 ≤ N) :
    Vrem N * Real.log N ^ 2
      ≤ ∑ n ∈ Icc 1 N, Lam2 n / n * Vrem (N / n)
        + (2 * (88 + 3 * Kup + 1) + (Kup - 1) * Real.log 2) * Real.log N
        + ((88 + 3 * Kup + 1) + (Kup - 1) * Real.log 2) * Kup := by
  have h := star_inequality_sum N HN
  have hms := (abs_le.1 (MertensVonMangoldt.mertens_lam' N)).2
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK1 := SelbergAverageSigned.Kup_sub_one_nonneg
  have hC : 0 ≤ (88 + 3 * Kup + 1) + (Kup - 1) * Real.log 2 := by
    have : 0 ≤ Kup := by linarith
    positivity
  have := mul_le_mul_of_nonneg_left (show msum N ≤ Real.log N + Kup by linarith) hC
  rw [sq]; nlinarith

end TDLean.Spectral.StarInequality
