/-
  TDLean.Spectral.MertensTailAnalytic

  ORACLE: spectral-theory/MertensTailAnalytic.v

  WHAT IS PROVED. All 7 Rocq results. The analytic pieces behind bounding the contribution of
  the higher prime powers `p^k`, `k ≥ 2`, to `Σ Λ(n)/n`:
  * `geom_tail_bound`: `Σ_{k=0}^{N} x^k − 1 − x ≤ x²/(1−x)` for `0 ≤ x < 1`;
  * `ln_le_sub1` (`log x ≤ x − 1`), `ln_le_2sqrt` (`log x ≤ 2√x`), for `x > 0`;
  * `inv_m32_tele`: `1/(m√m) ≤ 2(1/√(m−1) − 1/√m)` for `m ≥ 2`;
  * `series_term_bound`: `log m/(m(m−1)) ≤ 8(1/√(m−1) − 1/√m)` for `m ≥ 2`;
  * `Rlsum_telescope` (list telescoping), and `series_sum_bound`:
    `Σ_{m=2}^{K+1} log m/(m(m−1)) ≤ 8` for every `K`.

  TRANSCRIPTION. Rocq `ln` is `Real.log`: every Rocq `ln` here has a positive argument
  (`x > 0`, or `INR m` with `m ≥ 2`), where `CoqReals.ln = Real.log` (`CoqReals.ln_of_pos`).
  `sum_f_R0` is `CoqReals.sum_f_R0` (`= Σ_{i ∈ range (N+1)}`), `INR` the cast `ℕ → ℝ`
  (Rocq's `INR (m-1)` is the cast of the truncated `m - 1 : ℕ`), `Rlsum`, `seq` are
  `PrimePowerReindex.Rlsum`, `List.range'`.

  MATHLIB FORMS AND BEYOND ROCQ.
  * `geom_tail_hasSum`: `Σ_{k≥2} x^k = x²/(1−x)` exactly (`hasSum_geometric_of_lt_one`);
    per prime, `Σ_{k≥2} log p/p^k = log p/(p(p−1))` (`log_div_pow_tail_hasSum`).
  * `series_summable`, `series_tsum_le`: `Σ_{m≥2} log m/(m(m−1))` converges, sum `≤ 8`.
  * `higher_prime_power_tail_le`: `Σ_{p ≤ N prime} Σ_{k=2}^{K+1} log p/p^k ≤ 8` for all `N, K`
    — the bound the Rocq header says these pieces are for (Rocq's `HigherPPTailBounded` lives
    in `MertensPrime.v`, not in this file). The tail is `Σ_{n ≤ ·, n = p^k, k ≥ 2} Λ(n)/n`.

  CONSTANTS. Exactly what is proved: the constant `8`, uniform in `K` (and `N`). It is far
  from sharp: `Σ_{m≥2} log m/(m(m−1)) ≈ 1.2577` and `Σ_p log p/(p(p−1)) ≈ 0.7554` (numerical
  values, NOT proved here). The factor `8 = 4 · 2` comes from `log m ≤ 2√m` (lossy by a factor
  `≈ 2√m/log m`) and `m − 1 ≥ m/2`.

  FINDINGS. All true as stated, none vacuous. `geom_tail_bound` holds also at `N = 0` (left
  side `−x`). Rocq: classical Reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimePowerReindex
import TDLean.Spectral.CoqReals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TDLean.Spectral.MertensTailAnalytic

open Finset
open TDLean.Spectral.CoqReals (sum_f_R0 sum_f_R0_eq)
open TDLean.Spectral.PrimePowerReindex (Rlsum Rlsum_cons Rlsum_map_le)

/-! ## Geometric per-prime bound -/

/-- `Σ_{k≥2} x^k = x²/(1−x)` for `0 ≤ x < 1`. -/
theorem geom_tail_hasSum (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ => x ^ (k + 2)) (x ^ 2 / (1 - x)) := by
  have := (hasSum_geometric_of_lt_one hx0 hx1).mul_left (x ^ 2)
  simpa [pow_add, mul_comm, div_eq_mul_inv] using this

/-- ORACLE: spectral-theory/MertensTailAnalytic.v : geom_tail_bound.
`Σ_{k=0}^{N} x^k − 1 − x ≤ x²/(1−x)` for `0 ≤ x < 1`. -/
theorem geom_tail_bound (x : ℝ) (N : ℕ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    sum_f_R0 (fun k => x ^ k) N - 1 - x ≤ x ^ 2 / (1 - x) := by
  rw [sum_f_R0_eq]
  have h := sum_le_hasSum (range (N + 1)) (fun i _ => pow_nonneg hx0 i)
    (hasSum_geometric_of_lt_one hx0 hx1)
  have e : (1 - x)⁻¹ - 1 - x = x ^ 2 / (1 - x) := by
    field_simp [show 1 - x ≠ 0 by linarith]; ring
  linarith

/-- Per prime: `Σ_{k≥2} log p/p^k = log p/(p(p−1))`. -/
theorem log_div_pow_tail_hasSum (p : ℕ) (hp : 2 ≤ p) :
    HasSum (fun k : ℕ => Real.log p / (p : ℝ) ^ (k + 2))
      (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h := (geom_tail_hasSum (p : ℝ)⁻¹ (by positivity)
    (inv_lt_one_of_one_lt₀ (by linarith))).mul_left (Real.log p)
  convert h using 1
  · ext k; rw [inv_pow, div_eq_mul_inv]
  · field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) ≠ 0 by linarith]

/-! ## `log` bounds -/

/-- ORACLE: spectral-theory/MertensTailAnalytic.v : ln_le_sub1. -/
theorem ln_le_sub1 (x : ℝ) (hx : 0 < x) : Real.log x ≤ x - 1 :=
  Real.log_le_sub_one_of_pos hx

/-- ORACLE: spectral-theory/MertensTailAnalytic.v : ln_le_2sqrt. `log x ≤ 2√x`. -/
theorem ln_le_2sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h := ln_le_sub1 _ hs
  rw [Real.log_sqrt hx.le] at h
  linarith

/-! ## The `√` telescoping inequality -/

/-- ORACLE: spectral-theory/MertensTailAnalytic.v : inv_m32_tele.
`1/(m√m) ≤ 2(1/√(m−1) − 1/√m)` for `m ≥ 2`. -/
theorem inv_m32_tele (m : ℕ) (hm : 2 ≤ m) :
    ((m : ℝ) * Real.sqrt m)⁻¹ ≤ 2 * ((Real.sqrt ((m - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt m)⁻¹) := by
  set a := Real.sqrt ((m - 1 : ℕ) : ℝ)
  set b := Real.sqrt (m : ℝ)
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha0 : 0 < a := Real.sqrt_pos.2 (by rw [hm1]; linarith)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have ha2 : a * a = (m : ℝ) - 1 := by rw [← hm1]; exact Real.mul_self_sqrt (by positivity)
  have hb2 : b * b = (m : ℝ) := Real.mul_self_sqrt (by positivity)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by rw [hm1]; linarith)
  have hfin : a ≤ 2 * (b * b) * (b - a) := by nlinarith
  have key : 2 * (a⁻¹ - b⁻¹) - ((m : ℝ) * b)⁻¹
      = (2 * (b * b) * (b - a) - a) / (a * (b * b * b)) := by
    rw [← hb2]; field_simp
  have : 0 ≤ 2 * (a⁻¹ - b⁻¹) - ((m : ℝ) * b)⁻¹ := by
    rw [key]; exact div_nonneg (by linarith) (by positivity)
  linarith

/-! ## Per-term bound -/

/-- ORACLE: spectral-theory/MertensTailAnalytic.v : series_term_bound.
`log m/(m(m−1)) ≤ 8(1/√(m−1) − 1/√m)` for `m ≥ 2`. -/
theorem series_term_bound (m : ℕ) (hm : 2 ≤ m) :
    Real.log m / ((m : ℝ) * ((m : ℝ) - 1))
      ≤ 8 * ((Real.sqrt ((m - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt m)⁻¹) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set s := Real.sqrt (m : ℝ)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs2 : s * s = (m : ℝ) := Real.mul_self_sqrt (by positivity)
  have hln : Real.log m ≤ 2 * s := ln_le_2sqrt _ (by linarith)
  have htele := inv_m32_tele m hm
  have hden : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have h1 : Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 2 * s / ((m : ℝ) * ((m : ℝ) - 1)) :=
    div_le_div_of_nonneg_right hln hden.le
  have h2 : 2 * s / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 4 * ((m : ℝ) * s)⁻¹ := by
    rw [div_le_iff₀ hden, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ## Telescoping and the series bound -/

/-- ORACLE: spectral-theory/MertensTailAnalytic.v : Rlsum_telescope. -/
theorem Rlsum_telescope (g : ℕ → ℝ) (n a : ℕ) :
    Rlsum ((List.range' a n).map fun m => g m - g (m + 1)) = g a - g (a + n) := by
  induction n generalizing a with
  | zero => simp [Rlsum]
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, Rlsum_cons, ih]
    rw [show a + 1 + n = a + (n + 1) by omega]; ring

/-- ORACLE: spectral-theory/MertensTailAnalytic.v : series_sum_bound.
`Σ_{m=2}^{K+1} log m/(m(m−1)) ≤ 8`. -/
theorem series_sum_bound (K : ℕ) :
    Rlsum ((List.range' 2 K).map fun m : ℕ => Real.log m / ((m : ℝ) * ((m : ℝ) - 1))) ≤ 8 := by
  set g : ℕ → ℝ := fun m => 8 * (Real.sqrt ((m - 1 : ℕ) : ℝ))⁻¹
  refine (Rlsum_map_le _ (fun m => g m - g (m + 1)) _ fun m hm => ?_).trans ?_
  · rw [List.mem_range'_1] at hm
    have := series_term_bound m hm.1
    simp only [g, Nat.add_sub_cancel]
    linarith
  · rw [Rlsum_telescope]
    have : 0 ≤ g (2 + K) := by simp only [g]; positivity
    simp only [g] at this ⊢
    norm_num at this ⊢

/-! ## Beyond Rocq: the convergent series and the prime-power tail -/

/-- The summand `log m/(m(m−1))` (`= 0` at `m = 0, 1`). -/
noncomputable def term (m : ℕ) : ℝ := Real.log m / ((m : ℝ) * ((m : ℝ) - 1))

theorem term_nonneg (m : ℕ) : 0 ≤ term m := by
  unfold term
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact div_nonneg (Real.log_natCast_nonneg m) (by nlinarith)

theorem Rlsum_range'_eq (f : ℕ → ℝ) (a K : ℕ) :
    Rlsum ((List.range' a K).map f) = ∑ i ∈ range K, f (a + i) := by
  induction K generalizing a with
  | zero => simp [Rlsum]
  | succ K ih =>
    rw [List.range'_succ, List.map_cons, Rlsum_cons, ih, Finset.sum_range_succ']
    simp only [add_zero]
    rw [add_comm]; congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [show a + 1 + i = a + (i + 1) by omega]

theorem sum_range_term_le (n : ℕ) : ∑ m ∈ range n, term m ≤ 8 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp [term]
  · obtain ⟨K, rfl⟩ : ∃ K, n = K + 2 := ⟨n - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have := series_sum_bound K
    rw [Rlsum_range'_eq] at this
    have h0 : term 0 = 0 := by simp [term]
    have h1 : term (0 + 1) = 0 := by simp [term]
    rw [h0, h1, add_zero, add_zero]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) this
    simp only [term]
    rw [show i + 1 + 1 = 2 + i by omega]

/-- `Σ_{m≥2} log m/(m(m−1))` converges. -/
theorem series_summable : Summable term :=
  summable_of_sum_range_le term_nonneg sum_range_term_le

/-- `Σ_{m≥2} log m/(m(m−1)) ≤ 8` (numerically `≈ 1.2577`; not proved). -/
theorem series_tsum_le : ∑' m, term m ≤ 8 :=
  Real.tsum_le_of_sum_range_le term_nonneg sum_range_term_le

/-- **The higher-prime-power tail is bounded**:
`Σ_{p ≤ N prime} Σ_{k=2}^{K+1} log p / p^k ≤ 8`, uniformly in `N` and `K`. -/
theorem higher_prime_power_tail_le (N K : ℕ) :
    ∑ p ∈ (range (N + 1)).filter Nat.Prime, ∑ j ∈ range K, Real.log p / (p : ℝ) ^ (j + 2)
      ≤ 8 := by
  calc ∑ p ∈ (range (N + 1)).filter Nat.Prime, ∑ j ∈ range K, Real.log p / (p : ℝ) ^ (j + 2)
      ≤ ∑ p ∈ (range (N + 1)).filter Nat.Prime, term p := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 := (Finset.mem_filter.1 hp).2.two_le
        exact sum_le_hasSum _ (fun j _ => div_nonneg (Real.log_natCast_nonneg p)
          (by positivity)) (log_div_pow_tail_hasSum p hp2)
    _ ≤ ∑ m ∈ range (N + 1), term m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun m _ _ => term_nonneg m
    _ ≤ 8 := sum_range_term_le _

end TDLean.Spectral.MertensTailAnalytic
