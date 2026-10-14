/-
  TDLean.Spectral.SumLogSqRatio

  ORACLE: spectral-theory/SumLogSqRatio.v

  WHAT IS PROVED. All three Rocq results: the identity
  `Σ_{d≤N} (log N − log d)² = N log² N − 2 log N · Tlog N + Slog2 N` (`sumlogsq_ratio_eq`),
  `log² N ≤ 4N` (`lnsq_le_4N`) and `Σ_{d≤N} (log N − log d)² ≤ 6N` (`sumlogsq_ratio_bound`,
  from `StirlingSharp.Tlog_sharp` and `SumLogSq.Slog2_bracket`).

  BEYOND ROCQ. The header claims the sum is `2N + O(log² N)`; the bound `6N` is all Rocq
  proves. Here the two-sided bracket
  `2N − 2 − 2 log N − 2 log² N ≤ Σ ≤ 2N − 2 − 2 log N + log² N` (`sumlogsq_ratio_sharp`),
  hence `Σ / N → 2` (`sumlogsq_ratio_tendsto`, via mathlib's
  `Real.tendsto_pow_log_div_mul_add_atTop`). The summand is `log² (N/d)`
  (`sumlogsq_ratio_eq_log_div`).

  FINDINGS. All true as stated, none vacuous. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SumLogSq
import TDLean.Spectral.StirlingSharp
import TDLean.Spectral.ChebyshevPrime

namespace TDLean.Spectral.SumLogSqRatio

open Finset Filter Topology
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.SelbergSum (Slog2 Slog2_eq Rls_seq)
open TDLean.Spectral.Chebyshev (Tlog)
open TDLean.Spectral.SumLogSq (Alsq Slog2_bracket)
open TDLean.Spectral.StirlingSharp (Tlog_sharp)

/-- ORACLE: spectral-theory/SumLogSqRatio.v : sumlogsq_ratio_eq. -/
theorem sumlogsq_ratio_eq (N : ℕ) :
    Rls (List.range' 1 N) (fun d => (Real.log N - Real.log d) ^ 2)
      = N * Real.log N ^ 2 - 2 * Real.log N * Tlog N + Slog2 N := by
  rw [Rls_seq, Slog2_eq, Tlog]
  have h : ∀ d : ℕ, (Real.log N - Real.log d) ^ 2
      = Real.log N ^ 2 - 2 * Real.log N * Real.log d + Real.log d ^ 2 := fun d => by ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, sum_const, ← mul_sum, Nat.card_Icc,
    nsmul_eq_mul]
  push_cast; ring

/-- ORACLE: spectral-theory/SumLogSqRatio.v : lnsq_le_4N. -/
theorem lnsq_le_4N (N : ℕ) (hN : 1 ≤ N) : Real.log N * Real.log N ≤ 4 * N := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hls := ChebyshevPrime.ln_le_2sqrt N (by linarith)
  have hln0 : 0 ≤ Real.log N := Real.log_nonneg h1
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg (N : ℝ)]

/-- The two-sided bracket: `Σ_{d≤N} (log N − log d)² = 2N + O(log² N)`. -/
theorem sumlogsq_ratio_sharp (N : ℕ) (hN : 1 ≤ N) :
    2 * N - 2 - 2 * Real.log N - 2 * Real.log N ^ 2
        ≤ Rls (List.range' 1 N) (fun d => (Real.log N - Real.log d) ^ 2) ∧
      Rls (List.range' 1 N) (fun d => (Real.log N - Real.log d) ^ 2)
        ≤ 2 * N - 2 - 2 * Real.log N + Real.log N ^ 2 := by
  rw [sumlogsq_ratio_eq]
  obtain ⟨Tlo, Thi⟩ := Tlog_sharp N hN
  obtain ⟨Slo, Shi⟩ := Slog2_bracket N hN
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have a := mul_le_mul_of_nonneg_left Tlo hL
  have b := mul_le_mul_of_nonneg_left Thi hL
  unfold Alsq at Slo Shi
  constructor <;> nlinarith

/-- ORACLE: spectral-theory/SumLogSqRatio.v : sumlogsq_ratio_bound. -/
theorem sumlogsq_ratio_bound (N : ℕ) (hN : 1 ≤ N) :
    Rls (List.range' 1 N) (fun d => (Real.log N - Real.log d) ^ 2) ≤ 6 * N := by
  have h := (sumlogsq_ratio_sharp N hN).2
  have h4 := lnsq_le_4N N hN
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  nlinarith

/-- The summand is `log² (N/d)`. -/
theorem sumlogsq_ratio_eq_log_div (N : ℕ) :
    Rls (List.range' 1 N) (fun d => (Real.log N - Real.log d) ^ 2)
      = ∑ d ∈ Icc 1 N, Real.log ((N : ℝ) / d) ^ 2 := by
  rw [Rls_seq]
  refine sum_congr rfl fun d hd => ?_
  have hd1 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.1 hd).1
  have hN1 : (0 : ℝ) < N := by exact_mod_cast (mem_Icc.1 hd).1.trans (mem_Icc.1 hd).2
  rw [Real.log_div hN1.ne' hd1.ne']

/-- **`Σ_{d≤N} log² (N/d) / N → 2`**. -/
theorem sumlogsq_ratio_tendsto :
    Tendsto (fun N : ℕ => Rls (List.range' 1 N)
      (fun d => (Real.log N - Real.log d) ^ 2) / N) atTop (𝓝 2) := by
  have hl1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hl2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Function.comp_def, one_mul, add_zero, pow_one] at hl1 hl2 hinv
  have hlo : Tendsto (fun N : ℕ => 2 - 2 * (N : ℝ)⁻¹ - 2 * (Real.log N / N)
      - 2 * (Real.log N ^ 2 / N)) atTop (𝓝 2) := by
    simpa using (((tendsto_const_nhds.sub (hinv.const_mul 2)).sub (hl1.const_mul 2)).sub
      (hl2.const_mul 2))
  have hhi : Tendsto (fun N : ℕ => 2 - 2 * (N : ℝ)⁻¹ - 2 * (Real.log N / N)
      + Real.log N ^ 2 / N) atTop (𝓝 2) := by
    simpa using (((tendsto_const_nhds.sub (hinv.const_mul 2)).sub (hl1.const_mul 2)).add hl2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
  filter_upwards [eventually_ge_atTop 1] with N hN <;>
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  · rw [le_div_iff₀ hN0]
    have := (sumlogsq_ratio_sharp N hN).1
    have e : (2 - 2 * (N : ℝ)⁻¹ - 2 * (Real.log N / N) - 2 * (Real.log N ^ 2 / N)) * N
        = 2 * N - 2 - 2 * Real.log N - 2 * Real.log N ^ 2 := by field_simp
    linarith
  · rw [div_le_iff₀ hN0]
    have := (sumlogsq_ratio_sharp N hN).2
    have e : (2 - 2 * (N : ℝ)⁻¹ - 2 * (Real.log N / N) + Real.log N ^ 2 / N) * N
        = 2 * N - 2 - 2 * Real.log N + Real.log N ^ 2 := by field_simp
    linarith

end TDLean.Spectral.SumLogSqRatio
