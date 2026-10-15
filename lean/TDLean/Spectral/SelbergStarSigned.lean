/-
  TDLean.Spectral.SelbergStarSigned

  ORACLE: spectral-theory/SelbergStarSigned.v

  WHAT THE ROCQ FILE PROVES (its single result, ported with the same statement). With
  `Vsig n = (ψ(n) − n)/n` (`SelbergAverageSigned.Vsig`), `Λ₂ = Λ·log + Λ∗Λ`
  (`SelbergSymmetry.Lam2`), `msum N = Σ_{d≤N} Λ(d)/d` and
  `Cs = 88 + 3 Kup + 1 + (Kup − 1) Kup` (`SelbergSignedConc.Cs`):
  * **`star_signed`** (the signed log² Selberg identity): for `N ≥ 1`,
    `|Vsig N log² N − Σ_{n≤N} (Λ₂(n)/n) Vsig⌊N/n⌋ + 2 Σ_{n≤N} (Λ(n) log n/n) Vsig⌊N/n⌋|
       ≤ (Cs + (Kup − 1) log 2) msum N + Cs log N`.
  Proof as in Rocq: `selberg_average_signed` at `N` (times `log N`) and at every `⌊N/d⌋`
  (summed against `Λ(d)/d`), the reindexing `SelbergIterate.selberg2_reindex_mathlib`, and the
  log-gap `StarInequality.log_floor_diff`.

  BEYOND ROCQ.
  * `star_signed_sum`: over `Finset.Icc 1 N` (mathlib's `Λ`).
  * `star_signed_log`: the `O(log N)` made explicit with Mertens (`msum N ≤ log N + Kup`).
  * `signed_weight_eq`: the header's weight identity `Λ₂ − 2Λ·log = Λ∗Λ − Λ·log`
    (mathlib's Dirichlet convolution of `ArithmeticFunction`s).
  * `signed_deg2_tendsto`: with the repository's PNT (`Vsig → 0`),
    `(Σ (Λ₂(n)/n) Vsig⌊N/n⌋ − 2 Σ (Λ(n) log n/n) Vsig⌊N/n⌋) / log² N → 0`.

  FINDINGS. True and unconditional (Chebyshev/Mertens strength, no PNT); the only hypothesis
  `N ≥ 1` is harmless. It is a single identity-with-error; the file draws no conclusion about
  `Vsig` from it. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.RealMobius
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.SelbergEndgame
import TDLean.Spectral.SelbergAverage
import TDLean.Spectral.SelbergAverageSigned
import TDLean.Spectral.SelbergSignedExtremes
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.SelbergSymmetry
import TDLean.Spectral.SelbergIterate
import TDLean.Spectral.StarInequality
import TDLean.Spectral.SelbergSignedConc
import TDLean.Spectral.LnLimits

namespace TDLean.Spectral.SelbergStarSigned

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.SelbergSum (Rls_seq)
open TDLean.Spectral.SelbergSymmetry (Lam2)
open TDLean.Spectral.MertensVonMangoldt (msum msum_eq)
open TDLean.Spectral.SelbergAverageSigned (Vsig Kup_sub_one_nonneg)
open TDLean.Spectral.SelbergSignedConc (Cs)

theorem Cs_nonneg : 0 ≤ Cs := by
  have := Kup_sub_one_nonneg
  unfold Cs; nlinarith

theorem abs_Vsig_le (n : ℕ) : |Vsig n| ≤ Kup - 1 := by
  rw [← SelbergAverage.Vrem_eq_abs_Vsig]; exact SelbergAverage.Vrem_bound_all n

/-- `star_signed` over `Finset.Icc 1 N`. -/
theorem star_signed_sum (N : ℕ) (HN : 1 ≤ N) :
    |Vsig N * (Real.log N * Real.log N)
        - ∑ n ∈ Icc 1 N, Lam2 n / n * Vsig (N / n)
        + 2 * ∑ n ∈ Icc 1 N, Λ n * Real.log n / n * Vsig (N / n)|
      ≤ (Cs + (Kup - 1) * Real.log 2) * msum N + Cs * Real.log N := by
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK1 := Kup_sub_one_nonneg
  have hln0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  set S1 := ∑ d ∈ Icc 1 N, Λ d / d * Vsig (N / d)
  set D2 := ∑ n ∈ Icc 1 N, Lam2 n / n * Vsig (N / n)
  set Dlog := ∑ n ∈ Icc 1 N, Λ n * Real.log n / n * Vsig (N / n)
  set E1 := ∑ d ∈ Icc 1 N, Λ d / d * Vsig (N / d) *
    (Real.log (N / d : ℕ) - (Real.log N - Real.log d))
  set A := ∑ d ∈ Icc 1 N, Λ d / d * (Vsig (N / d) * Real.log (N / d : ℕ))
  -- log-gap expansion
  have HLGT : A = Real.log N * S1 - Dlog + E1 := by
    simp only [A, S1, Dlog, E1, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => by ring
  -- |E1| ≤ (Kup − 1) log 2 · msum N
  have HE1 : |E1| ≤ (Kup - 1) * Real.log 2 * msum N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [msum_eq, mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [mem_Icc] at hd
    have hgap := StarInequality.log_floor_diff N d hd.1 hd.2
    have hV := abs_Vsig_le (N / d)
    have hLd := StarInequality.lam_div_nonneg d
    rw [abs_mul, abs_mul, abs_of_nonneg hLd]
    have : |Vsig (N / d)| * |Real.log (N / d : ℕ) - (Real.log N - Real.log d)|
        ≤ (Kup - 1) * Real.log 2 := mul_le_mul hV hgap (abs_nonneg _) hK1
    have := mul_le_mul_of_nonneg_left this hLd
    linarith
  -- the iterate: |A + (D2 − Dlog)| ≤ Cs · msum N
  have Hreindex : ∑ d ∈ Icc 1 N, Λ d / d * ∑ e ∈ Icc 1 (N / d), Λ e / e * Vsig (N / (d * e))
      = D2 - Dlog := by
    rw [SelbergIterate.selberg2_reindex_mathlib N Vsig, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [SelbergIterate.lamlam_eq_Lam2_sub]; ring
  have Hiter : |A + (D2 - Dlog)| ≤ Cs * msum N := by
    rw [← Hreindex, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [msum_eq, mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [mem_Icc] at hd
    have hLd := StarInequality.lam_div_nonneg d
    have hs := SelbergAverageSigned.selberg_average_signed (N / d)
      (StarInequality.one_le_div N d hd.1 hd.2)
    simp only [Nat.div_div_eq_div_mul] at hs
    rw [← mul_add, abs_mul, abs_of_nonneg hLd, mul_comm Cs]
    exact mul_le_mul_of_nonneg_left (by simpa [Cs] using hs) hLd
  -- selberg_average_signed at N, times log N
  have Hsel2 : |Vsig N * (Real.log N * Real.log N) + Real.log N * S1| ≤ Cs * Real.log N := by
    have hs := SelbergAverageSigned.selberg_average_signed N HN
    have e : Vsig N * (Real.log N * Real.log N) + Real.log N * S1
        = Real.log N * (Vsig N * Real.log N + S1) := by ring
    rw [e, abs_mul, abs_of_nonneg hln0, mul_comm Cs]
    exact mul_le_mul_of_nonneg_left (by simpa [Cs] using hs) hln0
  rw [HLGT] at Hiter
  have h1 := abs_le.1 HE1
  have h2 := abs_le.1 Hiter
  have h3 := abs_le.1 Hsel2
  rw [abs_le]; constructor <;> nlinarith

/-- ORACLE: spectral-theory/SelbergStarSigned.v : star_signed.
For `N ≥ 1`: `|Vsig N log² N − Σ_{n≤N} (Λ₂(n)/n) Vsig⌊N/n⌋ + 2 Σ_{n≤N} (Λ(n) log n/n)
Vsig⌊N/n⌋| ≤ (Cs + (Kup − 1) log 2) msum N + Cs log N`. -/
theorem star_signed (N : ℕ) (HN : 1 ≤ N) :
    |Vsig N * (Real.log N * Real.log N)
        - Rls (List.range' 1 N) (fun n => Lam2 n / n * Vsig (N / n))
        + 2 * Rls (List.range' 1 N) (fun n => Λ n * Real.log n / n * Vsig (N / n))|
      ≤ (Cs + (Kup - 1) * Real.log 2) * msum N + Cs * Real.log N := by
  simp only [Rls_seq]; exact star_signed_sum N HN

/-- `star_signed` with the `O(log N)` explicit (Mertens: `msum N ≤ log N + Kup`). -/
theorem star_signed_log (N : ℕ) (HN : 1 ≤ N) :
    |Vsig N * Real.log N ^ 2
        - ∑ n ∈ Icc 1 N, Lam2 n / n * Vsig (N / n)
        + 2 * ∑ n ∈ Icc 1 N, Λ n * Real.log n / n * Vsig (N / n)|
      ≤ (2 * Cs + (Kup - 1) * Real.log 2) * Real.log N
        + (Cs + (Kup - 1) * Real.log 2) * Kup := by
  have h := star_signed_sum N HN
  have hms := (abs_le.1 (MertensVonMangoldt.mertens_lam' N)).2
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK1 := Kup_sub_one_nonneg
  have hC : 0 ≤ Cs + (Kup - 1) * Real.log 2 := by have := Cs_nonneg; positivity
  have := mul_le_mul_of_nonneg_left (show msum N ≤ Real.log N + Kup by linarith) hC
  rw [sq]; nlinarith

/-- The header's weight identity: `Λ₂ − 2 Λ·log = Λ∗Λ − Λ·log` (Dirichlet convolution). -/
theorem signed_weight_eq (n : ℕ) :
    Lam2 n - 2 * (Λ n * Real.log n)
      = ((Λ : ArithmeticFunction ℝ) * Λ) n - Λ n * Real.log n := by
  rw [SelbergIterate.lamlam_eq_Lam2_sub]; ring

/-- With the repository's PNT (`Vsig → 0`): the signed degree-2 sum is `o(log² N)`,
`(Σ (Λ₂(n)/n) Vsig⌊N/n⌋ − 2 Σ (Λ(n) log n/n) Vsig⌊N/n⌋) / log² N → 0`. -/
theorem signed_deg2_tendsto :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, Lam2 n / n * Vsig (N / n)
        - 2 * ∑ n ∈ Icc 1 N, Λ n * Real.log n / n * Vsig (N / n)) / Real.log N ^ 2)
      atTop (𝓝 0) := by
  have hL := LnLimits.cv_infty_ln
  have hinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) := hL.inv_tendsto_atTop
  set a := 2 * Cs + (Kup - 1) * Real.log 2
  set b := (Cs + (Kup - 1) * Real.log 2) * Kup
  have herr : Tendsto (fun N : ℕ => a * (Real.log N)⁻¹ + b * ((Real.log N)⁻¹) ^ 2)
      atTop (𝓝 0) := by
    simpa using (hinv.const_mul a).add ((hinv.pow 2).const_mul b)
  have hV := SelbergSignedExtremes.Vsig_tendsto_zero
  have hdiff : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, Lam2 n / n * Vsig (N / n)
        - 2 * ∑ n ∈ Icc 1 N, Λ n * Real.log n / n * Vsig (N / n)) / Real.log N ^ 2
        - Vsig N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [eventually_ge_atTop 1, hL.eventually_gt_atTop 0] with N hN hpos
    have hb := star_signed_log N hN
    have hsq : 0 < Real.log N ^ 2 := by positivity
    rw [Real.norm_eq_abs]
    have e : (∑ n ∈ Icc 1 N, Lam2 n / n * Vsig (N / n)
        - 2 * ∑ n ∈ Icc 1 N, Λ n * Real.log n / n * Vsig (N / n)) / Real.log N ^ 2 - Vsig N
        = -(Vsig N * Real.log N ^ 2 - ∑ n ∈ Icc 1 N, Lam2 n / n * Vsig (N / n)
          + 2 * ∑ n ∈ Icc 1 N, Λ n * Real.log n / n * Vsig (N / n)) / Real.log N ^ 2 := by
      field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos hsq, div_le_iff₀ hsq]
    calc _ ≤ a * Real.log N + b := hb
      _ = _ := by field_simp
  simpa using hdiff.add hV

end TDLean.Spectral.SelbergStarSigned
