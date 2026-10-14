/-
  TDLean.Spectral.SelbergMainTerm

  ORACLE: spectral-theory/SelbergMainTerm.v

  WHAT IS PROVED. All 5 Rocq results. With `Λ₂ = Lam2`, `Slog2 y = Σ_{m≤y} log² m`,
  `Q(t) = log² t − 2 log t` (`EulerMaclaurin.Qfun`), `Alsq` (`SumLogSq`) and
  `P'(N) = Σ_{d≤N} μ(d)/d · Q(⌊N/d⌋)` (`PartB.Pprime`):
  * `sumlog_ratio_le`: `Σ_{d≤N} (log N − log d) ≤ N` (`N ≥ 1`, from `Tlog_sharp`);
  * `Alsq_eq`: `Alsq y = y·Q(y) + 2y`;
  * `X_bound`: for `1 ≤ d ≤ N`, `y = ⌊N/d⌋`, `L = log N − log d`:
    `|Slog2 y − (N/d)·Q(y) − 2y| ≤ 2 + 2L² + 2L`;
  * `A_estimate`: `|Σ_{n≤N} Λ₂(n) − N·P'(N) − 2| ≤ 16N`;
  * `lam2_sum_bound`: `|Σ_{n≤N} Λ₂(n) − 2N log N| ≤ (88 + 2·Kup)·N`, `Kup = 2 log 2 + 2`.

  MATHLIB IDENTIFICATIONS. `Λ₂ = Λ.pmul log + Λ * Λ` (`SelbergSymmetry.Lam2_eq_arith`):
  `lam2_sum_bound_arith` states the headline for
  `∑ n ∈ Icc 1 N, (pmul Λ log + Λ * Λ) n` in `ArithmeticFunction ℝ`.

  BEYOND ROCQ. `lam2_sum_bound_sharp`: constant `54 + 4 log 2` (from
  `PartB.Pprime_bound_sharp`). `selberg_summatory_rocq_route`: Selberg's summatory formula
  `SelbergRForm.SelbergSummatory` along Rocq's route (a second proof, independent of
  `SumLogSq.selberg_symmetry_formula`), with the explicit constant `88 + 2·Kup`.

  FINDINGS. All true as stated, none vacuous; the constants are not sharp (above). The
  header's "Alsq(INR y) = INR y*Qfun(INR y) + 2 INR y" is `Alsq_eq`, valid for every real `y`.
  Nothing about ζ or the PNT is proved here. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletConv
import TDLean.Spectral.RealMobius
import TDLean.Spectral.SelbergSymmetry
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.StirlingSharp
import TDLean.Spectral.SumLogSq
import TDLean.Spectral.SumLogSqRatio
import TDLean.Spectral.SelbergSum
import TDLean.Spectral.EulerMaclaurin
import TDLean.Spectral.MobiusBound
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.PartB
import TDLean.Spectral.SelbergRForm

namespace TDLean.Spectral.SelbergMainTerm

open Finset ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.DirichletConv (mu)
open TDLean.Spectral.SelbergSymmetry (Lam2)
open TDLean.Spectral.SelbergSum (Slog2 Rls_seq selberg_sum_eq mu_hyperbola)
open TDLean.Spectral.EulerMaclaurin (Qfun)
open TDLean.Spectral.SumLogSq (Alsq Slog2_bracket)
open TDLean.Spectral.Chebyshev (Tlog)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.PartB (Pprime)

/-- ORACLE: spectral-theory/SelbergMainTerm.v : sumlog_ratio_le.
`Σ_{d≤N} (log N − log d) ≤ N` for `N ≥ 1`. -/
theorem sumlog_ratio_le (N : ℕ) (hN : 1 ≤ N) :
    Rls (List.range' 1 N) (fun d => Real.log N - Real.log d) ≤ N := by
  rw [Rls_seq, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul,
    show N + 1 - 1 = N by omega, ← Tlog]
  have := (StirlingSharp.Tlog_sharp N hN).1
  linarith

/-- ORACLE: spectral-theory/SelbergMainTerm.v : Alsq_eq. `Alsq y = y·Q(y) + 2y`. -/
theorem Alsq_eq (y : ℝ) : Alsq y = y * Qfun y + 2 * y := by
  unfold Alsq Qfun; ring

/-- ORACLE: spectral-theory/SelbergMainTerm.v : X_bound. The per-term error:
`|Slog2 ⌊N/d⌋ − (N/d)·Q(⌊N/d⌋) − 2⌊N/d⌋| ≤ 2 + 2L² + 2L`, `L = log N − log d`. -/
theorem X_bound (N d : ℕ) (hd : 1 ≤ d) (hdN : d ≤ N) :
    |Slog2 (N / d) - (N : ℝ) / d * Qfun ((N / d : ℕ) : ℝ) - 2 * ((N / d : ℕ) : ℝ)|
      ≤ 2 + 2 * ((Real.log N - Real.log d) * (Real.log N - Real.log d))
        + 2 * (Real.log N - Real.log d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hy : 1 ≤ N / d := (Nat.one_le_div_iff (by omega)).2 hdN
  set y := N / d with hydef
  set L := Real.log N - Real.log d with hL
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hL0 : 0 ≤ L := by
    have : Real.log d ≤ Real.log N := Real.log_le_log hdR (by exact_mod_cast hdN)
    linarith
  obtain ⟨hf0, hf1⟩ := MertensVonMangoldt.frac_bounds N d hd
  have hlny : Real.log y ≤ L := by
    have hle : (y : ℝ) ≤ N / d := by linarith
    calc Real.log y ≤ Real.log ((N : ℝ) / d) := Real.log_le_log (by linarith) hle
      _ = L := by rw [Real.log_div hNR.ne' hdR.ne']
  have hln0 : 0 ≤ Real.log y := Real.log_nonneg hyR
  have hlnsq : Real.log y * Real.log y ≤ L * L := mul_le_mul hlny hlny hln0 hL0
  obtain ⟨Slo, Shi⟩ := Slog2_bracket y hy
  have HX : Slog2 y - (N : ℝ) / d * Qfun y - 2 * y
      = (Slog2 y - Alsq y) - ((N : ℝ) / d - y) * Qfun y := by rw [Alsq_eq]; ring
  rw [HX]
  have hQ : |Qfun y| ≤ L * L + 2 * L := by
    unfold Qfun; rw [abs_le]; constructor <;> nlinarith
  have hS : |Slog2 y - Alsq y| ≤ 2 + L * L := by rw [abs_le]; constructor <;> linarith
  have hfr : |(N : ℝ) / d - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hprod : |((N : ℝ) / d - y) * Qfun y| ≤ L * L + 2 * L := by
    rw [abs_mul]
    calc |(N : ℝ) / d - y| * |Qfun y| ≤ 1 * |Qfun y| :=
          mul_le_mul_of_nonneg_right hfr (abs_nonneg _)
      _ ≤ L * L + 2 * L := by rw [one_mul]; exact hQ
  calc |(Slog2 y - Alsq y) - ((N : ℝ) / d - y) * Qfun y|
      ≤ |Slog2 y - Alsq y| + |((N : ℝ) / d - y) * Qfun y| := abs_sub _ _
    _ ≤ _ := by linarith

/-- ORACLE: spectral-theory/SelbergMainTerm.v : A_estimate.
`|Σ_{n≤N} Λ₂(n) − N·P'(N) − 2| ≤ 16N` for `N ≥ 1`. -/
theorem A_estimate (N : ℕ) (hN : 1 ≤ N) :
    |Rls (List.range' 1 N) Lam2 - N * Pprime N - 2| ≤ 16 * N := by
  have hmu := mu_hyperbola N hN
  rw [selberg_sum_eq, Pprime] at *
  rw [Rls_seq] at hmu ⊢
  rw [Rls_seq, mul_sum]
  have hcomb : ∑ d ∈ Icc 1 N, (mu d : ℝ) * Slog2 (N / d)
      - ∑ d ∈ Icc 1 N, (N : ℝ) * ((mu d : ℝ) / d * Qfun ((N / d : ℕ) : ℝ)) - 2
      = ∑ d ∈ Icc 1 N, (mu d : ℝ) * (Slog2 (N / d) - (N : ℝ) / d * Qfun ((N / d : ℕ) : ℝ)
          - 2 * ((N / d : ℕ) : ℝ)) := by
    have h2 : (2 : ℝ) = ∑ d ∈ Icc 1 N, 2 * ((mu d : ℝ) * ((N / d : ℕ) : ℝ)) := by
      rw [← mul_sum, hmu, mul_one]
    conv_lhs => rw [h2]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    ring
  rw [hcomb]
  have hterm : ∀ d ∈ Icc 1 N,
      |(mu d : ℝ) * (Slog2 (N / d) - (N : ℝ) / d * Qfun ((N / d : ℕ) : ℝ)
          - 2 * ((N / d : ℕ) : ℝ))|
        ≤ 2 + 2 * (Real.log N - Real.log d) ^ 2 + 2 * (Real.log N - Real.log d) := by
    intro d hd
    rw [mem_Icc] at hd
    have hmu1 : |(mu d : ℝ)| ≤ 1 := by
      obtain ⟨a, b⟩ := MobiusBound.mu_abs_le_1 d hd.1
      rw [abs_le]; constructor <;> exact_mod_cast (by omega)
    rw [abs_mul, sq]
    calc |(mu d : ℝ)| * |Slog2 (N / d) - (N : ℝ) / d * Qfun ((N / d : ℕ) : ℝ)
          - 2 * ((N / d : ℕ) : ℝ)|
        ≤ 1 * |Slog2 (N / d) - (N : ℝ) / d * Qfun ((N / d : ℕ) : ℝ)
          - 2 * ((N / d : ℕ) : ℝ)| := mul_le_mul_of_nonneg_right hmu1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact X_bound N d hd.1 hd.2
  have hsq := SumLogSqRatio.sumlogsq_ratio_bound N hN
  have hlin := sumlog_ratio_le N hN
  rw [Rls_seq] at hsq hlin
  calc _ ≤ ∑ d ∈ Icc 1 N, |(mu d : ℝ) * (Slog2 (N / d) - (N : ℝ) / d *
          Qfun ((N / d : ℕ) : ℝ) - 2 * ((N / d : ℕ) : ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 N,
          (2 + 2 * (Real.log N - Real.log d) ^ 2 + 2 * (Real.log N - Real.log d)) :=
        sum_le_sum hterm
    _ = 2 * N + 2 * ∑ d ∈ Icc 1 N, (Real.log N - Real.log d) ^ 2
          + 2 * ∑ d ∈ Icc 1 N, (Real.log N - Real.log d) := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul,
          ← mul_sum, ← mul_sum, show N + 1 - 1 = N by omega]; ring
    _ ≤ 16 * N := by linarith

theorem lam2_sum_bound_aux (N : ℕ) (hN : 1 ≤ N) (c : ℝ)
    (hP : |Pprime N - 2 * Real.log N| ≤ c) :
    |Rls (List.range' 1 N) Lam2 - 2 * N * Real.log N| ≤ (18 + c) * N := by
  have hA := abs_le.1 (A_estimate N hN)
  have hP' := abs_le.1 hP
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hE : Rls (List.range' 1 N) Lam2 - 2 * N * Real.log N
      = (Rls (List.range' 1 N) Lam2 - N * Pprime N - 2)
        + N * (Pprime N - 2 * Real.log N) + 2 := by ring
  rw [hE, abs_le]; constructor <;> nlinarith

/-- ORACLE: spectral-theory/SelbergMainTerm.v : lam2_sum_bound.
`|Σ_{n≤N} Λ₂(n) − 2N log N| ≤ (88 + 2·Kup)·N` for `N ≥ 1`. -/
theorem lam2_sum_bound (N : ℕ) (hN : 1 ≤ N) :
    |Rls (List.range' 1 N) Lam2 - 2 * N * Real.log N| ≤ (88 + 2 * Kup) * N := by
  have := lam2_sum_bound_aux N hN _ (PartB.Pprime_bound N hN)
  rwa [show 18 + (68 + (2 * Kup + 2)) = 88 + 2 * Kup by ring] at this

/-- Beyond Rocq: the constant `54 + 4 log 2` (from `PartB.Pprime_bound_sharp`). -/
theorem lam2_sum_bound_sharp (N : ℕ) (hN : 1 ≤ N) :
    |Rls (List.range' 1 N) Lam2 - 2 * N * Real.log N| ≤ (54 + 4 * Real.log 2) * N := by
  have := lam2_sum_bound_aux N hN _ (PartB.Pprime_bound_sharp N hN)
  rwa [show 18 + (36 + 4 * Real.log 2) = 54 + 4 * Real.log 2 by ring] at this

/-- The headline in mathlib's terms: `Σ_{n≤N} (Λ log + Λ * Λ)(n) = 2N log N + O(N)`. -/
theorem lam2_sum_bound_arith (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, (pmul (Λ : ArithmeticFunction ℝ) log + (Λ : ArithmeticFunction ℝ) * Λ) n
      - 2 * N * Real.log N| ≤ (88 + 2 * Kup) * N := by
  have h := lam2_sum_bound N hN
  rw [Rls_seq] at h
  simpa only [SelbergSymmetry.Lam2_eq_arith] using h

/-- Beyond Rocq: Selberg's summatory formula (`SelbergRForm.SelbergSummatory`) along Rocq's
route, with the constant `88 + 2·Kup`. -/
theorem selberg_summatory_rocq_route : SelbergRForm.SelbergSummatory := by
  refine ⟨88 + 2 * Kup, fun N hN => ?_⟩
  have h := lam2_sum_bound N hN
  rwa [Rls_seq, SelbergRForm.sum_Lam2_eq] at h

end TDLean.Spectral.SelbergMainTerm
