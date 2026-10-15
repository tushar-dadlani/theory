/-
  TDLean.Spectral.SelbergCollapse

  ORACLE: spectral-theory/SelbergCollapse.v

  WHAT IS PROVED. The one Rocq result and the definition `avg_below`. With
  `Vrem n = |ψ(n) − n|/n` (`SelbergAverage.Vrem`), `avg_below L` says: for some `ρ > 0`, `C₀`,
  eventually `Σ_{d≤N} (Λ(d)/d) Vrem ⌊N/d⌋ ≤ (L − ρ) log N + C₀`.
  **`selberg_collapse`**: `is_limsup Vrem L → avg_below L → L = 0` — proved, as in Rocq, from
  the averaged Selberg inequality `SelbergAverage.selberg_average` and `log N → ∞`.

  FINDINGS. `selberg_collapse` is VACUOUS: its two hypotheses are contradictory.
  * `collapse_hyps_inconsistent`: `is_limsup Vrem L → avg_below L → False`, elementarily (no
    PNT). The Rocq proof itself derives `False`: from `Vrem k > L − ρ/2` infinitely often and
    `Vrem k log k ≤ (L − ρ) log k + C` it gets `(ρ/2) log k < C`; the case `L > 0` it splits
    on is never used. (Also `not_avg_below_of_nonpos`: `avg_below L` fails for `L ≤ 0`, since
    the sum is `≥ 0`.)
  * So the header's plan — "PNT modulo the single lemma `avg_below (limsup Vrem)`" — cannot
    work: `avg_below (limsup Vrem)` is refuted by the file's own content
    (`not_avg_below_of_limsup`).
  * With the PNT (`SelbergAverage.Vrem_tendsto_zero`, Newman's route): the weighted average is
    `o(log N)` (`weighted_avg_le`: `≤ ε (log N + Kup) + (Kup − 1) M Kup`), hence
    `avg_below_iff_pos`: `avg_below L ↔ 0 < L`, and `limsup Vrem = 0`
    (`Vrem_is_limsup_zero`), which is the conclusion `L = 0` without `avg_below`
    (`limsup_eq_zero`).
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergAverage
import TDLean.Spectral.SelbergSignedExtremes
import TDLean.Spectral.LnLimits
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.ChebyshevPrime

namespace TDLean.Spectral.SelbergCollapse

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.ChebyshevBound (Kup psi_upper)
open TDLean.Spectral.SelbergAverage (Vrem Vrem_nonneg Vrem_bound_all selberg_average
  Vrem_tendsto_zero)
open TDLean.Spectral.LimSup (is_limsup is_limsup_nonneg is_limsup_unique)

/-- ORACLE (definition): spectral-theory/SelbergCollapse.v : avg_below. The `Λ(d)/d`-weighted
    average of `Vrem ⌊N/d⌋` stays a fixed `ρ > 0` below `L` (times `log N`, up to `C₀`). -/
def avg_below (L : ℝ) : Prop :=
  ∃ rho C0 : ℝ, 0 < rho ∧ ∃ K : ℕ, ∀ N, K ≤ N →
    Rls (List.range' 1 N) (fun d => Λ d / d * Vrem (N / d)) ≤ (L - rho) * Real.log N + C0

/-- The hypotheses of `selberg_collapse` are contradictory (elementary; no PNT): the Rocq
    proof derives `False` without using `L > 0`. -/
theorem collapse_hyps_inconsistent (L : ℝ) (Hlim : is_limsup Vrem L) (Havgb : avg_below L) :
    False := by
  obtain ⟨rho, C0, Hrho, K, Havg⟩ := Havgb
  set C : ℝ := 88 + 3 * Kup + 1
  obtain ⟨N1, HN1⟩ := eventually_atTop.1
    (LnLimits.cv_infty_ln.eventually_gt_atTop (4 * (|C0 + C| + 1) / rho))
  obtain ⟨k, Hk, Hgt⟩ := Hlim.2 (rho / 2) (by linarith) (max (max K N1) 1)
  have hkK : K ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) Hk
  have hkN1 : N1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) Hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) Hk
  have Hlnk := HN1 k hkN1
  have Hlnpos : 0 < Real.log k := lt_of_le_of_lt (by positivity) Hlnk
  have HSA := selberg_average k hk1
  have HAV := Havg k hkK
  have HA : (L - rho / 2) * Real.log k < Vrem k * Real.log k :=
    mul_lt_mul_of_pos_right Hgt Hlnpos
  have HC : rho / 2 * Real.log k < C0 + C := by
    simp only [C] at *; nlinarith
  have HD : 4 * (|C0 + C| + 1) < rho * Real.log k := by
    rw [div_lt_iff₀ Hrho] at Hlnk; linarith
  linarith [le_abs_self (C0 + C), abs_nonneg (C0 + C)]

/-- ORACLE: spectral-theory/SelbergCollapse.v : selberg_collapse.
    Vacuously true: the hypotheses are contradictory (`collapse_hyps_inconsistent`). -/
theorem selberg_collapse (L : ℝ) (Hlim : is_limsup Vrem L) (Havgb : avg_below L) : L = 0 :=
  (collapse_hyps_inconsistent L Hlim Havgb).elim

/-- `avg_below L` fails for `L ≤ 0`: the weighted sum is nonnegative. -/
theorem not_avg_below_of_nonpos (L : ℝ) (hL : L ≤ 0) : ¬ avg_below L := by
  rintro ⟨rho, C0, Hrho, K, Havg⟩
  obtain ⟨N1, HN1⟩ := eventually_atTop.1
    (LnLimits.cv_infty_ln.eventually_gt_atTop ((|C0| + 1) / rho))
  have H := Havg (max K N1) (le_max_left _ _)
  have Hln := HN1 (max K N1) (le_max_right _ _)
  have hS : 0 ≤ Rls (List.range' 1 (max K N1))
      (fun d => Λ d / d * Vrem (max K N1 / d)) := by
    rw [SelbergSum.Rls_seq]
    exact sum_nonneg fun d _ =>
      mul_nonneg (div_nonneg vonMangoldt_nonneg d.cast_nonneg) (Vrem_nonneg _)
  have hlnpos : 0 < Real.log (max K N1 : ℕ) := lt_of_le_of_lt (by positivity) Hln
  rw [div_lt_iff₀ Hrho] at Hln
  nlinarith [le_abs_self C0]

/-- The Rocq plan's missing lemma `avg_below (limsup Vrem)` is false (elementary). -/
theorem not_avg_below_of_limsup (L : ℝ) (Hlim : is_limsup Vrem L) : ¬ avg_below L :=
  collapse_hyps_inconsistent L Hlim

/-! ## Beyond Rocq: with the PNT -/

/-- The weighted average is `o(log N)` (PNT): for `ε > 0` there is `M` with
    `Σ_{d≤N} (Λ(d)/d) Vrem ⌊N/d⌋ ≤ ε (log N + Kup) + (Kup − 1) M Kup` for all `N`. -/
theorem weighted_avg_le (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ N : ℕ,
    ∑ d ∈ Icc 1 N, Λ d / d * Vrem (N / d)
      ≤ ε * (Real.log N + Kup) + (Kup - 1) * M * Kup := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Vrem_tendsto_zero.eventually (gt_mem_nhds hε))
  refine ⟨M, fun N => ?_⟩
  have hK1 := SelbergAverageSigned.Kup_sub_one_nonneg
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Icc_eq_empty_of_lt one_pos, sum_empty]
    have : 0 ≤ Kup := by linarith
    simp only [Nat.cast_zero, Real.log_zero, zero_add]; positivity
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ d ∈ Icc 1 N, Λ d / d * Vrem (N / d)
      ≤ ε * (Λ d / d) + (Kup - 1) * M / N * Λ d := by
    intro d hd
    rw [mem_Icc] at hd
    have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hL := vonMangoldt_nonneg (n := d)
    have hLd : 0 ≤ Λ d / d := div_nonneg hL hdR.le
    by_cases hq : M ≤ N / d
    · have := (hM _ hq).le
      have : 0 ≤ (Kup - 1) * M / N * Λ d := by positivity
      nlinarith
    · push_neg at hq
      have hlt : N < M * d := (Nat.div_lt_iff_lt_mul (by omega)).1 hq
      have hltR : (N : ℝ) < M * d := by exact_mod_cast hlt
      have h1 : Λ d / d ≤ M / N * Λ d := by
        rw [div_le_iff₀ hdR, div_mul_eq_mul_div, mul_comm, ← mul_div_assoc, le_div_iff₀ hNR]
        nlinarith
      have hV := Vrem_bound_all (N / d)
      have hV0 := Vrem_nonneg (N / d)
      calc Λ d / d * Vrem (N / d) ≤ Λ d / d * (Kup - 1) := mul_le_mul_of_nonneg_left hV hLd
        _ ≤ M / N * Λ d * (Kup - 1) := mul_le_mul_of_nonneg_right h1 hK1
        _ ≤ ε * (Λ d / d) + (Kup - 1) * M / N * Λ d := by
          have : 0 ≤ ε * (Λ d / d) := by positivity
          have e : M / N * Λ d * (Kup - 1) = (Kup - 1) * M / N * Λ d := by ring
          linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← MertensVonMangoldt.msum_eq]
  have hms := (abs_le.1 (MertensVonMangoldt.mertens_lam' N)).2
  have hpsi : ∑ d ∈ Icc 1 N, Λ d ≤ N * Kup := psi_upper N
  have h2 : (Kup - 1) * M / N * ∑ d ∈ Icc 1 N, Λ d ≤ (Kup - 1) * M * Kup := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hNR]
    have : 0 ≤ (Kup - 1) * M := by positivity
    nlinarith
  nlinarith

/-- With the PNT, `avg_below L` holds exactly when `L > 0`. -/
theorem avg_below_iff_pos (L : ℝ) : avg_below L ↔ 0 < L := by
  constructor
  · intro h; by_contra hL; exact not_avg_below_of_nonpos L (not_lt.1 hL) h
  · intro hL
    obtain ⟨M, hM⟩ := weighted_avg_le (L / 2) (by linarith)
    refine ⟨L / 2, L / 2 * Kup + (Kup - 1) * M * Kup, by linarith, 0, fun N _ => ?_⟩
    rw [SelbergSum.Rls_seq]
    have := hM N
    linarith

/-- `limsup Vrem = 0` (PNT). -/
theorem Vrem_is_limsup_zero : is_limsup Vrem 0 :=
  SelbergSignedExtremes.Vrem_is_limsup_zero

/-- The conclusion of `selberg_collapse` without `avg_below` (PNT, Newman's route). -/
theorem limsup_eq_zero (L : ℝ) (Hlim : is_limsup Vrem L) : L = 0 :=
  is_limsup_unique _ _ _ Hlim Vrem_is_limsup_zero

end TDLean.Spectral.SelbergCollapse
