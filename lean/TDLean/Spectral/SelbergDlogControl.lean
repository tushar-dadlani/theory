/-
  TDLean.Spectral.SelbergDlogControl

  ORACLE: spectral-theory/SelbergDlogControl.v

  WHAT THE ROCQ FILE PROVES (all 3 results and the definitions `w`, `wnt`, `Dlogf`, same
  statements). With `Vsig n = (ψ(n) − n)/n`, the log-weight `w n = Λ(n) log n / n`, the
  surviving term of `SelbergStarSigned.star_signed` `Dlog N = Σ_{n≤N} w(n) Vsig⌊N/n⌋`, and the
  "not a deep trough" indicator `wnt α δ N n = [Vsig⌊N/n⌋ > −α + δ]`:
  * `w_nonneg`: `0 ≤ w n` for `n ≥ 1`;
  * **`dlog_split_bound`**: `Dlog ≤ (−α+δ) W + (Kup − 1 − (−α+δ)) Wc`, `W = Σ_{n≤N} w n`,
    `Wc = Σ_{n≤N} w n · wnt α δ N n` (all `N, α, δ`; uses `Vsig ≤ Kup − 1`);
  * **`dlog_upper`**: for `0 ≤ α`, `δ ≤ α`, `N ≥ 1`: `Dlog ≤ (−α+δ) log² N / 2
    + (Kup − 1 − (−α+δ)) Wc + (α − δ)(2 Kup log N + 1)` (`SelbergDlogWeight.dlog_total_weight`).

  TRANSCRIPTION. `Lam` is mathlib's `Λ`; `Rls (seq 1 N)` is `Σ_{n ∈ Icc 1 N}` (`Rls_seq`).

  BEYOND ROCQ.
  * `Dlogf_eq`: `Dlogf N = Σ_{n ∈ Icc 1 N} Λ(n) log n / n · Vsig⌊N/n⌋`, the `Dlog` of
    `SelbergStarSigned.star_signed_sum`.
  * `weighted_tail`: if `|V| ≤ B` on `n ≥ 1` and `|V| ≤ ε` on `m ≥ M`, then for `2M ≤ N`,
    `|Σ_{n≤N} w n V⌊N/n⌋| ≤ ε W + B log N (log 2M + 2 Kup)` (Mertens only).
  * `Dlogf_tendsto`: `Dlog N / log² N → 0` (repository's PNT, `Vsig → 0`).
  * `wnt_mass_tendsto`: for `δ < α`, `Wc / log² N → ½`; so `wnt_mass_not_littleo`.

  FINDINGS. The three Rocq results are true and unconditional (Mertens strength), with
  consistent hypotheses. The header's closing plan, "a bound `Wc = o(log² N)` at a peak", is
  FALSE for every `δ < α` (no peak needed): by the repository's PNT, `Wc ~ ½ log² N = W`
  (`wnt_mass_tendsto`), and then `dlog_upper` is no better than `Dlog ≤ (Kup − 1) W`. Only at
  `δ = α` (threshold `0`) is `Wc` a genuine unknown, the log-mass of `{n : Vsig⌊N/n⌋ > 0}`.
  The "two-scale overlap" is not in the file. Axioms: `[propext, Classical.choice, Quot.sound]`.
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
import TDLean.Spectral.SelbergDip
import TDLean.Spectral.MertensTail
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.SmoothingLemma
import TDLean.Spectral.SelbergSignedConc
import TDLean.Spectral.SelbergDlogWeight
import TDLean.Spectral.LnLimits

namespace TDLean.Spectral.SelbergDlogControl

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.SelbergSum (Rls_seq)
open TDLean.Spectral.MertensVonMangoldt (msum msum_eq)
open TDLean.Spectral.SelbergAverageSigned (Vsig Kup_sub_one_nonneg)

/-- ORACLE (definition): spectral-theory/SelbergDlogControl.v : w. `w n = Λ(n) log n / n`. -/
noncomputable def w (n : ℕ) : ℝ := Λ n * Real.log n / n

theorem w_nonneg' (n : ℕ) : 0 ≤ w n :=
  div_nonneg (mul_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)) n.cast_nonneg

/-- ORACLE: spectral-theory/SelbergDlogControl.v : w_nonneg. `0 ≤ w n` for `n ≥ 1`. -/
theorem w_nonneg (n : ℕ) (_Hn : 1 ≤ n) : 0 ≤ w n := w_nonneg' n

/-- ORACLE (definition): spectral-theory/SelbergDlogControl.v : wnt.
`[Vsig⌊N/n⌋ > −α + δ]`: `Vsig⌊N/n⌋` is not a deep trough. -/
noncomputable def wnt (alpha delta : ℝ) (N n : ℕ) : ℝ :=
  if -alpha + delta < Vsig (N / n) then 1 else 0

/-- ORACLE (definition): spectral-theory/SelbergDlogControl.v : Dlogf.
`Dlog N = Σ_{n≤N} w(n) Vsig⌊N/n⌋`. -/
noncomputable def Dlogf (N : ℕ) : ℝ := Rls (List.range' 1 N) (fun n => w n * Vsig (N / n))

/-- `Dlogf` is the `Dlog` term of `SelbergStarSigned.star_signed_sum`. -/
theorem Dlogf_eq (N : ℕ) :
    Dlogf N = ∑ n ∈ Icc 1 N, Λ n * Real.log n / n * Vsig (N / n) := by
  rw [Dlogf, Rls_seq]; rfl

/-! ## 1. the sign split -/

/-- ORACLE: spectral-theory/SelbergDlogControl.v : dlog_split_bound.
`Dlog N ≤ (−α+δ) Σ_{n≤N} w n + (Kup − 1 − (−α+δ)) Σ_{n≤N} w n · wnt α δ N n`. -/
theorem dlog_split_bound (N : ℕ) (alpha delta : ℝ) :
    Dlogf N
      ≤ (-alpha + delta) * Rls (List.range' 1 N) w
        + (Kup - 1 - (-alpha + delta))
          * Rls (List.range' 1 N) (fun n => w n * wnt alpha delta N n) := by
  unfold Dlogf
  rw [← SelbergDip.Rls_lin]
  refine MobiusOverD.Rls_le _ _ _ fun n hn => ?_
  rw [List.mem_range'_1] at hn
  have hq1 : 1 ≤ N / n := (Nat.one_le_div_iff (by omega)).2 (by omega)
  have hw := w_nonneg' n
  unfold wnt
  split_ifs with h
  · have hub := SelbergSignedConc.Vsig_ub (N / n) hq1
    nlinarith [mul_le_mul_of_nonneg_left hub hw]
  · push_neg at h
    nlinarith [mul_le_mul_of_nonneg_left h hw]

/-! ## 2. the upper bound with the sharp total mass -/

/-- ORACLE: spectral-theory/SelbergDlogControl.v : dlog_upper.
For `0 ≤ α`, `δ ≤ α`, `N ≥ 1`: `Dlog N ≤ (−α+δ) log² N / 2 + (Kup − 1 − (−α+δ)) Wc
+ (α − δ)(2 Kup log N + 1)`, `Wc = Σ_{n≤N} w n · wnt α δ N n`. -/
theorem dlog_upper (N : ℕ) (alpha delta : ℝ) (_Ha : 0 ≤ alpha) (Hda : delta ≤ alpha)
    (HN : 1 ≤ N) :
    Dlogf N
      ≤ (-alpha + delta) * (Real.log N * Real.log N) / 2
        + (Kup - 1 - (-alpha + delta))
          * Rls (List.range' 1 N) (fun n => w n * wnt alpha delta N n)
        + (alpha - delta) * (2 * Kup * Real.log N + 1) := by
  have Hsplit := dlog_split_bound N alpha delta
  have Htot := abs_le.1 (SelbergDlogWeight.dlog_total_weight N HN)
  have HW : Rls (List.range' 1 N) (fun n => Λ n * Real.log n / n) = Rls (List.range' 1 N) w :=
    rfl
  rw [HW] at Htot
  have Hc : -alpha + delta ≤ 0 := by linarith
  have := mul_le_mul_of_nonpos_left (show Real.log N * Real.log N / 2
    - (2 * Kup * Real.log N + 1) ≤ Rls (List.range' 1 N) w by linarith) Hc
  nlinarith

/-! ## Beyond Rocq: tails, and what the PNT says about `Dlog` and `Wc` -/

theorem sum_split (f : ℕ → ℝ) {q N : ℕ} (hqN : q ≤ N) :
    ∑ d ∈ Icc 1 N, f d = ∑ d ∈ Icc 1 q, f d + ∑ d ∈ Ioc q N, f d := by
  have e : ∀ n : ℕ, Icc 1 n = Ioc 0 n := fun n =>
    Finset.ext fun x => by simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e N, e q]
  exact (Finset.sum_Ioc_consecutive f (Nat.zero_le q) hqN).symm

/-- A `w`-weighted average of `V⌊N/n⌋` sees `V` only on `[M, ∞)`, up to
`B log N (log 2M + 2 Kup)` (Mertens' theorem; no PNT). -/
theorem weighted_tail (V : ℕ → ℝ) (B eps : ℝ) (M N : ℕ) (hM : 1 ≤ M) (hN : 2 * M ≤ N)
    (hB : ∀ n, 1 ≤ n → |V n| ≤ B) (heps : ∀ m, M ≤ m → |V m| ≤ eps) :
    |∑ n ∈ Icc 1 N, w n * V (N / n)|
      ≤ eps * ∑ n ∈ Icc 1 N, w n
        + B * (Real.log N * (Real.log (2 * M) + 2 * Kup)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1 le_rfl)
  have heps0 : 0 ≤ eps := (abs_nonneg _).trans (heps M le_rfl)
  set q := N / M with hq
  have hqN : q ≤ N := Nat.div_le_self N M
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_split _ hqN]
  have hbulk : ∑ n ∈ Icc 1 q, |w n * V (N / n)| ≤ eps * ∑ n ∈ Icc 1 N, w n := by
    calc ∑ n ∈ Icc 1 q, |w n * V (N / n)| ≤ ∑ n ∈ Icc 1 q, eps * w n := by
          refine sum_le_sum fun n hn => ?_
          rw [mem_Icc] at hn
          have hMn : M ≤ N / n := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            have := (Nat.le_div_iff_mul_le (by omega)).1 hn.2
            linarith [mul_comm n M]
          rw [abs_mul, abs_of_nonneg (w_nonneg' n), mul_comm eps]
          exact mul_le_mul_of_nonneg_left (heps _ hMn) (w_nonneg' n)
      _ = eps * ∑ n ∈ Icc 1 q, w n := by rw [mul_sum]
      _ ≤ eps * ∑ n ∈ Icc 1 N, w n := by
          refine mul_le_mul_of_nonneg_left ?_ heps0
          exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hqN)
            fun n _ _ => w_nonneg' n
  have htail : ∑ n ∈ Ioc q N, |w n * V (N / n)|
      ≤ B * (Real.log N * (Real.log (2 * M) + 2 * Kup)) := by
    have hmsum : ∑ n ∈ Ioc q N, Λ n / (n : ℝ) = msum N - msum q := by
      rw [msum_eq, msum_eq, sum_split (fun d => Λ d / (d : ℝ)) hqN]; ring
    have hmt := MertensTail.mertens_tail' q N
    have htl := SelbergDip.tail_ln N M hM hN
    calc ∑ n ∈ Ioc q N, |w n * V (N / n)|
        ≤ ∑ n ∈ Ioc q N, B * Real.log N * (Λ n / n) := by
          refine sum_le_sum fun n hn => ?_
          rw [mem_Ioc] at hn
          have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn.1
          have hn1 : 1 ≤ N / n := (Nat.one_le_div_iff hn0).2 hn.2
          have hlogn : Real.log n ≤ Real.log N :=
            Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hn.2)
          have hwn : w n ≤ Real.log N * (Λ n / n) := by
            unfold w
            rw [mul_div_assoc', mul_comm (Real.log N), mul_div_right_comm, mul_div_right_comm]
            exact mul_le_mul_of_nonneg_left hlogn
              (div_nonneg vonMangoldt_nonneg n.cast_nonneg)
          rw [abs_mul, abs_of_nonneg (w_nonneg' n)]
          calc w n * |V (N / n)| ≤ (Real.log N * (Λ n / n)) * B :=
                mul_le_mul hwn (hB _ hn1) (abs_nonneg _)
                  (mul_nonneg hlogN (div_nonneg vonMangoldt_nonneg n.cast_nonneg))
            _ = _ := by ring
      _ = B * Real.log N * (msum N - msum q) := by rw [← mul_sum, hmsum]
      _ ≤ B * Real.log N * (Real.log (2 * M) + 2 * Kup) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB0 hlogN)
          linarith
      _ = _ := by ring
  linarith

/-- If for every `ε > 0`, eventually `|f N| ≤ ε log² N + a log N + b`, then `f / log² → 0`. -/
theorem div_logsq_tendsto_zero (f : ℕ → ℝ)
    (h : ∀ eps > 0, ∃ a b : ℝ, ∀ᶠ N in atTop,
      |f N| ≤ eps * Real.log N ^ 2 + a * Real.log N + b) :
    Tendsto (fun N => f N / Real.log N ^ 2) atTop (𝓝 0) := by
  have hL := LnLimits.cv_infty_ln
  have hinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) := hL.inv_tendsto_atTop
  rw [Metric.tendsto_nhds]
  intro eps heps
  obtain ⟨a, b, hab⟩ := h (eps / 2) (by positivity)
  have ht : Tendsto (fun N : ℕ => a * (Real.log N)⁻¹ + b * ((Real.log N)⁻¹) ^ 2)
      atTop (𝓝 0) := by
    simpa using (hinv.const_mul a).add ((hinv.pow 2).const_mul b)
  filter_upwards [hab, ht.eventually (gt_mem_nhds (half_pos heps)),
    hL.eventually_gt_atTop 0] with N hN ht hpos
  have hsq : 0 < Real.log N ^ 2 := by positivity
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hsq]
  have e : (eps / 2 * Real.log N ^ 2 + a * Real.log N + b) / Real.log N ^ 2
      = eps / 2 + (a * (Real.log N)⁻¹ + b * ((Real.log N)⁻¹) ^ 2) := by
    field_simp; ring
  calc |f N| / Real.log N ^ 2
      ≤ (eps / 2 * Real.log N ^ 2 + a * Real.log N + b) / Real.log N ^ 2 :=
        div_le_div_of_nonneg_right hN hsq.le
    _ < eps := by rw [e]; linarith

theorem W_le (N : ℕ) (HN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, w n ≤ Real.log N ^ 2 / 2 + 2 * Kup * Real.log N + 1 := by
  have h := abs_le.1 (SelbergDlogWeight.dlog_total_weight_sum N HN)
  have : ∑ n ∈ Icc 1 N, w n = ∑ n ∈ Icc 1 N, Λ n * Real.log n / n := rfl
  linarith

/-- With the repository's PNT (`Vsig → 0`): `Dlog N / log² N → 0`. -/
theorem Dlogf_tendsto : Tendsto (fun N => Dlogf N / Real.log N ^ 2) atTop (𝓝 0) := by
  refine div_logsq_tendsto_zero _ fun eps heps => ?_
  have hV := SelbergSignedExtremes.Vsig_tendsto_zero
  obtain ⟨M0, hM0⟩ := eventually_atTop.1
    ((tendsto_zero_iff_abs_tendsto_zero _).1 hV |>.eventually (ge_mem_nhds heps))
  set M := max M0 1
  have hK1 := Kup_sub_one_nonneg
  refine ⟨2 * Kup * eps + (Kup - 1) * (Real.log (2 * M) + 2 * Kup), eps, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * M)] with N hN
  have hM1 : 1 ≤ M := le_max_right _ _
  have hb := weighted_tail Vsig (Kup - 1) eps M N hM1 hN
    (fun n _ => by rw [← SelbergAverage.Vrem_eq_abs_Vsig]; exact SelbergAverage.Vrem_bound_all n)
    (fun m hm => hM0 m ((le_max_left _ _).trans hm))
  have hW := W_le N (by omega)
  have hsq : 0 ≤ Real.log N ^ 2 := sq_nonneg _
  rw [Dlogf_eq]
  have : ∑ n ∈ Icc 1 N, Λ n * Real.log n / n * Vsig (N / n)
      = ∑ n ∈ Icc 1 N, w n * Vsig (N / n) := rfl
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hW heps.le]

/-- For `δ < α`, the trough mass `W − Wc` is `O(log N)` (repository's PNT). -/
theorem trough_mass_bound (alpha delta : ℝ) (h : delta < alpha) :
    ∃ c : ℝ, ∀ᶠ N in atTop,
      |∑ n ∈ Icc 1 N, w n - ∑ n ∈ Icc 1 N, w n * wnt alpha delta N n| ≤ c * Real.log N := by
  have hV := SelbergSignedExtremes.Vsig_tendsto_zero
  obtain ⟨M0, hM0⟩ := eventually_atTop.1
    (hV.eventually (lt_mem_nhds (show -alpha + delta < 0 by linarith)))
  set M := max M0 1
  have hM1 : 1 ≤ M := le_max_right _ _
  set g : ℕ → ℝ := fun m => 1 - (if -alpha + delta < Vsig m then 1 else 0)
  refine ⟨Real.log (2 * M) + 2 * Kup, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * M)] with N hN
  have hb := weighted_tail g 1 0 M N hM1 hN
    (fun n _ => by simp only [g]; split_ifs <;> norm_num)
    (fun m hm => by simp only [g]; rw [if_pos (hM0 m ((le_max_left _ _).trans hm))]; norm_num)
  have e : ∑ n ∈ Icc 1 N, w n - ∑ n ∈ Icc 1 N, w n * wnt alpha delta N n
      = ∑ n ∈ Icc 1 N, w n * g (N / n) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun n _ => by simp only [g, wnt]; ring
  rw [e]; linarith

/-- For `δ < α` (repository's PNT): the not-trough mass `Wc` is asymptotically all of
`W`, `Wc / log² N → ½`. -/
theorem wnt_mass_tendsto (alpha delta : ℝ) (h : delta < alpha) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, w n * wnt alpha delta N n) / Real.log N ^ 2)
      atTop (𝓝 (1 / 2)) := by
  obtain ⟨c, hc⟩ := trough_mass_bound alpha delta h
  have hdiff := div_logsq_tendsto_zero
    (fun N => ∑ n ∈ Icc 1 N, w n - ∑ n ∈ Icc 1 N, w n * wnt alpha delta N n)
    fun eps heps => ⟨c, 0, by
      filter_upwards [hc] with N hN
      nlinarith [mul_nonneg heps.le (sq_nonneg (Real.log N))]⟩
  have hW : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, w n) / Real.log N ^ 2) atTop
      (𝓝 (1 / 2)) := SelbergDlogWeight.dlog_ratio_tendsto
  have := hW.sub hdiff
  simp only [sub_zero] at this
  refine this.congr fun N => ?_
  ring

/-- The header's input "`Wc = o(log² N)`" is false for every `δ < α`. -/
theorem wnt_mass_not_littleo (alpha delta : ℝ) (h : delta < alpha) :
    ¬ Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, w n * wnt alpha delta N n) / Real.log N ^ 2)
      atTop (𝓝 0) := fun h0 =>
  absurd (tendsto_nhds_unique (wnt_mass_tendsto alpha delta h) h0) (by norm_num)

end TDLean.Spectral.SelbergDlogControl
