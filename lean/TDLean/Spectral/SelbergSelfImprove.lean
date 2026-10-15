/-
  TDLean.Spectral.SelbergSelfImprove

  ORACLE: spectral-theory/SelbergSelfImprove.v

  WHAT THE ROCQ FILE PROVES. With `Vrem n = |ψ(n) − n|/n`, `Λ₂ = Λ·log + Λ∗Λ`
  (`SelbergSymmetry.Lam2`), the dip weight `dipw2 b N = Σ_{n≤N} (Λ₂(n)/n) [Vrem ⌊N/n⌋ ≤ b]`
  and `lambda2_dip L`: some `b < L`, `θ > 0` with `θ log² N ≤ dipw2 b N` eventually:
  * helpers `Rabs_le_inv`, `Rls_ge0`, `Lam2_nonneg`, `Lam2_over_n_nonneg`;
  * `self_improve_of_dip`: `is_limsup Vrem L → 0 < L → lambda2_dip L → False`, by the star
    inequality (`StarInequality.star_inequality`) and `Σ Λ₂/n = log² N + O(log N)`
    (`SmoothingLemma.lam2_over_n_bound`);
  * `pnt_of_lambda2_dip`: `(∀ L, is_limsup Vrem L → 0 < L → lambda2_dip L) → PNT`.
  All 6 Rocq results and the 3 definitions are ported with the same statements.
  `self_improve_of_dip` is proved by Rocq's elementary argument (no PNT), through
  `improved_bound` below.

  BEYOND ROCQ.
  * `improved_bound` (the honest, non-vacuous content): if `Vrem ≤ A` from `N₀` on and
    `b ≤ A`, then for any `θ` some `C` has: whenever `2N₀ ≤ N` and `θ log² N ≤ dipw2 b N`,
    `Vrem N log² N ≤ (A − (A − b)θ) log² N + C (log N + 1)`. It holds for `A = Kup − 1`.
  * `lambda2_dip_iff_pos`: `lambda2_dip L ↔ 0 < L` (`→` elementary; `←` uses the PNT).
  * `lambda2_dip_hyp_iff_psi`: the hypothesis of `pnt_of_lambda2_dip` is EQUIVALENT to
    `ψ(N)/N → 1` (via `self_improve_of_dip` and `PNTUnconditional.self_improve_hyp_iff_psi`).

  FINDINGS.
  * `self_improve_of_dip` is VACUOUS: `is_limsup Vrem L` and `0 < L` already contradict each
    other (`limsup Vrem = 0`, the repository's PNT: `self_improve_hyps_inconsistent`). The
    elementary proof never uses `0 < L` (`lambda2_dip L` forces it anyway).
  * `pnt_of_lambda2_dip` restates the PNT: its hypothesis holds only vacuously and is
    equivalent to `ψ(N)/N → 1`, as for `PNTUnconditional.pnt_of_self_improve`.
  * The header's "lambda2_dip is FALSE for α > 0" is wrong for `lambda2_dip` as defined:
    `lambda2_dip α` holds for EVERY `α > 0` (`lambda2_dip_iff_pos`). What is true is only
    `¬ lambda2_dip α` at `α = limsup Vrem > 0`, which is the vacuous `self_improve_of_dip`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.ChebyshevPrime
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.RealMobius
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.SelbergEndgame
import TDLean.Spectral.SelbergAverage
import TDLean.Spectral.SelbergSymmetry
import TDLean.Spectral.StarInequality
import TDLean.Spectral.SmoothingLemma
import TDLean.Spectral.SelbergDip
import TDLean.Spectral.LimSup
import TDLean.Spectral.PsiAsymp
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.PNTUnconditional
import TDLean.Spectral.PNTConditional
import TDLean.Spectral.PrimePowerReindex

namespace TDLean.Spectral.SelbergSelfImprove

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.SelbergAverage (Vrem Vrem_nonneg Vrem_bound_all)
open TDLean.Spectral.LimSup (is_limsup)
open TDLean.Spectral.SelbergSymmetry (Lam2)
open TDLean.Spectral.MertensVonMangoldt (msum msum_eq)
open TDLean.Spectral.PrimePowerReindex (pi_count)

/-- ORACLE: spectral-theory/SelbergSelfImprove.v : Rabs_le_inv. `|x| ≤ M → −M ≤ x ≤ M`. -/
theorem Rabs_le_inv (x M : ℝ) (H : |x| ≤ M) : -M ≤ x ∧ x ≤ M := abs_le.1 H

/-- ORACLE: spectral-theory/SelbergSelfImprove.v : Rls_ge0. A list sum of nonnegative terms
is nonnegative. -/
theorem Rls_ge0 (l : List ℕ) (f : ℕ → ℝ) (H : ∀ k ∈ l, 0 ≤ f k) : 0 ≤ Rls l f :=
  List.sum_nonneg fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact H k hk

/-- `Λ₂(n) ≥ 0` for every `n`. -/
theorem Lam2_nonneg' (n : ℕ) : 0 ≤ Lam2 n := by
  rw [SelbergSymmetry.Lam2_eq]
  exact add_nonneg (mul_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n))
    (Finset.sum_nonneg fun d _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)

/-- ORACLE: spectral-theory/SelbergSelfImprove.v : Lam2_nonneg. `Λ₂(n) ≥ 0` for `n ≥ 1`. -/
theorem Lam2_nonneg (n : ℕ) (_Hn : 1 ≤ n) : 0 ≤ Lam2 n := Lam2_nonneg' n

/-- ORACLE: spectral-theory/SelbergSelfImprove.v : Lam2_over_n_nonneg. `Λ₂(n)/n ≥ 0`. -/
theorem Lam2_over_n_nonneg (n : ℕ) (Hn : 1 ≤ n) : 0 ≤ Lam2 n / n :=
  div_nonneg (Lam2_nonneg n Hn) (Nat.cast_nonneg n)

/-! ## The `Λ₂`-weighted dip -/

/-- ORACLE (definition): spectral-theory/SelbergSelfImprove.v : ind2.
`[Vrem ⌊N/n⌋ ≤ b]` as `1` or `0`. -/
noncomputable def ind2 (b : ℝ) (N n : ℕ) : ℝ := if Vrem (N / n) ≤ b then 1 else 0

/-- ORACLE (definition): spectral-theory/SelbergSelfImprove.v : dipw2.
`Σ_{n≤N} (Λ₂(n)/n) [Vrem ⌊N/n⌋ ≤ b]`. -/
noncomputable def dipw2 (b : ℝ) (N : ℕ) : ℝ :=
  Rls (List.range' 1 N) (fun n => Lam2 n / n * ind2 b N n)

/-- ORACLE (definition): spectral-theory/SelbergSelfImprove.v : lambda2_dip.
Some `b < L`, `θ > 0` with `θ log² N ≤ dipw2 b N` for all large `N`. -/
def lambda2_dip (L : ℝ) : Prop :=
  ∃ b theta : ℝ, b < L ∧ 0 < theta ∧
    ∃ K : ℕ, ∀ N, K ≤ N → theta * (Real.log N * Real.log N) ≤ dipw2 b N

theorem dipw2_eq (b : ℝ) (N : ℕ) : dipw2 b N = ∑ n ∈ Icc 1 N, Lam2 n / n * ind2 b N n :=
  SelbergSum.Rls_seq _ N

theorem ind2_nonneg (b : ℝ) (N n : ℕ) : 0 ≤ ind2 b N n := by
  unfold ind2; split_ifs <;> norm_num

theorem ind2_le_one (b : ℝ) (N n : ℕ) : ind2 b N n ≤ 1 := by
  unfold ind2; split_ifs <;> norm_num

theorem sum_split (f : ℕ → ℝ) {q N : ℕ} (hqN : q ≤ N) :
    ∑ d ∈ Icc 1 N, f d = ∑ d ∈ Icc 1 q, f d + ∑ d ∈ Ioc q N, f d := by
  have e : ∀ n : ℕ, Icc 1 n = Ioc 0 n := fun n =>
    Finset.ext fun x => by simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e N, e q]
  exact (Finset.sum_Ioc_consecutive f (Nat.zero_le q) hqN).symm

theorem lam2_sum_bound (N : ℕ) (hN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, Lam2 n / n - Real.log N * Real.log N|
      ≤ Kup * Real.log N + (Kup + Real.log 2) * (Real.log N + Kup) := by
  have h := SmoothingLemma.lam2_over_n_bound N hN
  rwa [SelbergSum.Rls_seq] at h

/-! ## The honest content: one self-improvement step -/

/-- **One Erdős–Selberg improvement step** (elementary; the content of the Rocq proof). If
`Vrem ≤ A` from `N₀` on and `b ≤ A`, then for every `θ` there is `C` such that every `N ≥ 2N₀` with
`θ log² N ≤ dipw2 b N` has `Vrem N log² N ≤ (A − (A − b)θ) log² N + C (log N + 1)`. -/
theorem improved_bound (A b theta : ℝ) (N0 : ℕ) (HN0 : 1 ≤ N0)
    (HA : ∀ n, N0 ≤ n → Vrem n ≤ A) (HAb : b ≤ A) :
    ∃ C : ℝ, ∀ N : ℕ, 2 * N0 ≤ N → theta * (Real.log N * Real.log N) ≤ dipw2 b N →
      Vrem N * (Real.log N * Real.log N)
        ≤ (A - (A - b) * theta) * (Real.log N * Real.log N) + C * (Real.log N + 1) := by
  have HA0 : 0 ≤ A := (Vrem_nonneg N0).trans (HA N0 le_rfl)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK1 := SelbergAverageSigned.Kup_sub_one_nonneg
  have hK : 0 ≤ Kup := by linarith
  have hN0R : (1 : ℝ) ≤ N0 := by exact_mod_cast HN0
  set LN2 := Real.log (2 * (N0 : ℝ)) with hLN2def
  have hLN2 : 0 ≤ LN2 := Real.log_nonneg (by linarith)
  set e1 := 2 * Kup + Real.log 2 + (Kup + Real.log 2) * Kup with he1
  set C0 : ℝ := 88 + 3 * Kup + 1 with hC0
  have hC0p : 0 ≤ C0 := by rw [hC0]; linarith
  refine ⟨A * e1 + (A - b + (Kup - 1)) * (2 * LN2 + 2 * e1) + C0
      + (C0 + (Kup - 1) * Real.log 2) * (1 + Kup), fun N HN Hdip => ?_⟩
  have HN1 : 1 ≤ N := by omega
  set t := Real.log N with htdef
  have ht0 : 0 ≤ t := Real.log_natCast_nonneg N
  set q := N / N0 with hqdef
  have Hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have HqN : q ≤ N := Nat.div_le_self N N0
  set tq := Real.log q with htqdef
  have htq0 : 0 ≤ tq := Real.log_natCast_nonneg q
  have htqt : tq ≤ t := Real.log_le_log (by exact_mod_cast Hq1) (by exact_mod_cast HqN)
  have Hgap : t - tq ≤ LN2 := SelbergDip.tail_ln N N0 HN0 HN
  have hg2 : ∀ n : ℕ, 0 ≤ Lam2 n / (n : ℝ) := fun n =>
    div_nonneg (Lam2_nonneg' n) (Nat.cast_nonneg n)
  -- the sums
  set BN := ∑ n ∈ Icc 1 N, Lam2 n / (n : ℝ)
  set Bq := ∑ n ∈ Icc 1 q, Lam2 n / (n : ℝ)
  set T := ∑ n ∈ Ioc q N, Lam2 n / (n : ℝ)
  set Dq := ∑ n ∈ Icc 1 q, Lam2 n / (n : ℝ) * ind2 b N n
  set Dt := ∑ n ∈ Ioc q N, Lam2 n / (n : ℝ) * ind2 b N n
  have HBNq : BN = Bq + T := sum_split _ HqN
  have Hdsplit : dipw2 b N = Dq + Dt := by rw [dipw2_eq]; exact sum_split _ HqN
  have HDt : Dt ≤ T := Finset.sum_le_sum fun n _ => by
    have := mul_le_mul_of_nonneg_left (ind2_le_one b N n) (hg2 n); linarith
  have HBN := abs_le.1 (lam2_sum_bound N HN1)
  have HBq := abs_le.1 (lam2_sum_bound q Hq1)
  -- the weighted sum of Vrem
  have Hsum := sum_split (fun n => Lam2 n / (n : ℝ) * Vrem (N / n)) HqN
  have Hbulk : ∑ n ∈ Icc 1 q, Lam2 n / (n : ℝ) * Vrem (N / n) ≤ A * Bq - (A - b) * Dq := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hg := hg2 n
    unfold ind2
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left h hg
      linarith
    · have hV := HA _ (SelbergDip.Ndiv_ge N N0 n HN0 hn.1 hn.2)
      have := mul_le_mul_of_nonneg_left hV hg
      linarith
  have Htail : ∑ n ∈ Ioc q N, Lam2 n / (n : ℝ) * Vrem (N / n) ≤ (Kup - 1) * T := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have := mul_le_mul_of_nonneg_left (Vrem_bound_all (N / n)) (hg2 n); linarith
  -- star inequality and Mertens
  have Hstar := StarInequality.star_inequality_sum N HN1
  have Hmert := (abs_le.1 (MertensVonMangoldt.mertens_lam' N)).2
  have Hms : msum N ≤ t + Kup := by linarith
  -- error-term bookkeeping
  set E := Kup * t + (Kup + Real.log 2) * (t + Kup) with hE
  have HEtq : Kup * tq + (Kup + Real.log 2) * (tq + Kup) ≤ E := by
    have := mul_le_mul_of_nonneg_left htqt hK
    have := mul_le_mul_of_nonneg_left htqt (show 0 ≤ Kup + Real.log 2 by linarith)
    rw [hE]; linarith
  have Htq2 : tq * tq ≤ t * t := mul_self_le_mul_self htq0 htqt
  have Hsq : t * t - tq * tq ≤ 2 * LN2 * t := by
    have h1 : (t - tq) * (t + tq) ≤ LN2 * (t + tq) :=
      mul_le_mul_of_nonneg_right Hgap (by linarith)
    have h2 : LN2 * (t + tq) ≤ LN2 * (2 * t) := mul_le_mul_of_nonneg_left (by linarith) hLN2
    linarith
  have HBqub : Bq ≤ t * t + E := by linarith [HBq.2]
  have HT : T ≤ 2 * LN2 * t + 2 * E := by linarith [HBN.2, HBq.1]
  have HDq : theta * (t * t) - T ≤ Dq := by linarith
  have HEe1 : E ≤ e1 * (t + 1) := by
    have := mul_nonneg (mul_nonneg (show 0 ≤ Kup + Real.log 2 by linarith) hK) ht0
    rw [hE, he1]; linarith
  have hAbK : 0 ≤ A - b + (Kup - 1) := by linarith
  have p1 := mul_le_mul_of_nonneg_left HBqub HA0
  have p2 := mul_le_mul_of_nonneg_left HDq (show 0 ≤ A - b by linarith)
  have p3 := mul_le_mul_of_nonneg_left HT hAbK
  have p4 := mul_le_mul_of_nonneg_left HEe1 HA0
  have p5 := mul_le_mul_of_nonneg_left (show 2 * LN2 * t + 2 * E ≤ (2 * LN2 + 2 * e1) * (t + 1)
    by linarith) hAbK
  have hC2 : 0 ≤ C0 + (Kup - 1) * Real.log 2 := by
    have := mul_nonneg hK1 hl2.le; linarith
  have p6 := mul_le_mul_of_nonneg_left Hms hC2
  have p7 := mul_le_mul_of_nonneg_left (show t + Kup ≤ (1 + Kup) * (t + 1)
    by linarith [mul_nonneg hK ht0]) hC2
  have p8 : C0 * t ≤ C0 * (t + 1) := mul_le_mul_of_nonneg_left (by linarith) hC0p
  rw [Hsum] at Hstar
  linarith

/-- ORACLE: spectral-theory/SelbergSelfImprove.v : self_improve_of_dip.
`is_limsup Vrem L → 0 < L → lambda2_dip L → False`. Proved by Rocq's elementary route
(`improved_bound`). **Vacuous**: the first two hypotheses already contradict each other
(`self_improve_hyps_inconsistent`). -/
theorem self_improve_of_dip (L : ℝ) (Hlim : is_limsup Vrem L) (_Hpos : 0 < L)
    (Hdip : lambda2_dip L) : False := by
  obtain ⟨b, theta, Hbl, Htheta, Kdip, Hdw⟩ := Hdip
  obtain ⟨Hub, Hreach⟩ := Hlim
  set eps := (L - b) * theta / 8 with heps
  have Heps : 0 < eps := div_pos (mul_pos (sub_pos.2 Hbl) Htheta) (by norm_num)
  obtain ⟨N0', HN0'⟩ := Hub eps Heps
  have HN0 : 1 ≤ max N0' 1 := le_max_right _ _
  have HA : ∀ n, max N0' 1 ≤ n → Vrem n ≤ L + eps := fun n hn =>
    (HN0' n (le_trans (le_max_left _ _) hn)).le
  obtain ⟨C, HC⟩ := improved_bound (L + eps) b theta (max N0' 1) HN0 HA (by linarith)
  set T := 1 + (|C| + 1) / (3 * eps) with hT
  obtain ⟨k, Hk, Hvk⟩ := Hreach eps Heps (max (max Kdip (2 * max N0' 1)) ⌈Real.exp T⌉₊)
  have hk1 : Kdip ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) Hk
  have hk2 : 2 * max N0' 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) Hk
  have hk3 : Real.exp T ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) Hk)
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (Real.exp_pos T) hk3
  have htT : T ≤ Real.log k := (Real.le_log_iff_exp_le hkpos).2 hk3
  set t := Real.log k
  have hq : 0 ≤ (|C| + 1) / (3 * eps) := by positivity
  have ht1 : 1 ≤ t := by linarith
  have Hb := HC k hk2 (Hdw k hk1)
  have Hlow : (L - eps) * (t * t) < Vrem k * (t * t) :=
    mul_lt_mul_of_pos_right Hvk (by positivity)
  have hAbθ : 8 * eps ≤ (L + eps - b) * theta := by
    rw [heps]; nlinarith [mul_pos Heps Htheta]
  have p1 := mul_le_mul_of_nonneg_right hAbθ (show 0 ≤ t * t by positivity)
  have h3T : |C| + 1 ≤ 3 * eps * T := by
    rw [hT, mul_add, mul_div_cancel₀ _ (by positivity : (3 * eps) ≠ 0)]; linarith
  have p2 : 3 * eps * T * t ≤ 3 * eps * t * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htT (by positivity)) (by linarith)
  have p3 := mul_le_mul_of_nonneg_right h3T (show 0 ≤ t by linarith)
  have p4 : C * (t + 1) ≤ |C| * (2 * t) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C))
  nlinarith

/-- ORACLE: spectral-theory/SelbergSelfImprove.v : pnt_of_lambda2_dip.
`(∀ L, is_limsup Vrem L → 0 < L → lambda2_dip L) → π(N)/(N/log N) → 1`. The hypothesis is
equivalent to the PNT (`lambda2_dip_hyp_iff_psi`). -/
theorem pnt_of_lambda2_dip (Hdip : ∀ L, is_limsup Vrem L → 0 < L → lambda2_dip L) :
    Tendsto (fun N : ℕ => pi_count N / (N / Real.log N)) atTop (𝓝 1) :=
  PNTUnconditional.pnt_of_self_improve fun L Hlim Hpos =>
    self_improve_of_dip L Hlim Hpos (Hdip L Hlim Hpos)

/-- `pnt_of_lambda2_dip` with Rocq's literal `Un_cv`. -/
theorem pnt_of_lambda2_dip_coq (Hdip : ∀ L, is_limsup Vrem L → 0 < L → lambda2_dip L) :
    CoqReals.Un_cv (fun N => pi_count N / (N / Real.log N)) 1 :=
  (CoqReals.Un_cv_iff _ _).2 (pnt_of_lambda2_dip Hdip)

/-! ## Findings -/

/-- **Finding.** The hypotheses `is_limsup Vrem L`, `0 < L` of `self_improve_of_dip` are
already contradictory (`limsup Vrem = 0`, the repository's PNT). -/
theorem self_improve_hyps_inconsistent (L : ℝ) (Hlim : is_limsup Vrem L) (Hpos : 0 < L) :
    False :=
  PNTUnconditional.self_improve_hyp L Hlim Hpos

/-- **Finding.** The hypothesis of `pnt_of_lambda2_dip` is equivalent to `ψ(N)/N → 1`. -/
theorem lambda2_dip_hyp_iff_psi :
    (∀ L, is_limsup Vrem L → 0 < L → lambda2_dip L) ↔
      Tendsto (fun N : ℕ => Chebyshev.psi N / N) atTop (𝓝 1) := by
  rw [← PNTUnconditional.self_improve_hyp_iff_psi]
  exact ⟨fun H L hL hp => self_improve_of_dip L hL hp (H L hL hp),
    fun H L hL hp => (H L hL hp).elim⟩

/-- For `b < 0` the dip weight vanishes (`Vrem ≥ 0`). -/
theorem dipw2_neg (b : ℝ) (hb : b < 0) (N : ℕ) : dipw2 b N = 0 := by
  rw [dipw2_eq]
  refine Finset.sum_eq_zero fun n _ => ?_
  have : ¬ Vrem (N / n) ≤ b := not_le.2 (lt_of_lt_of_le hb (Vrem_nonneg _))
  simp [ind2, this]

/-- **`lambda2_dip L ↔ 0 < L`** (`→` elementary; `←` uses the PNT `Vrem → 0`). So the
header's "lambda2_dip is FALSE for α > 0" is wrong for the predicate itself. -/
theorem lambda2_dip_iff_pos (L : ℝ) : lambda2_dip L ↔ 0 < L := by
  constructor
  · rintro ⟨b, theta, hbL, htheta, K, hK⟩
    by_contra hL
    push_neg at hL
    have hN := hK (max K 3) (le_max_left _ _)
    rw [dipw2_neg b (by linarith)] at hN
    have h3 : (3 : ℝ) ≤ (max K 3 : ℕ) := by exact_mod_cast le_max_right K 3
    have hlog : 0 < Real.log (max K 3 : ℕ) := Real.log_pos (by linarith)
    nlinarith [mul_pos hlog hlog]
  · intro hL
    obtain ⟨M0, hM0⟩ := eventually_atTop.1
      (SelbergAverage.Vrem_tendsto_zero.eventually (gt_mem_nhds (half_pos hL)))
    set N0 := max M0 1
    have HN0 : 1 ≤ N0 := le_max_right _ _
    have hN0R : (1 : ℝ) ≤ N0 := by exact_mod_cast HN0
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK1 := SelbergAverageSigned.Kup_sub_one_nonneg
    have hK : 0 ≤ Kup := by linarith
    set LN2 := Real.log (2 * (N0 : ℝ))
    have hLN2 : 0 ≤ LN2 := Real.log_nonneg (by linarith)
    set a := 2 * Kup + Real.log 2
    set c0 := (Kup + Real.log 2) * Kup
    have ha : 0 ≤ a := by positivity
    have hc0 : 0 ≤ c0 := by positivity
    set T0 := 2 * (2 * LN2 + a) + 2 * c0 + 1
    refine ⟨L / 2, 1 / 2, by linarith, by norm_num,
      max (2 * N0) ⌈Real.exp T0⌉₊, fun N hN => ?_⟩
    have hN2 : 2 * N0 ≤ N := le_trans (le_max_left _ _) hN
    have hNe : Real.exp T0 ≤ N :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
    have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hNe
    have htT : T0 ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).2 hNe
    set t := Real.log N
    set q := N / N0
    have Hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have HqN : q ≤ N := Nat.div_le_self N N0
    set tq := Real.log q
    have Hgap : t - tq ≤ LN2 := SelbergDip.tail_ln N N0 HN0 hN2
    -- dipw2 ≥ Σ_{n≤q} Λ₂(n)/n
    have hg2 : ∀ n : ℕ, 0 ≤ Lam2 n / (n : ℝ) := fun n =>
      div_nonneg (Lam2_nonneg' n) (Nat.cast_nonneg n)
    have Hge : ∑ n ∈ Icc 1 q, Lam2 n / (n : ℝ) ≤ dipw2 (L / 2) N := by
      rw [dipw2_eq]
      have hsub : Icc 1 q ⊆ Icc 1 N := Finset.Icc_subset_Icc le_rfl HqN
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
          mul_nonneg (hg2 n) (ind2_nonneg _ _ _))
      rw [Finset.mem_Icc] at hn
      have hV : Vrem (N / n) ≤ L / 2 :=
        (hM0 _ (le_trans (le_max_left _ _) (SelbergDip.Ndiv_ge N N0 n HN0 hn.1 hn.2))).le
      simp [ind2, hV]
    have HBq := (abs_le.1 (lam2_sum_bound q Hq1)).1
    -- tq ≥ t − LN2 ≥ a/2, and x² − a x is increasing there
    have hs : a / 2 ≤ t - LN2 := by linarith
    have hmono : (t - LN2) * (t - LN2) - a * (t - LN2) ≤ tq * tq - a * tq := by
      nlinarith [mul_nonneg (show 0 ≤ tq - (t - LN2) by linarith)
        (show 0 ≤ tq + (t - LN2) - a by linarith)]
    have ht1 : 1 ≤ t := by linarith
    have hpoly : 1 / 2 * (t * t) ≤ (t - LN2) * (t - LN2) - a * (t - LN2) - c0 := by
      nlinarith [mul_le_mul_of_nonneg_right htT (show 0 ≤ t by linarith),
        mul_nonneg hLN2 hLN2, mul_nonneg ha hLN2]
    have hEq : Kup * tq + (Kup + Real.log 2) * (tq + Kup) = a * tq + c0 := by ring
    linarith

end TDLean.Spectral.SelbergSelfImprove
