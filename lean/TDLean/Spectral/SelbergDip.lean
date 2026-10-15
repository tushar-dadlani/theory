/-
  TDLean.Spectral.SelbergDip

  ORACLE: spectral-theory/SelbergDip.v

  WHAT THE ROCQ FILE PROVES. With `Vrem n = |ψ(n) − n|/n` (`SelbergAverage.Vrem`), the dip
  weight `dipw b N = Σ_{d≤N} (Λ(d)/d) · [Vrem ⌊N/d⌋ ≤ b]` and `dip_scales L`: some `b < L`,
  `θ > 0` with `θ log N ≤ dipw b N` eventually:
  * helpers `Rls_add'`, `Rls_lin`, `Rls_scal'` (list sums are linear), `ln_le'` (log monotone),
    `Ndiv_ge` (`d ≤ ⌊N/N₀⌋ → N₀ ≤ ⌊N/d⌋`), `tail_ln` (`log N − log ⌊N/N₀⌋ ≤ log (2N₀)`);
  * `dip_avg_below`: `is_limsup Vrem L → dip_scales L → avg_below L`
    (`avg_below`: `SelbergCollapse.avg_below`).
  All 7 Rocq lemmas/theorems and the 3 definitions are ported with the same statements
  (Rocq's `Lam` is mathlib's `Λ`, `VonMangoldtGlobal.Lam_eq_vonMangoldt`; `seq 1 N` is
  `List.range' 1 N`).

  FINDINGS.
  * `dip_avg_below` is VACUOUS: its two hypotheses are contradictory
    (`dip_hyps_inconsistent`). `dip_scales L` forces `L > 0` elementarily
    (`dip_scales_pos`: for `b < 0` every indicator vanishes since `Vrem ≥ 0`), while
    `limsup Vrem = 0` (PNT, `SelbergCollapse.limsup_eq_zero`). So the header's "the wall is
    isolated to `dip_scales`" isolates it to `dip_scales (limsup Vrem) = dip_scales 0`, which
    is false (`not_dip_scales_nonpos`). This is the same pattern as `SelbergCollapse`
    (contradictory hypotheses) and `PsiAsymp` (false hypothesis).
  * The honest content: `dip_scales_iff_pos`: `dip_scales L ↔ 0 < L` (the `←` direction uses
    the PNT, `SelbergAverage.Vrem_tendsto_zero`, and Mertens `MertensVonMangoldt.mertens_lam'`),
    and `dip_avg_below_of_dip`: `dip_scales L → avg_below L` with no limsup hypothesis
    (`SelbergCollapse.avg_below_iff_pos`). Both `dip_scales` and `avg_below` are `0 < L`.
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
import TDLean.Spectral.PsiAsymp
import TDLean.Spectral.LimSup
import TDLean.Spectral.SelbergCollapse
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.MertensTail
import TDLean.Spectral.SmoothingLemma

namespace TDLean.Spectral.SelbergDip

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls Rls_cons)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.SelbergAverage (Vrem Vrem_nonneg)
open TDLean.Spectral.LimSup (is_limsup)
open TDLean.Spectral.SelbergCollapse (avg_below)

/-! ## Small helpers -/

/-- ORACLE: spectral-theory/SelbergDip.v : Rls_add'. -/
theorem Rls_add' (l : List ℕ) (f g : ℕ → ℝ) :
    Rls l (fun k => f k + g k) = Rls l f + Rls l g := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih => rw [Rls_cons, Rls_cons, Rls_cons, ih]; ring

/-- ORACLE: spectral-theory/SelbergDip.v : Rls_lin. -/
theorem Rls_lin (l : List ℕ) (c1 c2 : ℝ) (u v : ℕ → ℝ) :
    Rls l (fun d => c1 * u d + c2 * v d) = c1 * Rls l u + c2 * Rls l v := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih => rw [Rls_cons, Rls_cons, Rls_cons, ih]; ring

/-- ORACLE: spectral-theory/SelbergDip.v : Rls_scal'. -/
theorem Rls_scal' (l : List ℕ) (c : ℝ) (u : ℕ → ℝ) :
    Rls l (fun d => c * u d) = c * Rls l u := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih => rw [Rls_cons, Rls_cons, ih]; ring

/-- ORACLE: spectral-theory/SelbergDip.v : ln_le'. `0 < x ≤ y → log x ≤ log y`. -/
theorem ln_le' (x y : ℝ) (Hx : 0 < x) (Hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log Hx Hxy

/-- ORACLE: spectral-theory/SelbergDip.v : Ndiv_ge. `d ≤ ⌊N/N₀⌋ → N₀ ≤ ⌊N/d⌋`. -/
theorem Ndiv_ge (N N0 d : ℕ) (_HN0 : 1 ≤ N0) (Hd : 1 ≤ d) (Hle : d ≤ N / N0) :
    N0 ≤ N / d := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have := (Nat.le_div_iff_mul_le (by omega)).1 Hle
  linarith [mul_comm d N0]

/-- ORACLE: spectral-theory/SelbergDip.v : tail_ln.
`log N − log ⌊N/N₀⌋ ≤ log (2N₀)` for `1 ≤ N₀`, `2N₀ ≤ N`. -/
theorem tail_ln (N N0 : ℕ) (HN0 : 1 ≤ N0) (HN : 2 * N0 ≤ N) :
    Real.log N - Real.log ((N / N0 : ℕ) : ℝ) ≤ Real.log (2 * N0) := by
  have Hq1 : 1 ≤ N / N0 := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have HqR : (0 : ℝ) < (N / N0 : ℕ) := by exact_mod_cast Hq1
  have Hn0R : (0 : ℝ) < N0 := by exact_mod_cast HN0
  have HnR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have Hnat : N ≤ 2 * (N0 * (N / N0)) := by
    have h1 := Nat.div_add_mod N N0
    have h2 := Nat.mod_lt N (show N0 > 0 by omega)
    have h3 : N0 ≤ N0 * (N / N0) := Nat.le_mul_of_pos_right N0 Hq1
    omega
  have HnatR : (N : ℝ) ≤ 2 * N0 * (N / N0 : ℕ) := by
    have : ((2 * (N0 * (N / N0)) : ℕ) : ℝ) = 2 * N0 * (N / N0 : ℕ) := by push_cast; ring
    rw [← this]; exact_mod_cast Hnat
  have := Real.log_le_log HnR HnatR
  rw [Real.log_mul (by positivity) HqR.ne'] at this
  linarith

/-! ## The dip hypothesis -/

/-- ORACLE (definition): spectral-theory/SelbergDip.v : ind_dip.
`[Vrem ⌊N/d⌋ ≤ b]` as `1` or `0`. -/
noncomputable def ind_dip (b : ℝ) (N d : ℕ) : ℝ := if Vrem (N / d) ≤ b then 1 else 0

/-- ORACLE (definition): spectral-theory/SelbergDip.v : dipw.
`Σ_{d≤N} (Λ(d)/d) · [Vrem ⌊N/d⌋ ≤ b]`. -/
noncomputable def dipw (b : ℝ) (N : ℕ) : ℝ :=
  Rls (List.range' 1 N) (fun d => Λ d / d * ind_dip b N d)

/-- ORACLE (definition): spectral-theory/SelbergDip.v : dip_scales.
Some `b < L`, `θ > 0` with `θ log N ≤ dipw b N` for all large `N`. -/
def dip_scales (L : ℝ) : Prop :=
  ∃ b theta : ℝ, b < L ∧ 0 < theta ∧ ∃ K : ℕ, ∀ N, K ≤ N → theta * Real.log N ≤ dipw b N

theorem dipw_eq (b : ℝ) (N : ℕ) : dipw b N = ∑ d ∈ Icc 1 N, Λ d / d * ind_dip b N d :=
  SelbergSum.Rls_seq _ N

/-- For `b < 0` the dip weight vanishes (`Vrem ≥ 0`). -/
theorem dipw_neg (b : ℝ) (hb : b < 0) (N : ℕ) : dipw b N = 0 := by
  rw [dipw_eq]
  refine Finset.sum_eq_zero fun d _ => ?_
  have : ¬ Vrem (N / d) ≤ b := not_le.2 (lt_of_lt_of_le hb (Vrem_nonneg _))
  simp [ind_dip, this]

/-- **`dip_scales L` forces `L > 0`** (elementary: no PNT). -/
theorem dip_scales_pos {L : ℝ} (H : dip_scales L) : 0 < L := by
  obtain ⟨b, theta, hbL, htheta, K, hK⟩ := H
  by_contra hL
  push_neg at hL
  have hN := hK (max K 3) (le_max_left _ _)
  rw [dipw_neg b (by linarith)] at hN
  have h3 : (3 : ℝ) ≤ (max K 3 : ℕ) := by exact_mod_cast le_max_right K 3
  have hlog : 0 < Real.log (max K 3 : ℕ) := Real.log_pos (by linarith)
  nlinarith

/-- `dip_scales L` is false for `L ≤ 0`. -/
theorem not_dip_scales_nonpos (L : ℝ) (hL : L ≤ 0) : ¬ dip_scales L := fun H =>
  absurd (dip_scales_pos H) (not_lt.2 hL)

/-- ORACLE: spectral-theory/SelbergDip.v : dip_avg_below.
`is_limsup Vrem L → dip_scales L → avg_below L`. **Vacuous**: the two hypotheses are
contradictory (`dip_hyps_inconsistent`); the honest form is `dip_avg_below_of_dip`. -/
theorem dip_avg_below (L : ℝ) (_Hlim : is_limsup Vrem L) (Hdip : dip_scales L) :
    avg_below L :=
  (SelbergCollapse.avg_below_iff_pos L).2 (dip_scales_pos Hdip)

/-! ## Findings and the honest statements -/

/-- **Finding.** The hypotheses of `dip_avg_below` are contradictory: `limsup Vrem = 0`
(PNT) while `dip_scales L` forces `L > 0`. -/
theorem dip_hyps_inconsistent (L : ℝ) (Hlim : is_limsup Vrem L) : ¬ dip_scales L := fun H =>
  not_dip_scales_nonpos L (SelbergCollapse.limsup_eq_zero L Hlim).le H

/-- **Honest form.** `dip_scales L → avg_below L`, with no limsup hypothesis (PNT). -/
theorem dip_avg_below_of_dip (L : ℝ) (Hdip : dip_scales L) : avg_below L :=
  (SelbergCollapse.avg_below_iff_pos L).2 (dip_scales_pos Hdip)

/-- `dipw b N ≥ msum ⌊N/N₀⌋` when `Vrem m ≤ b` for all `m ≥ N₀`. -/
theorem dipw_ge_msum (b : ℝ) (N0 : ℕ) (HN0 : 1 ≤ N0) (hV : ∀ m, N0 ≤ m → Vrem m ≤ b)
    (N : ℕ) : MertensVonMangoldt.msum (N / N0) ≤ dipw b N := by
  rw [dipw_eq, MertensVonMangoldt.msum_eq]
  have hsub : Icc 1 (N / N0) ⊆ Icc 1 N :=
    Finset.Icc_subset_Icc le_rfl (Nat.div_le_self N N0)
  have hnn : ∀ d ∈ Icc 1 N, 0 ≤ Λ d / d * ind_dip b N d := fun d _ => by
    have : 0 ≤ ind_dip b N d := by unfold ind_dip; split_ifs <;> norm_num
    have : 0 ≤ Λ d / (d : ℝ) := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg d)
    positivity
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun d hd => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ => hnn d hd)
  rw [Finset.mem_Icc] at hd
  have : Vrem (N / d) ≤ b := hV _ (Ndiv_ge N N0 d HN0 hd.1 hd.2)
  simp [ind_dip, this]

/-- **`dip_scales L ↔ 0 < L`** (the `←` direction uses the PNT and Mertens). -/
theorem dip_scales_iff_pos (L : ℝ) : dip_scales L ↔ 0 < L := by
  refine ⟨dip_scales_pos, fun hL => ?_⟩
  obtain ⟨M0, hM0⟩ := eventually_atTop.1
    (SelbergAverage.Vrem_tendsto_zero.eventually (gt_mem_nhds (half_pos hL)))
  set N0 := max M0 1 with hN0def
  have HN0 : 1 ≤ N0 := le_max_right _ _
  have hV : ∀ m, N0 ≤ m → Vrem m ≤ L / 2 := fun m hm =>
    (hM0 m (le_trans (le_max_left _ _) hm)).le
  set C := Real.log (2 * N0) + Kup
  refine ⟨L / 2, 1 / 2, by linarith, by norm_num,
    max (2 * N0) ⌈Real.exp (2 * C)⌉₊, fun N hN => ?_⟩
  have hN2 : 2 * N0 ≤ N := le_trans (le_max_left _ _) hN
  have hNe : Real.exp (2 * C) ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 2 * C ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  have h1 := dipw_ge_msum (L / 2) N0 HN0 hV N
  have h2 := (abs_le.1 (MertensVonMangoldt.mertens_lam' (N / N0))).1
  have h3 := tail_ln N N0 HN0 hN2
  have h4 : ((2 * N0 : ℕ) : ℝ) = 2 * (N0 : ℝ) := by push_cast; ring
  linarith

end TDLean.Spectral.SelbergDip
