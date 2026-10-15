/-
  TDLean.Spectral.SelbergPin

  ORACLE: spectral-theory/SelbergPin.v

  WHAT THE ROCQ FILE PROVES (all 4 results ported with their names). With
  `Vsig n = (ψ(n) − n)/n` (`SelbergAverageSigned.Vsig`), `Vrem n = |Vsig n|`:
  * `sum_upper` (generic): if `|u n| ≤ B` and `is_limsup u U`, then for every `ε > 0`,
    `Σ_{d≤k} (Λ(d)/d) u ⌊k/d⌋ ≤ (U + ε) log k + C` for all large `k`;
  * `Rls_opp`: list sums commute with negation;
  * `signed_pin`: `is_limsup Vsig V → is_liminf Vsig v → is_limsup Vrem α → 0 < α →
    V = α ∧ v = −α`;
  * `sign_oscillation`: under the same hypotheses `Vsig > α/2` and `Vsig < −α/2` infinitely
    often.

  TRANSCRIPTION. Rocq's `Lam` is mathlib's `Λ`; `Rls (seq 1 k)` is `Rls (List.range' 1 k)`
  `= Σ_{d ∈ Icc 1 k}` (`SelbergSum.Rls_seq`); `is_limsup`, `is_liminf` are the repository's
  (`LimSup`, `LimInf`).

  FINDINGS.
  * **`signed_pin` and `sign_oscillation` are VACUOUS**: `is_limsup Vrem α` forces `α = 0`
    (PNT, `SelbergCollapse.limsup_eq_zero`), so `0 < α` is false (`pin_hyps_inconsistent`).
    The conclusion of `sign_oscillation` is moreover FALSE for every `α > 0`
    (`not_sign_oscillation`: `Vsig → 0`). This is the fourth Selberg route with an
    unsatisfiable hypothesis (after `SelbergCollapse`, `PsiAsymp`, `SelbergDip`). The header's
    "next: α = 0" is the PNT itself, already a theorem (`SelbergSignedExtremes.extremes_eq_zero`).
  * The honest content is a PNT-free statement, proved here (beyond Rocq) by the Rocq argument:
    **`limsup_eq_neg_liminf`**: for ANY bounded `u` whose signed Selberg average
    `u k log k + Σ_{d≤k} (Λ(d)/d) u ⌊k/d⌋` is bounded, `limsup u = −liminf u`. For `Vsig`
    (`selberg_average_signed`): `Vsig_limsup_eq_neg_liminf`, and `signed_pin_noPNT`: the
    Rocq conclusion `V = α ∧ v = −α` without `0 < α` and without the PNT (only Selberg's
    symmetry and Mertens). It is strictly weaker than the PNT (it says nothing about `α`).
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.ChebyshevPrime
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.RealMobius
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.SelbergEndgame
import TDLean.Spectral.SelbergAverage
import TDLean.Spectral.SelbergAverageSigned
import TDLean.Spectral.PsiAsymp
import TDLean.Spectral.LimSup
import TDLean.Spectral.LimInf
import TDLean.Spectral.SelbergSignedExtremes
import TDLean.Spectral.LnLimits
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.MertensTail
import TDLean.Spectral.SmoothingLemma
import TDLean.Spectral.SelbergDip
import TDLean.Spectral.SelbergCollapse
import TDLean.Spectral.SelbergSum

namespace TDLean.Spectral.SelbergPin

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls Rls_cons)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.MertensVonMangoldt (msum msum_eq mertens_lam')
open TDLean.Spectral.SelbergDip (Ndiv_ge tail_ln)
open TDLean.Spectral.SelbergSum (Rls_seq)
open TDLean.Spectral.LimSup (is_limsup)
open TDLean.Spectral.LimInf (is_liminf is_liminf_opp)
open TDLean.Spectral.SelbergAverageSigned (Vsig selberg_average_signed)
open TDLean.Spectral.SelbergAverage (Vrem)

/-! ## The generic upper bound -/

/-- `sum_upper` over `Finset.Icc 1 k`. -/
theorem sum_upper_sum (u : ℕ → ℝ) (U B : ℝ) (HU : is_limsup u U) (HB : ∀ n, |u n| ≤ B)
    (eps : ℝ) (Heps : 0 < eps) :
    ∃ (K : ℕ) (C : ℝ), ∀ k, K ≤ k →
      ∑ d ∈ Icc 1 k, Λ d / d * u (k / d) ≤ (U + eps) * Real.log k + C := by
  have HB0 : 0 ≤ B := (abs_nonneg _).trans (HB 0)
  obtain ⟨N0', HN0'⟩ := HU.1 eps Heps
  set N0 := max N0' 2
  have HN0lo : 2 ≤ N0 := le_max_right _ _
  have HN0u : ∀ n, N0 ≤ n → u n < U + eps := fun n hn => HN0' n (le_trans (le_max_left _ _) hn)
  set D := Kup + Real.log (2 * N0)
  set Ctail := Real.log (2 * N0) + 2 * Kup
  refine ⟨2 * N0, (|U| + eps) * D + B * Ctail, fun k Hk => ?_⟩
  set q := k / N0
  have Hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have HqN : q ≤ k := Nat.div_le_self k N0
  set g : ℕ → ℝ := fun d => Λ d / d
  have Hg : ∀ d, 0 ≤ g d := fun d => _root_.div_nonneg vonMangoldt_nonneg d.cast_nonneg
  have hIcc : ∀ n, Icc 1 n = Ioc 0 n := fun n => Finset.Icc_add_one_left_eq_Ioc 0 n
  have Hsplit : ∀ f : ℕ → ℝ, ∑ d ∈ Icc 1 k, f d = ∑ d ∈ Icc 1 q, f d + ∑ d ∈ Ioc q k, f d :=
    fun f => by rw [hIcc, hIcc, sum_Ioc_consecutive _ (Nat.zero_le q) HqN]
  have Htail_sum : ∑ d ∈ Ioc q k, g d = msum k - msum q := by
    rw [msum_eq, msum_eq, Hsplit g]; ring
  rw [Hsplit]
  -- bulk ≤ (U + ε) msum q
  have Hbulk : ∑ d ∈ Icc 1 q, Λ d / d * u (k / d) ≤ (U + eps) * msum q := by
    rw [msum_eq, mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [mem_Icc] at hd
    rw [mul_comm (U + eps)]
    exact mul_le_mul_of_nonneg_left (HN0u _ (Ndiv_ge k N0 d (by omega) hd.1 hd.2)).le (Hg d)
  -- tail ≤ B (msum k − msum q)
  have Htail : ∑ d ∈ Ioc q k, Λ d / d * u (k / d) ≤ B * (msum k - msum q) := by
    rw [← Htail_sum, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (HB _)) (Hg d)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Hq1
  have Hlq : Real.log q ≤ Real.log k := Real.log_le_log hq0 (by exact_mod_cast HqN)
  have Htl := tail_ln k N0 (by omega) Hk
  have Hmq := abs_le.1 (mertens_lam' q)
  have Hmk := abs_le.1 (mertens_lam' k)
  have Ha2 : |msum q - Real.log k| ≤ D := by
    rw [abs_le]; constructor <;> linarith
  have Hbulk2 : (U + eps) * msum q ≤ (U + eps) * Real.log k + (|U| + eps) * D := by
    have h1 : (U + eps) * (msum q - Real.log k) ≤ |U + eps| * |msum q - Real.log k| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |U + eps| ≤ |U| + eps := by
      have := abs_add_le U eps; rwa [abs_of_pos Heps] at this
    have h3 : |U + eps| * |msum q - Real.log k| ≤ (|U| + eps) * D :=
      mul_le_mul h2 Ha2 (abs_nonneg _) (by positivity)
    nlinarith
  have Htailb : msum k - msum q ≤ Ctail := by linarith
  have HBt : B * (msum k - msum q) ≤ B * Ctail := mul_le_mul_of_nonneg_left Htailb HB0
  linarith

/-- ORACLE: spectral-theory/SelbergPin.v : sum_upper.
If `|u n| ≤ B` and `is_limsup u U`, then for every `ε > 0` there are `K, C` with
`Σ_{d≤k} (Λ(d)/d) u ⌊k/d⌋ ≤ (U + ε) log k + C` for `k ≥ K`. -/
theorem sum_upper (u : ℕ → ℝ) (U B : ℝ) (HU : is_limsup u U) (HB : ∀ n, |u n| ≤ B)
    (eps : ℝ) (Heps : 0 < eps) :
    ∃ (K : ℕ) (C : ℝ), ∀ k, K ≤ k →
      Rls (List.range' 1 k) (fun d => Λ d / d * u (k / d)) ≤ (U + eps) * Real.log k + C := by
  obtain ⟨K, C, H⟩ := sum_upper_sum u U B HU HB eps Heps
  exact ⟨K, C, fun k hk => by rw [Rls_seq]; exact H k hk⟩

/-- ORACLE: spectral-theory/SelbergPin.v : Rls_opp. -/
theorem Rls_opp (l : List ℕ) (f : ℕ → ℝ) : Rls l (fun d => -f d) = -Rls l f := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih => rw [Rls_cons, Rls_cons, ih]; ring

/-! ## The honest pin: Selberg's signed symmetry forces `limsup u = −liminf u` (no PNT) -/

/-- One half of the pin: for bounded `u` with bounded signed Selberg average,
`limsup u ≤ −liminf u`. -/
theorem limsup_le_neg_liminf (u : ℕ → ℝ) (B C : ℝ) (HB : ∀ n, |u n| ≤ B)
    (HS : ∀ k, 1 ≤ k → |u k * Real.log k + ∑ d ∈ Icc 1 k, Λ d / d * u (k / d)| ≤ C)
    (V v : ℝ) (HV : is_limsup u V) (Hv : is_liminf u v) : V ≤ -v := by
  by_contra hlt
  push_neg at hlt
  set eps := (V + v) / 4
  have Heps : 0 < eps := by simp only [eps]; linarith
  have Hlimopp : is_limsup (fun n => -u n) (-v) := (is_liminf_opp u v).1 Hv
  have HBopp : ∀ n, |(fun n => -u n) n| ≤ B := fun n => by simpa using HB n
  obtain ⟨K1, C1, HC1⟩ := sum_upper_sum _ _ B Hlimopp HBopp eps Heps
  obtain ⟨Nln, HNln⟩ := eventually_atTop.1
    (LnLimits.cv_infty_ln.eventually_gt_atTop (max 0 (2 * (C1 + C) / (V + v))))
  obtain ⟨k, Hk, Hspike⟩ := HV.2 eps Heps (max (max K1 Nln) 1)
  have Hk1 : 1 ≤ k := le_trans (le_max_right _ _) Hk
  have Hlnk := HNln k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) Hk)
  have HlnN : 0 < Real.log k := lt_of_le_of_lt (le_max_left _ _) Hlnk
  have Hlnk2 : 2 * (C1 + C) / (V + v) < Real.log k := lt_of_le_of_lt (le_max_right _ _) Hlnk
  have HC1k := HC1 k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) Hk)
  simp only [mul_neg, sum_neg_distrib] at HC1k
  have Hpin := (abs_le.1 (HS k Hk1)).2
  have HVk : (V - eps) * Real.log k < u k * Real.log k := mul_lt_mul_of_pos_right Hspike HlnN
  have Hderiv : (V + v) / 2 * Real.log k < C1 + C := by
    have : (V + v) / 2 * Real.log k = (V - eps) * Real.log k - (-v + eps) * Real.log k := by
      simp only [eps]; ring
    linarith
  have Hcontra : C1 + C < (V + v) / 2 * Real.log k := by
    have hVv : 0 < V + v := by linarith
    rw [div_lt_iff₀ hVv] at Hlnk2
    linarith
  linarith

/-- **The signed pin, PNT-free** (beyond Rocq): for ANY bounded `u` whose signed Selberg average
`u k log k + Σ_{d≤k} (Λ(d)/d) u ⌊k/d⌋` is bounded, `limsup u = −liminf u`. -/
theorem limsup_eq_neg_liminf (u : ℕ → ℝ) (B C : ℝ) (HB : ∀ n, |u n| ≤ B)
    (HS : ∀ k, 1 ≤ k → |u k * Real.log k + ∑ d ∈ Icc 1 k, Λ d / d * u (k / d)| ≤ C)
    (V v : ℝ) (HV : is_limsup u V) (Hv : is_liminf u v) : V = -v := by
  have h1 := limsup_le_neg_liminf u B C HB HS V v HV Hv
  have HB' : ∀ n, |(fun n => -u n) n| ≤ B := fun n => by simpa using HB n
  have HS' : ∀ k, 1 ≤ k → |(fun n => -u n) k * Real.log k
      + ∑ d ∈ Icc 1 k, Λ d / d * (fun n => -u n) (k / d)| ≤ C := fun k hk => by
    have := HS k hk
    rw [← abs_neg]; convert this using 2; simp only [mul_neg, sum_neg_distrib]; ring
  have HV' : is_limsup (fun n => -u n) (-v) := (is_liminf_opp u v).1 Hv
  have Hv' : is_liminf (fun n => -u n) (-V) :=
    (is_liminf_opp _ _).2 (by simpa only [neg_neg] using HV)
  have h2 := limsup_le_neg_liminf _ B C HB' HS' (-v) (-V) HV' Hv'
  linarith

/-- `|Vsig n| ≤ Kup − 1`. -/
theorem Vsig_bound (n : ℕ) : |Vsig n| ≤ Kup - 1 := by
  rw [← SelbergSignedExtremes.Vrem_eq_absVsig]; exact SelbergAverage.Vrem_bound_all n

/-- `limsup Vsig = −liminf Vsig` from Selberg's symmetry and Mertens alone (no PNT). -/
theorem Vsig_limsup_eq_neg_liminf (V v : ℝ) (HV : is_limsup Vsig V) (Hv : is_liminf Vsig v) :
    V = -v :=
  limsup_eq_neg_liminf Vsig _ _ Vsig_bound selberg_average_signed V v HV Hv

/-- **Honest `signed_pin`**: `V = α ∧ v = −α`, without `0 < α` and without the PNT. -/
theorem signed_pin_noPNT (V v alpha : ℝ) (HV : is_limsup Vsig V) (Hv : is_liminf Vsig v)
    (Halpha : is_limsup Vrem alpha) : V = alpha ∧ v = -alpha := by
  have hmax := SelbergSignedExtremes.alpha_eq_max V v alpha HV Hv Halpha
  have hVv := Vsig_limsup_eq_neg_liminf V v HV Hv
  rw [hVv, max_self] at hmax
  constructor <;> linarith

/-! ## The Rocq statements -/

/-- ORACLE: spectral-theory/SelbergPin.v : signed_pin.
`is_limsup Vsig V → is_liminf Vsig v → is_limsup Vrem α → 0 < α → V = α ∧ v = −α`.
**Vacuous**: `is_limsup Vrem α ∧ 0 < α` is impossible (PNT, `pin_hyps_inconsistent`). Proved
here without `0 < α` and without the PNT (`signed_pin_noPNT`). -/
theorem signed_pin (V v alpha : ℝ) (HV : is_limsup Vsig V) (Hv : is_liminf Vsig v)
    (Halpha : is_limsup Vrem alpha) (_Hapos : 0 < alpha) : V = alpha ∧ v = -alpha :=
  signed_pin_noPNT V v alpha HV Hv Halpha

/-- ORACLE: spectral-theory/SelbergPin.v : sign_oscillation.
Under `signed_pin`'s hypotheses, `Vsig > α/2` and `Vsig < −α/2` infinitely often. **Vacuous**
(`pin_hyps_inconsistent`), and its conclusion is false for `α > 0` (`not_sign_oscillation`). -/
theorem sign_oscillation (V v alpha : ℝ) (HV : is_limsup Vsig V) (Hv : is_liminf Vsig v)
    (Halpha : is_limsup Vrem alpha) (Hapos : 0 < alpha) :
    (∀ N, ∃ k, N ≤ k ∧ alpha / 2 < Vsig k) ∧ (∀ N, ∃ k, N ≤ k ∧ Vsig k < -(alpha / 2)) := by
  obtain ⟨HVe, Hve⟩ := signed_pin V v alpha HV Hv Halpha Hapos
  refine ⟨fun N => ?_, fun N => ?_⟩
  · obtain ⟨k, hk, hgt⟩ := HV.2 (alpha / 2) (by linarith) N
    exact ⟨k, hk, by rw [HVe] at hgt; linarith⟩
  · obtain ⟨k, hk, hlt⟩ := Hv.2 (alpha / 2) (by linarith) N
    exact ⟨k, hk, by rw [Hve] at hlt; linarith⟩

/-! ## Findings -/

/-- **Finding.** The hypotheses of `signed_pin` / `sign_oscillation` are inconsistent:
`is_limsup Vrem α` forces `α = 0` (PNT). -/
theorem pin_hyps_inconsistent (alpha : ℝ) (Halpha : is_limsup Vrem alpha) : ¬ 0 < alpha := by
  rw [SelbergCollapse.limsup_eq_zero alpha Halpha]; exact lt_irrefl 0

/-- **Finding.** The conclusion of `sign_oscillation` is false for every `α > 0`
(`Vsig → 0`, PNT). -/
theorem not_sign_oscillation (alpha : ℝ) (Hapos : 0 < alpha) :
    ¬ ∀ N, ∃ k, N ≤ k ∧ alpha / 2 < Vsig k := by
  intro H
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (SelbergSignedExtremes.Vsig_tendsto_zero.eventually
    (gt_mem_nhds (half_pos Hapos)))
  obtain ⟨k, hk, hgt⟩ := H N0
  exact lt_asymm hgt (hN0 k hk)

end TDLean.Spectral.SelbergPin
