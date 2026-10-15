/-
  TDLean.Spectral.SelbergSignedConc

  ORACLE: spectral-theory/SelbergSignedConc.v

  WHAT THE ROCQ FILE PROVES. With `Vsig n = (ψ(n) − n)/n` (`SelbergAverageSigned.Vsig`),
  `Cs = 88 + 3 Kup + 1 + (Kup − 1) Kup` and any `α ≥ 0` (the Rocq `Section` variable):
  * `Rabs_le_inv`; `Vsig_lb`, `Vsig_ub`: `|Vsig n| ≤ Kup − 1` for `n ≥ 1`;
  * **`peak_concentration`**: for `1 ≤ M₀`, `2M₀ ≤ N`, `δ > 0`, `ε, η ≥ 0`, if
    `Vsig m > −α − ε` for all `m ≥ M₀` and `Vsig N ≥ α − η`, then
    `δ Σ_{d ≤ N/M₀} (Λ(d)/d) [Vsig ⌊N/d⌋ > −α + δ]
       ≤ (η + ε) log N + (ε Kup + (Kup − 1)(log 2M₀ + 2 Kup) + α Kup + Cs)`;
  * **`trough_concentration`**: the mirror (`Vsig m < α + ε`, `Vsig N ≤ −α + η`, indicator
    `[Vsig ⌊N/d⌋ < α − δ]`), same bound.
  All 5 Rocq results and the definitions `Cs`, `ihi`, `ilo` are ported with the same
  statements (`Rls (seq 1 n)` is `Rls (List.range' 1 n)`; `Lam` is mathlib's `Λ`).

  BEYOND ROCQ.
  * `conc_general`: one proof for both: the argument only uses `V ≥ −(Kup − 1)` on `n ≥ 1` and
    the one-sided signed Selberg bound `V N log N + Σ (Λ(d)/d) V⌊N/d⌋ ≤ Cs`, both of which are
    invariant under `V ↦ −V`; `trough_concentration` is `conc_general` at `−Vsig`.
  * `peak_concentration_sum`, `trough_concentration_sum`: mathlib sums over `Icc 1 (N/M₀)`.
  * `peak_hyps_eventually`: the hypotheses are satisfiable (at `α = 0`, by the repository's
    PNT `Vsig → 0`, for every `ε, η > 0` and all large `M₀ ≤ N`).

  FINDINGS. True and unconditional; the hypotheses are pointwise (about one `N` and a tail
  from `M₀`), not a global density assumption, and are consistent (`peak_hyps_eventually`).
  So unlike `SelbergCollapse`, `PsiAsymp`, `SelbergDip`, `SelbergSelfImprove` nothing here is
  vacuous or equivalent to the PNT. The bound is informative only when `η + ε < δ`
  (trivially the left side is `≤ δ (log N + Kup)`). The "two-scale overlap" of the closing
  comment is not in the file. Axioms: `[propext, Classical.choice, Quot.sound]`.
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
import TDLean.Spectral.LimSup
import TDLean.Spectral.LimInf

namespace TDLean.Spectral.SelbergSignedConc

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.SelbergAverageSigned (Vsig Kup_sub_one_nonneg)
open TDLean.Spectral.MertensVonMangoldt (msum msum_eq)

/-- ORACLE: spectral-theory/SelbergSignedConc.v : Rabs_le_inv. `|x| ≤ M → −M ≤ x ≤ M`. -/
theorem Rabs_le_inv (x M : ℝ) (H : |x| ≤ M) : -M ≤ x ∧ x ≤ M := abs_le.1 H

/-- ORACLE (definition): spectral-theory/SelbergSignedConc.v : Cs.
The signed Selberg constant `88 + 3 Kup + 1 + (Kup − 1) Kup`. -/
noncomputable def Cs : ℝ := 88 + 3 * Kup + 1 + (Kup - 1) * Kup

/-- ORACLE: spectral-theory/SelbergSignedConc.v : Vsig_lb. `−(Kup − 1) ≤ Vsig n`, `n ≥ 1`. -/
theorem Vsig_lb (n : ℕ) (Hn : 1 ≤ n) : -(Kup - 1) ≤ Vsig n := by
  have h := SelbergAverage.Vrem_bound n Hn
  rw [SelbergAverage.Vrem_eq_abs_Vsig] at h
  exact (abs_le.1 h).1

/-- ORACLE: spectral-theory/SelbergSignedConc.v : Vsig_ub. `Vsig n ≤ Kup − 1`, `n ≥ 1`. -/
theorem Vsig_ub (n : ℕ) (Hn : 1 ≤ n) : Vsig n ≤ Kup - 1 := by
  have h := SelbergAverage.Vrem_bound n Hn
  rw [SelbergAverage.Vrem_eq_abs_Vsig] at h
  exact (abs_le.1 h).2

theorem g_nonneg (d : ℕ) : 0 ≤ Λ d / (d : ℝ) := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg d)

theorem sum_split (f : ℕ → ℝ) {q N : ℕ} (hqN : q ≤ N) :
    ∑ d ∈ Icc 1 N, f d = ∑ d ∈ Icc 1 q, f d + ∑ d ∈ Ioc q N, f d := by
  have e : ∀ n : ℕ, Icc 1 n = Ioc 0 n := fun n =>
    Finset.ext fun x => by simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e N, e q]
  exact (Finset.sum_Ioc_consecutive f (Nat.zero_le q) hqN).symm

/-- **The concentration argument for any `V`** with `V ≥ −(Kup − 1)` on `n ≥ 1` and the
one-sided signed Selberg bound `V N log N + Σ_{d≤N} (Λ(d)/d) V ⌊N/d⌋ ≤ Cs`. -/
theorem conc_general (V : ℕ → ℝ) (hVb : ∀ n, 1 ≤ n → -(Kup - 1) ≤ V n)
    (hsel : ∀ N, 1 ≤ N → V N * Real.log N + ∑ d ∈ Icc 1 N, Λ d / d * V (N / d) ≤ Cs)
    (alpha : ℝ) (Halpha0 : 0 ≤ alpha) (N M0 : ℕ) (delta eps eta : ℝ)
    (_Hd : 0 < delta) (Heps : 0 ≤ eps) (_Heta : 0 ≤ eta) (HM0 : 1 ≤ M0) (HN : 2 * M0 ≤ N)
    (Hlim : ∀ m, M0 ≤ m → -alpha - eps < V m) (Hpeak : alpha - eta ≤ V N) :
    delta * ∑ d ∈ Icc 1 (N / M0), Λ d / d * (if -alpha + delta < V (N / d) then 1 else 0)
      ≤ (eta + eps) * Real.log N
        + (eps * Kup + (Kup - 1) * (Real.log (2 * M0) + 2 * Kup) + alpha * Kup + Cs) := by
  have HN1 : 1 ≤ N := by omega
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast HN1)
  have HKupm := Kup_sub_one_nonneg
  set q := N / M0 with hq
  have Hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have HqN : q ≤ N := Nat.div_le_self N M0
  set Q := ∑ d ∈ Icc 1 q, Λ d / d * (if -alpha + delta < V (N / d) then 1 else 0)
  set S := ∑ d ∈ Icc 1 N, Λ d / d * V (N / d)
  -- P = S + α msum N
  have HP : ∑ d ∈ Icc 1 N, Λ d / d * (V (N / d) + alpha) = S + alpha * msum N := by
    rw [msum_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  -- bulk
  have Hbulk : delta * Q - eps * msum q ≤ ∑ d ∈ Icc 1 q, Λ d / d * (V (N / d) + alpha) := by
    rw [msum_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    have hM : M0 ≤ N / d := SelbergDip.Ndiv_ge N M0 d HM0 hd.1 hd.2
    have hv := Hlim _ hM
    have hg := g_nonneg d
    split_ifs with h
    · nlinarith [mul_nonneg hg (show 0 ≤ V (N / d) + alpha - delta + eps by linarith)]
    · nlinarith [mul_nonneg hg (show 0 ≤ V (N / d) + alpha + eps by linarith)]
  -- tail
  have Htw : ∑ d ∈ Ioc q N, Λ d / (d : ℝ) = msum N - msum q := by
    rw [msum_eq, msum_eq, sum_split (fun d => Λ d / (d : ℝ)) HqN]; ring
  have Htail : -(Kup - 1) * (msum N - msum q)
      ≤ ∑ d ∈ Ioc q N, Λ d / d * (V (N / d) + alpha) := by
    rw [← Htw, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_Ioc] at hd
    have hd1 : 1 ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hv := hVb _ hd1
    nlinarith [mul_nonneg (g_nonneg d) (show 0 ≤ V (N / d) + alpha + (Kup - 1) by linarith)]
  have Hsplit := sum_split (fun d => Λ d / (d : ℝ) * (V (N / d) + alpha)) HqN
  -- Mertens and tail_ln
  have Hmt := MertensTail.mertens_tail' q N
  have Htl := SelbergDip.tail_ln N M0 HM0 HN
  have Hmert := abs_le.1 (MertensVonMangoldt.mertens_lam' N)
  have Hmq := abs_le.1 (MertensVonMangoldt.mertens_lam' q)
  have Hlqn : Real.log q ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast Hq1) (by exact_mod_cast HqN)
  have Hsel := hsel N HN1
  -- products
  have h1 : (alpha - eta) * Real.log N ≤ V N * Real.log N :=
    mul_le_mul_of_nonneg_right Hpeak hlogN
  have h2 : alpha * msum N ≤ alpha * (Real.log N + Kup) :=
    mul_le_mul_of_nonneg_left (by linarith) Halpha0
  have h3 : eps * msum q ≤ eps * (Real.log N + Kup) :=
    mul_le_mul_of_nonneg_left (by linarith) Heps
  have h4 : (Kup - 1) * (msum N - msum q) ≤ (Kup - 1) * (Real.log (2 * M0) + 2 * Kup) :=
    mul_le_mul_of_nonneg_left (by linarith) HKupm
  have hcast : ((2 * M0 : ℕ) : ℝ) = 2 * (M0 : ℝ) := by push_cast; ring
  simp only at Hsplit
  nlinarith

/-- ORACLE (definition): spectral-theory/SelbergSignedConc.v : ihi.
`[Vsig ⌊N/d⌋ > −α + δ]` as `1` or `0`. -/
noncomputable def ihi (alpha delta : ℝ) (N d : ℕ) : ℝ :=
  if -alpha + delta < Vsig (N / d) then 1 else 0

/-- ORACLE (definition): spectral-theory/SelbergSignedConc.v : ilo.
`[Vsig ⌊N/d⌋ < α − δ]` as `1` or `0`. -/
noncomputable def ilo (alpha delta : ℝ) (N d : ℕ) : ℝ :=
  if Vsig (N / d) < alpha - delta then 1 else 0

theorem hsel_pos (N : ℕ) (hN : 1 ≤ N) :
    Vsig N * Real.log N + ∑ d ∈ Icc 1 N, Λ d / d * Vsig (N / d) ≤ Cs := by
  have := (abs_le.1 (SelbergAverageSigned.selberg_average_signed N hN)).2
  unfold Cs; linarith

theorem hsel_neg (N : ℕ) (hN : 1 ≤ N) :
    -Vsig N * Real.log N + ∑ d ∈ Icc 1 N, Λ d / d * -Vsig (N / d) ≤ Cs := by
  have := (abs_le.1 (SelbergAverageSigned.selberg_average_signed N hN)).1
  have e : ∑ d ∈ Icc 1 N, Λ d / d * -Vsig (N / d) = -∑ d ∈ Icc 1 N, Λ d / d * Vsig (N / d) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
  rw [e]; unfold Cs; linarith

/-- **Peak concentration**, over mathlib's sum. -/
theorem peak_concentration_sum (alpha : ℝ) (Halpha0 : 0 ≤ alpha) (N M0 : ℕ)
    (delta eps eta : ℝ) (Hd : 0 < delta) (Heps : 0 ≤ eps) (Heta : 0 ≤ eta) (HM0 : 1 ≤ M0)
    (HN : 2 * M0 ≤ N) (Hlim : ∀ m, M0 ≤ m → -alpha - eps < Vsig m)
    (Hpeak : alpha - eta ≤ Vsig N) :
    delta * ∑ d ∈ Icc 1 (N / M0), Λ d / d * ihi alpha delta N d
      ≤ (eta + eps) * Real.log N
        + (eps * Kup + (Kup - 1) * (Real.log (2 * M0) + 2 * Kup) + alpha * Kup + Cs) :=
  conc_general Vsig Vsig_lb hsel_pos alpha Halpha0 N M0 delta eps eta Hd Heps Heta HM0 HN
    Hlim Hpeak

/-- ORACLE: spectral-theory/SelbergSignedConc.v : peak_concentration.
At a near-peak `Vsig N ≥ α − η` (with `Vsig > −α − ε` from `M₀` on), the `Λ(d)/d`-mass of
`d ≤ N/M₀` with `Vsig ⌊N/d⌋ > −α + δ`, times `δ`, is `≤ (η + ε) log N + O(1)`. -/
theorem peak_concentration (alpha : ℝ) (Halpha0 : 0 ≤ alpha) (N M0 : ℕ)
    (delta eps eta : ℝ) (Hd : 0 < delta) (Heps : 0 ≤ eps) (Heta : 0 ≤ eta) (HM0 : 1 ≤ M0)
    (HN : 2 * M0 ≤ N) (Hlim : ∀ m, M0 ≤ m → -alpha - eps < Vsig m)
    (Hpeak : alpha - eta ≤ Vsig N) :
    delta * Rls (List.range' 1 (N / M0)) (fun d => Λ d / d * ihi alpha delta N d)
      ≤ (eta + eps) * Real.log N
        + (eps * Kup + (Kup - 1) * (Real.log (2 * M0) + 2 * Kup) + alpha * Kup + Cs) := by
  rw [SelbergSum.Rls_seq]
  exact peak_concentration_sum alpha Halpha0 N M0 delta eps eta Hd Heps Heta HM0 HN Hlim Hpeak

/-- **Trough concentration**, over mathlib's sum (`conc_general` at `−Vsig`). -/
theorem trough_concentration_sum (alpha : ℝ) (Halpha0 : 0 ≤ alpha) (N M0 : ℕ)
    (delta eps eta : ℝ) (Hd : 0 < delta) (Heps : 0 ≤ eps) (Heta : 0 ≤ eta) (HM0 : 1 ≤ M0)
    (HN : 2 * M0 ≤ N) (Hlim : ∀ m, M0 ≤ m → Vsig m < alpha + eps)
    (Htrough : Vsig N ≤ -alpha + eta) :
    delta * ∑ d ∈ Icc 1 (N / M0), Λ d / d * ilo alpha delta N d
      ≤ (eta + eps) * Real.log N
        + (eps * Kup + (Kup - 1) * (Real.log (2 * M0) + 2 * Kup) + alpha * Kup + Cs) := by
  have h := conc_general (fun n => -Vsig n) (fun n hn => by linarith [Vsig_ub n hn]) hsel_neg
    alpha Halpha0 N M0 delta eps eta Hd Heps Heta HM0 HN
    (fun m hm => by linarith [Hlim m hm]) (by linarith)
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold ilo
  congr 1
  exact if_congr ⟨fun h => by linarith, fun h => by linarith⟩ rfl rfl

/-- ORACLE: spectral-theory/SelbergSignedConc.v : trough_concentration.
The mirror: at a near-trough `Vsig N ≤ −α + η` (with `Vsig < α + ε` from `M₀` on), the
`Λ(d)/d`-mass with `Vsig ⌊N/d⌋ < α − δ`, times `δ`, is `≤ (η + ε) log N + O(1)`. -/
theorem trough_concentration (alpha : ℝ) (Halpha0 : 0 ≤ alpha) (N M0 : ℕ)
    (delta eps eta : ℝ) (Hd : 0 < delta) (Heps : 0 ≤ eps) (Heta : 0 ≤ eta) (HM0 : 1 ≤ M0)
    (HN : 2 * M0 ≤ N) (Hlim : ∀ m, M0 ≤ m → Vsig m < alpha + eps)
    (Htrough : Vsig N ≤ -alpha + eta) :
    delta * Rls (List.range' 1 (N / M0)) (fun d => Λ d / d * ilo alpha delta N d)
      ≤ (eta + eps) * Real.log N
        + (eps * Kup + (Kup - 1) * (Real.log (2 * M0) + 2 * Kup) + alpha * Kup + Cs) := by
  rw [SelbergSum.Rls_seq]
  exact trough_concentration_sum alpha Halpha0 N M0 delta eps eta Hd Heps Heta HM0 HN Hlim
    Htrough

/-- **The hypotheses are satisfiable.** At `α = 0`, for every `ε, η > 0` there is `M₀ ≥ 1`
with `Vsig m > −ε` for all `m ≥ M₀` and `Vsig N ≥ −η` for all `N ≥ M₀` (PNT, `Vsig → 0`). -/
theorem peak_hyps_eventually (eps eta : ℝ) (Heps : 0 < eps) (Heta : 0 < eta) :
    ∃ M0 : ℕ, 1 ≤ M0 ∧ (∀ m, M0 ≤ m → -0 - eps < Vsig m) ∧ ∀ N, M0 ≤ N → 0 - eta ≤ Vsig N := by
  have h := SelbergSignedExtremes.Vsig_tendsto_zero
  obtain ⟨A, hA⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (neg_lt_zero.2 Heps)))
  obtain ⟨B, hB⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (neg_lt_zero.2 Heta)))
  refine ⟨max (max A B) 1, le_max_right _ _, fun m hm => ?_, fun N hN => ?_⟩
  · have := hA m (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm); linarith
  · have := hB N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN); linarith

end TDLean.Spectral.SelbergSignedConc
