/-
  TDLean.Spectral.PsiAsymp

  ORACLE: spectral-theory/PsiAsymp.v

  WHAT THE ROCQ FILE PROVES. With `Vrem n = |ψ(n) − n|/n` (`SelbergAverage.Vrem`):
  * `Vrem_bound_all`: `Vrem n ≤ Kup − 1` for every `n` (including `n = 0`);
  * `Vrem_cv0`: `is_limsup Vrem 0 → Vrem → 0`;
  * `psi_asymp_cv`: `Vrem → 0 → ψ(N)/N → 1` (via `|ψ(n)/n − 1| = Vrem n`, `n ≥ 1`);
  * `psi_asymp_of_avg_below`: `(∀ L, is_limsup Vrem L → avg_below L) → ψ(N)/N → 1`;
  * `pnt_of_avg_below`: the same hypothesis `→ π(N)/(N/ln N) → 1`.
  All five are ported with the same statements, `Un_cv` read as `Tendsto`
  (`CoqReals.Un_cv_iff`, exact); `_coq` forms give the literal `Un_cv`.

  FINDINGS. The two theorems are VACUOUS: their hypothesis is false. `limsup Vrem = 0`
  (`SelbergCollapse.Vrem_is_limsup_zero`) while `avg_below 0` fails (the weighted sum is
  `≥ 0`, `SelbergCollapse.not_avg_below_of_nonpos`); `not_avg_below_hyp` proves the negation.
  (Already `selberg_collapse`, which this file uses, has contradictory hypotheses,
  `SelbergCollapse.collapse_hyps_inconsistent`.) So the header's "the entire PNT modulo the
  one lemma `avg_below (limsup Vrem)`" is a reduction to a false lemma. `Vrem_bound_all`,
  `Vrem_cv0`, `psi_asymp_cv` are true and non-vacuous.

  THE CONCLUSIONS ARE THEOREMS HERE. The repository proves `ψ(x)/x → 1` unconditionally
  (`TDLean.PNT.tendsto_psi`). `psi_asymp` runs the file's own chain from the true input:
  `Vrem_is_limsup_zero ⟹ Vrem_cv0 ⟹ psi_asymp_cv`; `pnt` is `π(N)/(N/ln N) → 1` with no
  hypothesis (via `PNTConditional.pi_asymp_of_psi`). `psi_asymp_iff` (beyond Rocq): the
  bridge is an equivalence, `Vrem → 0 ↔ ψ(N)/N → 1`; `Vrem_cv0_iff`: `is_limsup Vrem 0 ↔
  Vrem → 0`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergCollapse
import TDLean.Spectral.PNTConditional

namespace TDLean.Spectral.PsiAsymp

open Filter Topology
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.SelbergEndgame (Rem)
open TDLean.Spectral.SelbergAverage (Vrem Vrem_nonneg)
open TDLean.Spectral.LimSup (is_limsup)
open TDLean.Spectral.SelbergCollapse (avg_below)
open TDLean.Spectral.PrimePowerReindex (pi_count)

/-- ORACLE: spectral-theory/PsiAsymp.v : Vrem_bound_all.
`Vrem n ≤ Kup − 1` for every `n` (`Vrem 0 = 0`). -/
theorem Vrem_bound_all (n : ℕ) : Vrem n ≤ Kup - 1 :=
  SelbergAverage.Vrem_bound_all n

/-- ORACLE: spectral-theory/PsiAsymp.v : Vrem_cv0. `limsup Vrem = 0 ⟹ Vrem → 0`. -/
theorem Vrem_cv0 (H : is_limsup Vrem 0) : Tendsto Vrem atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨N0, HN0⟩ := H.1 eps heps
  refine ⟨N0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Vrem_nonneg n)]
  simpa using HN0 n hn

/-- The bridge: `|ψ(n)/n − 1| = Vrem n` for `n ≥ 1`. -/
theorem abs_psi_div_sub_one (n : ℕ) (hn : 1 ≤ n) : |psi n / n - 1| = Vrem n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Vrem, Rem, ← abs_of_pos hn0, ← abs_div, abs_of_pos hn0, sub_div, div_self hn0.ne']

/-- ORACLE: spectral-theory/PsiAsymp.v : psi_asymp_cv. `Vrem → 0 ⟹ ψ(N)/N → 1`. -/
theorem psi_asymp_cv (H : Tendsto Vrem atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => psi N / N) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.dist_eq, abs_psi_div_sub_one n hn]

/-- **Beyond Rocq.** The bridge is an equivalence: `Vrem → 0 ↔ ψ(N)/N → 1`. -/
theorem psi_asymp_iff :
    Tendsto Vrem atTop (𝓝 0) ↔ Tendsto (fun N : ℕ => psi N / N) atTop (𝓝 1) := by
  refine ⟨psi_asymp_cv, fun H => ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.dist_eq, abs_psi_div_sub_one n hn]

/-- **Beyond Rocq.** `is_limsup Vrem 0 ↔ Vrem → 0` (`Vrem ≥ 0`). -/
theorem Vrem_cv0_iff : is_limsup Vrem 0 ↔ Tendsto Vrem atTop (𝓝 0) := by
  refine ⟨Vrem_cv0, fun H => ⟨fun eps heps => ?_, fun eps heps N => ⟨N, le_rfl, ?_⟩⟩⟩
  · obtain ⟨N0, HN0⟩ := Metric.tendsto_atTop.1 H eps heps
    refine ⟨N0, fun n hn => ?_⟩
    have := HN0 n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Vrem_nonneg n)] at this
    linarith
  · linarith [Vrem_nonneg N]

/-- ORACLE: spectral-theory/PsiAsymp.v : psi_asymp_of_avg_below.
`(∀ L, is_limsup Vrem L → avg_below L) ⟹ ψ(N)/N → 1`. **Vacuous**: the hypothesis is false
(`not_avg_below_hyp`); the conclusion holds outright (`psi_asymp`). -/
theorem psi_asymp_of_avg_below (Hdens : ∀ L, is_limsup Vrem L → avg_below L) :
    Tendsto (fun N : ℕ => psi N / N) atTop (𝓝 1) := by
  have Hlb : ∃ m, ∀ n, m ≤ Vrem n := ⟨0, Vrem_nonneg⟩
  have Hub : ∃ M, ∀ n, Vrem n ≤ M := ⟨Kup - 1, Vrem_bound_all⟩
  obtain ⟨L, HL⟩ := LimSup.limsup_exists Vrem Hlb Hub
  have HL0 : L = 0 := SelbergCollapse.selberg_collapse L HL (Hdens L HL)
  subst HL0
  exact psi_asymp_cv (Vrem_cv0 HL)

/-- ORACLE: spectral-theory/PsiAsymp.v : pnt_of_avg_below.
`(∀ L, is_limsup Vrem L → avg_below L) ⟹ π(N)/(N/ln N) → 1`. **Vacuous** (hypothesis false,
`not_avg_below_hyp`); the conclusion is `pnt`. -/
theorem pnt_of_avg_below (Hdens : ∀ L, is_limsup Vrem L → avg_below L) :
    Tendsto (fun N : ℕ => pi_count N / (N / Real.log N)) atTop (𝓝 1) :=
  PNTConditional.pi_asymp_of_psi (psi_asymp_of_avg_below Hdens)

/-- `psi_asymp_of_avg_below` with Rocq's literal `Un_cv`. -/
theorem psi_asymp_of_avg_below_coq (Hdens : ∀ L, is_limsup Vrem L → avg_below L) :
    CoqReals.Un_cv (fun N => psi N / N) 1 :=
  (CoqReals.Un_cv_iff _ _).2 (psi_asymp_of_avg_below Hdens)

/-- `pnt_of_avg_below` with Rocq's literal `Un_cv`. -/
theorem pnt_of_avg_below_coq (Hdens : ∀ L, is_limsup Vrem L → avg_below L) :
    CoqReals.Un_cv (fun N => pi_count N / (N / Real.log N)) 1 :=
  (CoqReals.Un_cv_iff _ _).2 (pnt_of_avg_below Hdens)

/-! ## The hypothesis is false; the conclusions are theorems -/

/-- **Finding.** The hypothesis of `psi_asymp_of_avg_below` / `pnt_of_avg_below` is false:
`limsup Vrem = 0` but `avg_below 0` fails. -/
theorem not_avg_below_hyp : ¬ ∀ L, is_limsup Vrem L → avg_below L := fun H =>
  SelbergCollapse.not_avg_below_of_nonpos 0 le_rfl
    (H 0 SelbergCollapse.Vrem_is_limsup_zero)

/-- `limsup Vrem = 0` (the PNT, `TDLean.PNT.tendsto_psi`), as Rocq's `is_limsup`. -/
theorem Vrem_is_limsup_zero : is_limsup Vrem 0 := SelbergCollapse.Vrem_is_limsup_zero

/-- **`ψ(N)/N → 1`, unconditionally**: the file's chain `Vrem_cv0 ⟹ psi_asymp_cv` fed the
true input `limsup Vrem = 0` instead of the false `avg_below` hypothesis. -/
theorem psi_asymp : Tendsto (fun N : ℕ => psi N / N) atTop (𝓝 1) :=
  psi_asymp_cv (Vrem_cv0 Vrem_is_limsup_zero)

/-- **The prime number theorem** `π(N)/(N/ln N) → 1`, no hypothesis. -/
theorem pnt : Tendsto (fun N : ℕ => pi_count N / (N / Real.log N)) atTop (𝓝 1) :=
  PNTConditional.pi_asymp_of_psi psi_asymp

/-- `psi_asymp` for the repository's real-variable `TDLean.PNT.psi`, along the integers. -/
theorem psi_asymp_PNT :
    Tendsto (fun N : ℕ => TDLean.PNT.psi N / N) atTop (𝓝 1) := by
  simpa [Chebyshev.psi_eq_PNT_psi] using psi_asymp

end TDLean.Spectral.PsiAsymp
