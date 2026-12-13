/-
  TDLean.Foundations.CoqCover8 -- unnamed results of `00-foundations/` (part F3b): the
  real-valued files `PhilosopherGap.v` and `active_region_polynomial.v`.

  Dispositions of the rest: `docs/migration/dispositions/00-foundations.tsv`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import TDLean.Synthesis.Cores

namespace TDLean.Foundations.CoqCover8

open TDLean.Synthesis.Cores

/-! ## `PhilosopherGap.v` -- `F_gap n = 1/(n+1)` is `Cores.fGap` -/

/-- ORACLE: 00-foundations/PhilosopherGap.v : cause_zone, verbatim. -/
def CauseZone (r : ℝ) : Prop := 0 < r ∧ r < 1 / 3
/-- ORACLE: 00-foundations/PhilosopherGap.v : effect_zone, verbatim. -/
def EffectZone (r : ℝ) : Prop := 1 / 3 ≤ r ∧ r ≤ 1

/-- ORACLE: 00-foundations/PhilosopherGap.v : F_gap_always_positive gap_never_zero -/
theorem F_gap_always_positive (n : ℕ) : fGap n > 0 ∧ fGap n ≠ 0 :=
  ⟨fGap_pos n, (fGap_pos n).ne'⟩

/-- `philosopher_position n` is `F_gap n` by definition.
  ORACLE: 00-foundations/PhilosopherGap.v : F_gap_enters_cause_zone philosopher_in_cause_zone -/
theorem F_gap_enters_cause_zone (n : ℕ) (h : n ≥ 3) : CauseZone (fGap n) :=
  ⟨fGap_pos n, (fGap_lt_third_iff n).2 h⟩

/-- The two zones are disjoint; every "unreachability" theorem of the file is this, applied
  to the coordinate field of a record whose other field says it lies in the effect zone.
  ORACLE: 00-foundations/PhilosopherGap.v : scaling_cannot_cross_gap gap_unreachable_from_math math_cannot_see_own_kernel ai_cannot_reach_gap -/
theorem scaling_cannot_cross_gap (r : ℝ) (h : EffectZone r) : ¬ CauseZone r :=
  fun h' => absurd h.1 (not_le.2 h'.2)

/-- ORACLE: 00-foundations/PhilosopherGap.v : math_above_cause_zone -/
theorem math_above_cause_zone :
    EffectZone (1 / 3) ∧ EffectZone (1 / 2) ∧ ∀ r, CauseZone r → r < 1 / 3 :=
  ⟨⟨le_refl _, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun _ h => h.2⟩

/-- ORACLE: 00-foundations/PhilosopherGap.v : philosopher_unreachable_from_stratum -/
theorem philosopher_unreachable_from_stratum (s : ℝ) (hs : EffectZone s) (n : ℕ) (h : n ≥ 3) :
    s ≠ fGap n := fun he => scaling_cannot_cross_gap s hs (he ▸ F_gap_enters_cause_zone n h)

/-- `can_see_kernel c F` is `c < 1/3 ∧ kernel nonempty`.
  ORACLE: 00-foundations/PhilosopherGap.v : philosopher_sees_kernel -/
theorem philosopher_sees_kernel (n : ℕ) (K : ℕ → Prop) (h : n ≥ 3) (hk : ∃ p, K p) :
    fGap n < 1 / 3 ∧ ∃ p, K p :=
  ⟨(fGap_lt_third_iff n).2 h, hk⟩

/-- The master theorem, without its clause 6 (a record repackaging, `∃ G, G.value = x`).
  ORACLE: 00-foundations/PhilosopherGap.v : PHILOSOPHER_GAP -/
theorem PHILOSOPHER_GAP :
    (∀ n, fGap n > 0) ∧ (∀ n, n ≥ 3 → CauseZone (fGap n)) ∧
    (EffectZone (1 / 3) ∧ EffectZone (1 / 2)) ∧ (∀ r, EffectZone r → ¬ CauseZone r) ∧
    (∀ n (K : ℕ → Prop), n ≥ 3 → (∃ p, K p) → fGap n < 1 / 3 ∧ ∃ p, K p) :=
  ⟨fGap_pos, F_gap_enters_cause_zone, ⟨math_above_cause_zone.1, math_above_cause_zone.2.1⟩,
   scaling_cannot_cross_gap, philosopher_sees_kernel⟩

/-! ## `active_region_polynomial.v` -/

open Real

/-- ORACLE: 00-foundations/active_region_polynomial.v : phi_r_gt_1 log_phi_pos -/
theorem phi_r_gt_1 : goldenRatio > 1 ∧ 0 < Real.log goldenRatio :=
  ⟨one_lt_goldenRatio, Real.log_pos one_lt_goldenRatio⟩

/-- ORACLE: 00-foundations/active_region_polynomial.v : phi_exponent_pos -/
theorem phi_exponent_pos : 0 < Real.log goldenRatio / Real.log 2 :=
  div_pos (Real.log_pos one_lt_goldenRatio) (Real.log_pos (by norm_num))

/-- `φ ^ (ln n / ln φ) = n`. ORACLE: 00-foundations/active_region_polynomial.v : phi_k_equals_n -/
theorem phi_k_equals_n (n : ℕ) (hn : 1 ≤ n) :
    goldenRatio ^ (Real.log n / Real.log goldenRatio) = (n : ℝ) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : Real.log goldenRatio ≠ 0 := (Real.log_pos one_lt_goldenRatio).ne'
  rw [Real.rpow_def_of_pos goldenRatio_pos, mul_div_cancel₀ _ hl, Real.exp_log hpos]

/-- The Admitted limit `(1/2)^(1/n) → 1`, in the file's ε–N form.
  ORACLE: 00-foundations/active_region_polynomial.v : half_to_one_over_n -/
theorem half_to_one_over_n (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |(1 / 2 : ℝ) ^ (1 / (n : ℝ)) - 1| < ε := by
  have hc : Continuous fun t : ℝ => (1 / 2 : ℝ) ^ t :=
    Real.continuous_const_rpow (by norm_num)
  have h0 : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h := (hc.tendsto 0).comp h0
  rw [Real.rpow_zero] at h
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h ε hε
  exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩

end TDLean.Foundations.CoqCover8
