/-
  TDLean.Symbols.CoqCover43 -- unnamed results of `03-symbol-triangle/TripleInvariant.v`.

  Four strata with depths `0, 1/2, 1/3, 1`, the sequence `F_gap n = 1/(n+1)`, and
  `cause_stratum = observer_stratum = GaugeCirc` by definition. Ported verbatim over ℝ: PORTED.
  Honest note: `cause_equals_observer` holds by `rfl` (both are defined to be `GaugeCirc`); the
  "independence" and "three kinds of information" results are conjunctions of the facts above.
  The "effect zone" `(0, 1/3)` contains no stratum but every `F_gap n` with `n ≥ 3`.

  Tier: L1.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace TDLean.Symbols.CoqCover43

/-- ORACLE: 03-symbol-triangle/TripleInvariant.v : Stratum, verbatim. -/
inductive Stratum | WholeS3 | CliffordT | GaugeCirc | DiscPoint
  deriving DecidableEq

open Stratum

/-- ORACLE: TripleInvariant.v : stratum_depth, verbatim. -/
noncomputable def depth : Stratum → ℝ
  | WholeS3 => 0 | CliffordT => 1 / 2 | GaugeCirc => 1 / 3 | DiscPoint => 1

/-- ORACLE: TripleInvariant.v : F_gap, verbatim. -/
noncomputable def fGap (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- ORACLE: TripleInvariant.v : matches, verbatim. -/
def Matches (r : ℝ) (s : Stratum) : Prop := r = depth s

/-- ORACLE: TripleInvariant.v : cause_stratum, observer_stratum (both `GaugeCirc`). -/
def causeStratum : Stratum := GaugeCirc
def observerStratum : Stratum := GaugeCirc

/-- ORACLE: TripleInvariant.v : GodelTriple, verbatim. -/
structure GodelTriple where
  cause : Stratum
  observer : Stratum
  effect : ℝ × ℝ

/-- ORACLE: TripleInvariant.v : godel_triple, verbatim. -/
noncomputable def godelTriple : GodelTriple := ⟨GaugeCirc, GaugeCirc, (0, 1 / 3)⟩

theorem fGap_pos (n : ℕ) : 0 < fGap n := by unfold fGap; positivity

/-- ORACLE: 03-symbol-triangle/TripleInvariant.v : frac_bound -/
theorem frac_bound (n : ℕ) (hn : 3 ≤ n) : fGap n ≤ 1 / 4 := by
  unfold fGap
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- ORACLE: 03-symbol-triangle/TripleInvariant.v : cause_was_matched cause_depth observer_at_boundary cause_equals_observer -/
theorem cause_facts :
    Matches (fGap 2) causeStratum ∧ depth causeStratum = 1 / 3 ∧ depth observerStratum = 1 / 3 ∧
      causeStratum = observerStratum := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [Matches, fGap, causeStratum, depth]; norm_num

/-- ORACLE: 03-symbol-triangle/TripleInvariant.v : cause_is_last_match -/
theorem cause_is_last_match (n : ℕ) (hn : 3 ≤ n) (s : Stratum) : ¬ Matches (fGap n) s := by
  have h1 := frac_bound n hn
  have h2 := fGap_pos n
  unfold Matches
  cases s <;> simp only [depth] <;> intro h <;> rw [h] at h1 h2 <;> linarith

/-- ORACLE: 03-symbol-triangle/TripleInvariant.v : observer_unique -/
theorem observer_unique (s : Stratum) (h : depth s = 1 / 3) : s = observerStratum := by
  cases s <;> simp only [depth] at h <;> first | rfl | norm_num at h

/-- ORACLE: 03-symbol-triangle/TripleInvariant.v : observer_seals_zone -/
theorem observer_seals_zone (s : Stratum) (h : 0 < depth s) : depth s ≥ 1 / 3 := by
  cases s <;> simp only [depth] at h ⊢ <;> linarith

/-- ORACLE: 03-symbol-triangle/TripleInvariant.v : effect_zone_empty -/
theorem effect_zone_empty (s : Stratum) : ¬ (0 < depth s ∧ depth s < 1 / 3) := by
  cases s <;> simp only [depth] <;> norm_num

/-- ORACLE: 03-symbol-triangle/TripleInvariant.v : observer_is_infimum_of_positive_strata -/
theorem observer_is_infimum :
    depth observerStratum = 1 / 3 ∧
    (∀ s, 0 < depth s → depth observerStratum ≤ depth s) ∧
    (∀ r, (∀ s, 0 < depth s → r ≤ depth s) → r ≤ depth observerStratum) :=
  ⟨rfl, fun s h => observer_seals_zone s h,
   fun r h => h GaugeCirc (by simp only [depth]; norm_num)⟩

/-- ORACLE: 03-symbol-triangle/TripleInvariant.v : effect_tower_in_zone -/
theorem effect_tower_in_zone (n : ℕ) (hn : 3 ≤ n) : 0 < fGap n ∧ fGap n < 1 / 3 :=
  ⟨fGap_pos n, by linarith [frac_bound n hn]⟩

/-- ORACLE: 03-symbol-triangle/TripleInvariant.v : effect_zone_bounds -/
theorem effect_zone_bounds (r : ℝ) :
    (0 < r ∧ r < 1 / 3) ↔ (r > 0 ∧ r < depth observerStratum) := Iff.rfl

/-- ORACLE: 03-symbol-triangle/TripleInvariant.v : cause_observes_its_own_effect triple_independence godel_triple_master triple_has_three_distinct_kinds_of_information
  The four conjunctions of the facts above. -/
theorem triple_conjunctions :
    (depth causeStratum = 1 / 3 ∧ (∀ s, depth s = 1 / 3 → s = causeStratum) ∧
      (∀ s, ¬ (0 < depth s ∧ depth s < depth causeStratum)) ∧
      (∀ n, 3 ≤ n → 0 < fGap n ∧ fGap n < depth causeStratum)) ∧
    ((∃ n, Matches (fGap n) causeStratum) ∧ (∃! s, depth s = 1 / 3) ∧
      (∀ s, ¬ (0 < depth s ∧ depth s < depth observerStratum))) ∧
    (Matches (fGap 2) godelTriple.cause ∧ (∀ n, 3 ≤ n → ∀ s, ¬ Matches (fGap n) s) ∧
      depth godelTriple.observer = 1 / 3 ∧ (∀ s, depth s = 1 / 3 → s = godelTriple.observer) ∧
      (∀ s, 0 < depth s → depth s ≥ 1 / 3) ∧
      (∀ s, ¬ (godelTriple.effect.1 < depth s ∧ depth s < godelTriple.effect.2)) ∧
      (∀ n, 3 ≤ n → godelTriple.effect.1 < fGap n ∧ fGap n < godelTriple.effect.2) ∧
      godelTriple.cause = godelTriple.observer ∧ depth godelTriple.cause = godelTriple.effect.2) ∧
    ((∃ n, Matches (fGap n) godelTriple.cause) ∧ (∃! s, s = godelTriple.observer) ∧
      (∀ s, ¬ (godelTriple.effect.1 < depth s ∧ depth s < godelTriple.effect.2))) :=
  ⟨⟨rfl, observer_unique, effect_zone_empty, effect_tower_in_zone⟩,
   ⟨⟨2, cause_facts.1⟩, ⟨GaugeCirc, rfl, fun s h => observer_unique s h⟩, effect_zone_empty⟩,
   ⟨cause_facts.1, cause_is_last_match, rfl, observer_unique, observer_seals_zone,
    effect_zone_empty, effect_tower_in_zone, rfl, rfl⟩,
   ⟨⟨2, cause_facts.1⟩, ⟨GaugeCirc, rfl, fun _ h => h⟩, effect_zone_empty⟩⟩

end TDLean.Symbols.CoqCover43
