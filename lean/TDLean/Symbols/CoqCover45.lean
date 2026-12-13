/-
  TDLean.Symbols.CoqCover45 -- unnamed results of `03-symbol-triangle/TripleConnection.v`.

  `Depth` is `(0, 1] ∩ ℚ` (`Packages.GHS.Depth`, from `packages/GHS/Triple.v`); the file embeds
  it into ℝ, where `affine_interval = (0, 1]`, `projective_interval = [0, 1]` and
  `vanishing_point = 0` (`number-systems/GeometryInterval.v`, transcribed here). Every result is
  "a depth lies in `(0, 1]`" or "`1/(n+1) → 0`": PORTED. Rocq's `tower : positive → Depth` is
  `1/(n+1)`; `Packages.GHS.tower n` is `1/(n+2)`, i.e. Rocq's `tower (n+1)`.
  Honest note: `effect_zone_is_affine`/`cause_zone_is_affine` never use their zone hypothesis
  (every depth is affine), and `ground_is_vanishing` is the conjunction `0 = 0`, the limit, and
  `0 ∉ (0, 1]`.

  Tier: L1.
-/
import TDLean.Packages.GHS
import Mathlib.Data.Real.Archimedean

namespace TDLean.Symbols.CoqCover45

open TDLean.Packages.GHS (Depth tower Triple)

/-- ORACLE: number-systems/QInterval.v : q_in_interval, verbatim. -/
def QIn (q : ℚ) : Prop := 0 < q ∧ q ≤ 1
/-- ORACLE: number-systems/GeometryInterval.v : affine_interval, verbatim. -/
def Affine (x : ℝ) : Prop := 0 < x ∧ x ≤ 1
/-- ORACLE: number-systems/GeometryInterval.v : projective_interval, verbatim. -/
def Projective (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1
/-- ORACLE: number-systems/GeometryInterval.v : vanishing_point, verbatim. -/
def vanishingPoint : ℝ := 0

/-- ORACLE: packages/GHS/Triple.v : disc_point clifford_t gauge_circ -/
def discPoint : Depth := ⟨1, by norm_num, le_rfl⟩
def cliffordT : Depth := ⟨1 / 2, by norm_num, by norm_num⟩
def gaugeCirc : Depth := ⟨1 / 3, by norm_num, by norm_num⟩

/-- ORACLE: packages/GHS/Triple.v : canonical_triple (Rocq's `canonical_triple (n+1)`). -/
def canonicalTriple (n : ℕ) : Triple := ⟨discPoint, tower n, tower n, (tower n).2.2, rfl⟩

/-- ORACLE: 03-symbol-triangle/TripleConnection.v : depth_satisfies_q_in_interval disc_point_in_interval clifford_in_interval gauge_in_interval depth_embeds_in_affine depth_is_never_vanishing Q2R_tower_pos tower_never_reaches_vanishing effect_zone_is_affine cause_zone_is_affine
  Every depth lies in `(0, 1]` and so is not `0`. The zone statements hold for every depth
  (their hypotheses are not needed). -/
theorem depth_facts :
    (∀ d : Depth, QIn d.1) ∧ QIn discPoint.1 ∧ QIn cliffordT.1 ∧ QIn gaugeCirc.1 ∧
    (∀ d : Depth, Affine (d.1 : ℝ)) ∧ (∀ d : Depth, (d.1 : ℝ) ≠ vanishingPoint) ∧
    (∀ n, ((tower n).1 : ℝ) > 0) ∧ (∀ n, ((tower n).1 : ℝ) ≠ vanishingPoint) ∧
    (∀ (t : Triple) (d : Depth), t.observer.1 ≤ d.1 → Affine (d.1 : ℝ)) ∧
    (∀ (t : Triple) (d : Depth), d.1 < t.observer.1 → Affine (d.1 : ℝ)) := by
  have aff : ∀ d : Depth, Affine (d.1 : ℝ) := fun d =>
    ⟨by exact_mod_cast d.2.1, by exact_mod_cast d.2.2⟩
  have nv : ∀ d : Depth, (d.1 : ℝ) ≠ vanishingPoint := fun d h =>
    (ne_of_gt (aff d).1) (by rw [h]; rfl)
  exact ⟨fun d => d.2, discPoint.2, cliffordT.2, gaugeCirc.2, aff, nv,
    fun n => (aff (tower n)).1, fun n => nv (tower n), fun _ d _ => aff d, fun _ d _ => aff d⟩

/-- ORACLE: 03-symbol-triangle/TripleConnection.v : tower_approaches_vanishing -/
theorem tower_approaches_vanishing (ε : ℝ) (hε : ε > 0) : ∃ n, ((tower n).1 : ℝ) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n, ?_⟩
  have : ((tower n).1 : ℝ) = 1 / ((n : ℝ) + 2) := by
    simp [tower]
  rw [this]
  calc 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ < ε := hn

/-- ORACLE: 03-symbol-triangle/TripleConnection.v : all_depths_are_affine_not_projective_boundary ground_is_vanishing observer_limit_is_vanishing -/
theorem vanishing_facts :
    ((∀ d : Depth, Affine (d.1 : ℝ)) ∧ ¬ Affine vanishingPoint ∧ Projective vanishingPoint) ∧
    (vanishingPoint = 0 ∧ (∀ ε : ℝ, ε > 0 → ∃ n, ((tower n).1 : ℝ) < ε) ∧
      ¬ Affine vanishingPoint) ∧
    (∀ ε : ℝ, ε > 0 → ∃ n, ((canonicalTriple n).observer.1 : ℝ) < ε ∧
      ((canonicalTriple n).observer.1 : ℝ) > 0) := by
  have na : ¬ Affine vanishingPoint := fun h => lt_irrefl _ h.1
  refine ⟨⟨depth_facts.2.2.2.2.1, na, ⟨le_rfl, zero_le_one⟩⟩,
    ⟨rfl, tower_approaches_vanishing, na⟩, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := tower_approaches_vanishing ε hε
  exact ⟨n, hn, depth_facts.2.2.2.2.2.2.1 n⟩

end TDLean.Symbols.CoqCover45
