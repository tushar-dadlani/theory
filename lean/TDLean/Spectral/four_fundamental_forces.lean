/-
  TDLean.Spectral.four_fundamental_forces

  ORACLE: physics/four_fundamental_forces.v

  What the Rocq file proves. Four statements about the finite tables of `OddTower.v` and one
  definition:
  * `level3_no_force`: `field3` is associative (= `OddTower.level3_flat`);
  * `force_is_curvature`: `metric5` is not associative at `(X, H, O)` (= `level5_curved`);
  * `gravity_absorbs`: `M` is a left zero of `metric5` (= `level5_singularity`);
  * `has_mass_gap s κ := κ > 0 ∧ ∀ n, s n ≥ κ` for `s : ℕ → ℕ`, and `force_quantum`: the
    constant sequence `1` has it with `κ = 1`.

  mathlib identification. `has_mass_gap s κ` for `κ > 0` says `κ` is a lower bound of the range
  of `s` (`has_mass_gap_iff`); the largest such `κ`, when `s` is never `0`, is the minimum
  value of `s` (`has_mass_gap_min`).

  Findings. Nothing here is about forces, gravity, curvature or a mass gap. The file has no
  operator or spectrum beyond an arbitrary function `ℕ → ℕ`, and only three of the "four
  forces" receive a statement, each a restatement of an `OddTower` table check.
  `force_quantum` is a statement about a constant sequence. Note `has_mass_gap s κ` holds for
  some `κ` iff `s` never takes the value `0` (`exists_has_mass_gap_iff`).
  Axioms: subsets of `propext`, `Classical.choice`, `Quot.sound`; `force_quantum` uses none.
-/
import TDLean.Spectral.OddTower
import Mathlib.Order.Bounds.Basic

namespace TDLean.Spectral.four_fundamental_forces

open TDLean.Spectral.OddTower OddTower.Sym3 OddTower.Sym5

/-- ORACLE (definition): physics/four_fundamental_forces.v : has_mass_gap. `κ > 0` and every
value of `s` is at least `κ`. -/
def has_mass_gap (spectrum : ℕ → ℕ) (kappa : ℕ) : Prop :=
  kappa > 0 ∧ ∀ n, spectrum n ≥ kappa

/-- ORACLE: physics/four_fundamental_forces.v : level3_no_force. `field3` is associative
(`OddTower.level3_flat`). -/
theorem level3_no_force (a b c : Sym3) : field3 (field3 a b) c = field3 a (field3 b c) :=
  level3_flat a b c

/-- ORACLE: physics/four_fundamental_forces.v : force_is_curvature. `metric5` is not
associative at `(X, H, O)` (`OddTower.level5_curved`). -/
theorem force_is_curvature : metric5 (metric5 X H) O ≠ metric5 X (metric5 H O) :=
  level5_curved

/-- ORACLE: physics/four_fundamental_forces.v : gravity_absorbs. `M` is a left zero of
`metric5` (`OddTower.level5_singularity`). -/
theorem gravity_absorbs (s : Sym5) : metric5 M s = M :=
  level5_singularity s

/-- ORACLE: physics/four_fundamental_forces.v : force_quantum. The constant sequence `1` has
`has_mass_gap` with `κ = 1`. -/
theorem force_quantum : has_mass_gap (fun _ => 1) 1 :=
  ⟨Nat.one_pos, fun _ => le_rfl⟩

/-- `has_mass_gap s κ` is `0 < κ` and `κ` a lower bound of the range of `s`. -/
theorem has_mass_gap_iff (s : ℕ → ℕ) (κ : ℕ) :
    has_mass_gap s κ ↔ 0 < κ ∧ κ ∈ lowerBounds (Set.range s) := by
  simp only [has_mass_gap, lowerBounds, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, Set.mem_setOf_eq, ge_iff_le, gt_iff_lt]

/-- Some `κ` works iff `s` never vanishes. -/
theorem exists_has_mass_gap_iff (s : ℕ → ℕ) :
    (∃ κ, has_mass_gap s κ) ↔ ∀ n, s n ≠ 0 := by
  constructor
  · rintro ⟨κ, hκ, h⟩ n hn
    have := h n
    omega
  · intro h
    exact ⟨1, Nat.one_pos, fun n => Nat.one_le_iff_ne_zero.2 (h n)⟩

/-- If `s` never vanishes, the minimum value `s n₀` of `s` has `has_mass_gap`, and every
`κ` with `has_mass_gap s κ` is at most it. -/
theorem has_mass_gap_min (s : ℕ → ℕ) (h : ∀ n, s n ≠ 0) :
    ∃ n₀, has_mass_gap s (s n₀) ∧ ∀ κ, has_mass_gap s κ → κ ≤ s n₀ := by
  classical
  have hne : ∃ v, v ∈ Set.range s := ⟨s 0, 0, rfl⟩
  obtain ⟨n₀, hn₀⟩ := Nat.find_spec hne
  refine ⟨n₀, ⟨Nat.pos_of_ne_zero (h n₀), fun n => ?_⟩, fun κ hκ => hκ.2 n₀⟩
  rw [hn₀]
  exact Nat.find_min' hne ⟨n, rfl⟩

end TDLean.Spectral.four_fundamental_forces
