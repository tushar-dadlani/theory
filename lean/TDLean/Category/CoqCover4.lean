/-
  TDLean.Category.CoqCover4 -- the unnamed results of `category-topos/Limit.v` and
  `category-topos/Limit2.v` (phase 2 of the Coq migration).

  * Both files: a four-step "Hopf descent" `S³ → T_C → S¹ → point` that is a hand-written
    successor table (no geometry), and `F_level n = 1 − 1/(n+1)` (`FormalTower.Flevel`),
    whose facts are restated from `FormalTower.F_level_facts`.
  * `Limit.v`'s `G_const` axioms are inconsistent (`FormalTower.limit_axioms_inconsistent`);
    `G_gap_in_unreachable`, `omega_theorem`, `G_post_geometric`, `recursive_layer_structure`
    rest on them and are NOT-PORTED. Their `G`-free parts are covered here.
  * `Limit2.v` says the two towers "touch at exactly two points" (`n = 1, 2`) and "no
    correspondence holds for `n = 0`". That is false: `F_gap 0 = 1 = stratum_depth DiscPoint`.
    The exact set of touching pairs is `{(0, point), (1, T_C), (2, S¹)}` (`L2.touch_points`).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `CategoryWave1`.
-/
import TDLean.Category.FormalTower
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Basic

namespace TDLean.Category.CoqCover4

open TDLean.Category.FormalTower (Flevel F_level_facts)

/-! ## `Limit.v` -/

namespace L1

/-- ORACLE: category-topos/Limit.v : Stratum -/
inductive Stratum | WholeS3 | CliffordT | GaugeCirc | DiscPoint | StrAtDepth (r : ℝ)

/-- ORACLE: category-topos/Limit.v : stratum_dim -/
def stratumDim : Stratum → ℕ
  | .WholeS3 => 3 | .CliffordT => 2 | .GaugeCirc => 1 | .DiscPoint => 0 | .StrAtDepth _ => 0

/-- ORACLE: category-topos/Limit.v : stratum_depth -/
noncomputable def stratumDepth : Stratum → ℝ
  | .WholeS3 => 0 | .CliffordT => 1 / 2 | .GaugeCirc => 1 / 3 | .DiscPoint => 1
  | .StrAtDepth n => n

/-- ORACLE: category-topos/Limit.v : hopf_descent -/
def hopfDescent : Stratum → Stratum
  | .WholeS3 => .CliffordT | .CliffordT => .GaugeCirc | .GaugeCirc => .DiscPoint
  | .DiscPoint => .DiscPoint | .StrAtDepth _ => .DiscPoint

/-- ORACLE: category-topos/Limit.v : tower -/
def tower : ℕ → Stratum
  | 0 => .WholeS3
  | n + 1 => hopfDescent (tower n)

theorem tower_add_three (k : ℕ) : tower (k + 3) = .DiscPoint := by
  induction k with
  | zero => rfl
  | succ k ih => change hopfDescent (tower (k + 3)) = _; rw [ih]; rfl

theorem tower_ge_three (n : ℕ) (h : 3 ≤ n) : tower n = .DiscPoint := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]; exact tower_add_three k

/-- ORACLE: category-topos/Limit.v : tower_0 tower_1 tower_2 tower_3 tower_stabilizes dim_decreasing tower_reaches_discrete dimension_tower_finite -/
theorem tower_facts :
    tower 0 = .WholeS3 ∧ tower 1 = .CliffordT ∧ tower 2 = .GaugeCirc ∧ tower 3 = .DiscPoint ∧
    (∀ n, 3 ≤ n → tower n = .DiscPoint) ∧
    (∀ n, n < 3 → stratumDim (tower (n + 1)) < stratumDim (tower n)) ∧
    (∃ n, tower n = .DiscPoint) ∧
    (stratumDim (tower 0) = 3 ∧ stratumDim (tower 1) = 2 ∧ stratumDim (tower 2) = 1 ∧
      stratumDim (tower 3) = 0 ∧ ∀ n, 3 ≤ n → stratumDim (tower n) = 0) := by
  refine ⟨rfl, rfl, rfl, rfl, tower_ge_three, fun n hn => ?_, ⟨3, rfl⟩,
    rfl, rfl, rfl, rfl, fun n hn => by rw [tower_ge_three n hn]; rfl⟩
  rcases n with _ | _ | _ | n <;> first | decide | exact absurd hn (by omega)

/-- `F_gap n = 1 − F_level n`. -/
noncomputable def Fgap (n : ℕ) : ℝ := 1 - Flevel n

/-- The `F_level`/`F_gap` facts, from `FormalTower.F_level_facts`.
  ORACLE: category-topos/Limit.v : F_level_in_01 F_godel_gap F_level_limit F_level_never_1 F_gap_eq F_gap_decreasing F_gap_approaches_0 F_gap_never_0 formal_tower_geometric -/
theorem flevel_facts :
    (∀ n, 0 ≤ Flevel n ∧ Flevel n < 1) ∧ (∀ n, Flevel n < 1) ∧
    (∀ ε > (0 : ℝ), ∃ N, 1 - Flevel N < ε) ∧
    (∀ n, Fgap n = 1 / ((n : ℝ) + 1)) ∧ (∀ n, Fgap (n + 1) < Fgap n) ∧
    (∀ ε > (0 : ℝ), ∃ N, Fgap N < ε) ∧ (∀ n, Fgap n > 0) := by
  obtain ⟨hmono, hlt, hlim⟩ := F_level_facts
  have hge : ∀ n, 0 ≤ Flevel n := fun n => by
    unfold Flevel
    have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
    linarith
  refine ⟨fun n => ⟨hge n, hlt n⟩, hlt, fun ε hε => ?_, fun n => ?_, fun n => ?_,
    fun ε hε => ?_, fun n => ?_⟩
  · obtain ⟨N, hN⟩ := hlim ε hε; exact ⟨N, hN N le_rfl⟩
  · unfold Fgap Flevel; ring
  · unfold Fgap; have := hmono (Nat.lt_add_one n); linarith
  · obtain ⟨N, hN⟩ := hlim ε hε; exact ⟨N, hN N le_rfl⟩
  · unfold Fgap; linarith [hlt n]

/-- ORACLE: category-topos/Limit.v : dim_to_gap -/
noncomputable def dimToGap : ℕ → ℝ
  | 0 => 0 | 1 => 1 / 3 | 2 => 1 / 2 | 3 => 1 | _ => 0

/-- ORACLE: category-topos/Limit.v : unreachable_zone -/
def unreachableZone (g : ℝ) : Prop := 0 < g ∧ g < 1 / 3

/-- ORACLE: category-topos/Limit.v : is_geometric -/
def IsGeometric (d : ℝ) : Prop := d < 1
/-- ORACLE: category-topos/Limit.v : is_discrete -/
def IsDiscrete (d : ℝ) : Prop := d = 1

/-- ORACLE: category-topos/Limit.v : tower_gaps_decreasing unreachable_has_no_stratum geometry_ends_at_1 all_named_strata_geometric -/
theorem limit_zone_facts :
    (dimToGap 3 > dimToGap 2 ∧ dimToGap 2 > dimToGap 1 ∧ dimToGap 1 > dimToGap 0) ∧
    (∀ g, unreachableZone g →
      g ≠ dimToGap 0 ∧ g ≠ dimToGap 1 ∧ g ≠ dimToGap 2 ∧ g ≠ dimToGap 3) ∧
    (∀ d, IsDiscrete d → ¬ IsGeometric d) ∧
    (∀ s : Stratum, s = .WholeS3 ∨ s = .CliffordT ∨ s = .GaugeCirc →
      IsGeometric (stratumDepth s)) := by
  have d0 : dimToGap 0 = 0 := rfl
  have d1 : dimToGap 1 = 1 / 3 := rfl
  have d2 : dimToGap 2 = 1 / 2 := rfl
  have d3 : dimToGap 3 = 1 := rfl
  refine ⟨by rw [d0, d1, d2, d3]; norm_num, fun g ⟨h0, h1⟩ => ?_, fun d hd => ?_, fun s hs => ?_⟩
  · rw [d0, d1, d2, d3]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [h] at h0 h1 <;> linarith
  · unfold IsDiscrete at hd; unfold IsGeometric; rw [hd]; exact lt_irrefl 1
  · rcases hs with rfl | rfl | rfl <;> norm_num [IsGeometric, stratumDepth]

end L1

/-! ## `Limit2.v` -/

namespace L2

/-- ORACLE: category-topos/Limit2.v : Stratum -/
inductive Stratum | WholeS3 | CliffordT | GaugeCirc | DiscPoint
  deriving DecidableEq

/-- ORACLE: category-topos/Limit2.v : stratum_dim -/
def stratumDim : Stratum → ℕ
  | .WholeS3 => 3 | .CliffordT => 2 | .GaugeCirc => 1 | .DiscPoint => 0

/-- ORACLE: category-topos/Limit2.v : stratum_depth -/
noncomputable def stratumDepth : Stratum → ℝ
  | .WholeS3 => 0 | .CliffordT => 1 / 2 | .GaugeCirc => 1 / 3 | .DiscPoint => 1

/-- ORACLE: category-topos/Limit2.v : hopf_descent -/
def hopfDescent : Stratum → Stratum
  | .WholeS3 => .CliffordT | .CliffordT => .GaugeCirc | .GaugeCirc => .DiscPoint
  | .DiscPoint => .DiscPoint

/-- ORACLE: category-topos/Limit2.v : tower -/
def tower : ℕ → Stratum
  | 0 => .WholeS3
  | n + 1 => hopfDescent (tower n)

theorem tower_add_three (k : ℕ) : tower (k + 3) = .DiscPoint := by
  induction k with
  | zero => rfl
  | succ k ih => change hopfDescent (tower (k + 3)) = _; rw [ih]; rfl

theorem tower_ge_three (n : ℕ) (h : 3 ≤ n) : tower n = .DiscPoint := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]; exact tower_add_three k

/-- ORACLE: category-topos/Limit2.v : tower_0 tower_1 tower_2 tower_3 tower_stabilizes tower_reaches_discrete dim_strictly_decreasing dimension_tower -/
theorem tower_facts :
    tower 0 = .WholeS3 ∧ tower 1 = .CliffordT ∧ tower 2 = .GaugeCirc ∧ tower 3 = .DiscPoint ∧
    (∀ n, 3 ≤ n → tower n = .DiscPoint) ∧ (∃ n, tower n = .DiscPoint) ∧
    (∀ n, n < 3 → stratumDim (tower (n + 1)) < stratumDim (tower n)) ∧
    (stratumDim (tower 0) = 3 ∧ stratumDim (tower 1) = 2 ∧ stratumDim (tower 2) = 1 ∧
      ∀ n, 3 ≤ n → stratumDim (tower n) = 0) := by
  refine ⟨rfl, rfl, rfl, rfl, tower_ge_three, ⟨3, rfl⟩, fun n hn => ?_,
    rfl, rfl, rfl, fun n hn => by rw [tower_ge_three n hn]; rfl⟩
  rcases n with _ | _ | _ | n <;> first | decide | exact absurd hn (by omega)

/-- ORACLE: category-topos/Limit2.v : F_gap -/
noncomputable def Fgap (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- ORACLE: category-topos/Limit2.v : div_lt_1_of_ge1 -/
theorem div_lt_1_of_ge1 (a b : ℝ) (ha : 0 < a) (hab : a < b) : a / b < 1 :=
  (div_lt_one (ha.trans hab)).2 hab

theorem Fgap_pos (n : ℕ) : 0 < Fgap n := by unfold Fgap; positivity

theorem Fgap_succ_lt (n : ℕ) : Fgap (n + 1) < Fgap n := by
  unfold Fgap
  apply one_div_lt_one_div_of_lt (by positivity); push_cast; linarith

theorem Fgap_lt_third (n : ℕ) (hn : 3 ≤ n) : Fgap n < 1 / 3 := by
  unfold Fgap
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply one_div_lt_one_div_of_lt (by norm_num); linarith

/-- ORACLE: category-topos/Limit2.v : F_gap_pos F_gap_lt1 F_gap_eq_recip F_gap_approaches_0 F_gap_never_0 -/
theorem fgap_facts :
    (∀ n, 0 < Fgap n) ∧ (∀ n, 1 ≤ n → Fgap n < 1) ∧ (∀ n, Fgap n = ((n : ℝ) + 1)⁻¹) ∧
    (∀ ε > (0 : ℝ), ∃ N, Fgap N < ε) ∧ (∀ n, Fgap n > 0) := by
  refine ⟨Fgap_pos, fun n hn => ?_, fun n => one_div _, fun ε hε => ?_, Fgap_pos⟩
  · unfold Fgap
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_lt_1_of_ge1 _ _ one_pos (by linarith)
  · obtain ⟨N, hN⟩ := (F_level_facts).2.2 ε hε
    refine ⟨N, ?_⟩
    have := hN N le_rfl
    unfold Fgap; unfold Flevel at this; linarith

/-- ORACLE: category-topos/Limit2.v : geometrically_empty -/
def GeometricallyEmpty (r : ℝ) : Prop :=
  r ≠ stratumDepth .WholeS3 ∧ r ≠ stratumDepth .CliffordT ∧ r ≠ stratumDepth .GaugeCirc ∧
    r ≠ stratumDepth .DiscPoint

/-- ORACLE: category-topos/Limit2.v : gap1_equals_clifford_depth gap2_equals_gauge_depth gap0_not_S3_depth gap3_matches_no_stratum no_stratum_in_open_zone gap_enters_empty_zone gap_in_empty_zone_is_geometrically_empty two_regimes towers_are_not_equal -/
theorem limit2_facts :
    Fgap 1 = stratumDepth .CliffordT ∧ Fgap 2 = stratumDepth .GaugeCirc ∧
    Fgap 0 ≠ stratumDepth .WholeS3 ∧ GeometricallyEmpty (Fgap 3) ∧
    (∀ s, ¬ (0 < stratumDepth s ∧ stratumDepth s < 1 / 3)) ∧
    (∀ n, 3 ≤ n → 0 < Fgap n ∧ Fgap n < 1 / 3) ∧
    (∀ n, 3 ≤ n → GeometricallyEmpty (Fgap n)) ∧
    (Fgap 0 = 1 ∧ Fgap 1 = 1 / 2 ∧ Fgap 2 = 1 / 3) ∧
    (Stratum.WholeS3 ≠ .CliffordT ∧ Stratum.CliffordT ≠ .GaugeCirc ∧
      Stratum.GaugeCirc ≠ .DiscPoint) := by
  have empty : ∀ n, 3 ≤ n → GeometricallyEmpty (Fgap n) := fun n hn => by
    have h1 := Fgap_pos n; have h2 := Fgap_lt_third n hn
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [stratumDepth] <;> intro h <;> rw [h] at h1 h2 <;> linarith
  refine ⟨by norm_num [Fgap, stratumDepth], by norm_num [Fgap, stratumDepth],
    by norm_num [Fgap, stratumDepth], empty 3 le_rfl, fun s => ?_,
    fun n hn => ⟨Fgap_pos n, Fgap_lt_third n hn⟩, empty,
    by norm_num [Fgap], by decide⟩
  cases s <;> norm_num [stratumDepth]

/-- **The towers touch at three points, not two** (`Limit2.v` says "exactly two points" and
  "no correspondence holds for n=0"): `F_gap n = stratum_depth s` exactly for
  `(0, DiscPoint)`, `(1, CliffordT)`, `(2, GaugeCirc)`.
  ORACLE: category-topos/Limit2.v : layers_to_infinity gap0_not_S3_depth -/
theorem touch_points (n : ℕ) (s : Stratum) :
    Fgap n = stratumDepth s ↔
      (n = 0 ∧ s = .DiscPoint) ∨ (n = 1 ∧ s = .CliffordT) ∨ (n = 2 ∧ s = .GaugeCirc) := by
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> cases s <;> norm_num [Fgap, stratumDepth] <;> decide
  · have he := (limit2_facts.2.2.2.2.2.2.1) n h
    obtain ⟨e1, e2, e3, e4⟩ := he
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have hn2 : n ≠ 2 := by omega
    cases s <;> simp only [hn0, hn1, hn2, false_and, or_false, iff_false] <;> assumption

end L2

end TDLean.Category.CoqCover4
