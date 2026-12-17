import TDLean.Geometry.CoqCover2
import TDLean.Geometry.CoqCover6
import TDLean.Geometry.CoqCover9
import TDLean.Geometry.CoqCover10
import TDLean.Geometry.SymbolTables
import TDLean.NumberTheory.QRatBridge

/-!
# Step 5 (A3 rationals): Geometry

Counterparts over `TDLean.Core.QRat` of the A3 rows of `Geometry`. Each `…_constructive` is
within `[propext, Quot.sound]`; each `…_of_constructive` recovers the original statement through
`TDLean.NumberTheory.QRatBridge` (and uses choice, as the original does).
-/

set_option linter.unnecessarySimpa false

namespace TDLean.Geometry.ConstructiveQ

open TDLean.Core TDLean.NumberTheory.QRatBridge

/-! ## `CoqCover10.FL` (`Flow.v`) -/

section FL

open TDLean.Geometry.CoqCover10.FL

/-- `tower_depth` over `QRat`: `1 / (n + 1)`. -/
def towerDepthQ (n : ℕ) : QRat := 1 / ((n : QRat) + 1)

/-- `hopf_vf` over `QRat`. -/
def hopfVFQ (d : QRat) : QRat := 1 - d

theorem natCast_add_one_pos (n : ℕ) : (0 : QRat) < (n : QRat) + 1 := by
  rw [← QRat.natCast_succ]; exact QRat.natCast_lt.2 (Nat.succ_pos n)

theorem tower_depth_increasing_constructive (n m : ℕ) (h : m < n) :
    towerDepthQ n < towerDepthQ m :=
  QRat.one_div_lt_one_div_of_lt (natCast_add_one_pos m)
    (QRat.add_lt_add_right (QRat.natCast_lt.2 h) 1)

theorem tower_below_disc_constructive (n : ℕ) (hn : 0 < n) : towerDepthQ n < 1 := by
  unfold towerDepthQ
  rw [QRat.div_lt_one (natCast_add_one_pos n)]
  have : (1 : QRat) < (n : QRat) + 1 := by
    have h := QRat.add_lt_add_right (QRat.natCast_lt.2 hn) 1
    rwa [show ((0 : ℕ) : QRat) + 1 = 1 by decide] at h
  exact this

theorem hopf_vf_vanishes_at_fixed_point_constructive : hopfVFQ 1 = 0 := by decide

theorem hopf_vf_positive_below_constructive (d : QRat) (h : d < 1) : 0 < hopfVFQ d :=
  QRat.sub_pos.2 h

theorem tower_depth_increasing_of_constructive (n m : ℕ) (h : m < n) :
    towerDepth n < towerDepth m := by
  have h := tower_depth_increasing_constructive n m h
  unfold towerDepthQ at h; unfold towerDepth; qrat_transfer h

theorem tower_below_disc_of_constructive (n : ℕ) (hn : 0 < n) : towerDepth n < 1 := by
  have h := tower_below_disc_constructive n hn
  unfold towerDepthQ at h; unfold towerDepth; qrat_transfer h

theorem hopf_vf_vanishes_at_fixed_point_of_constructive : hopfVF 1 = 0 := by
  have h := hopf_vf_vanishes_at_fixed_point_constructive
  unfold hopfVFQ at h; unfold hopfVF; qrat_transfer h

theorem hopf_vf_positive_below_of_constructive (d : ℚ) (h : d < 1) : 0 < hopfVF d := by
  have h' := hopf_vf_positive_below_constructive (ofRat d) (by simpa using ofRat_lt.2 h)
  unfold hopfVFQ at h'; unfold hopfVF; simpa using toRat_lt.2 h'

end FL

/-! ## `CoqCover2.Diamond` (`DiamondMetric.v`) -/

section Diamond

open TDLean.Geometry.CoqCover2.Diamond

/-- `unit_reflection` over `QRat`. -/
def unitReflectionQ (s : QRat) : QRat := 1 - s

theorem unit_reflection_involutive_constructive (s : QRat) :
    unitReflectionQ (unitReflectionQ s) = s := by
  unfold unitReflectionQ; qring

theorem reflection_fixed_point_lemma_constructive (s : QRat) (h : s = 1 - s) : s = 1 / 2 :=
  QRat.eq_half_of_eq_one_sub h

theorem half_step_is_fixed_constructive : unitReflectionQ (1 / 2) = 1 / 2 := by decide

theorem unit_recovered_from_half_step_constructive : (1 / 2 : QRat) + 1 / 2 = 1 := by decide

theorem build_chain_constructive :
    (∀ v : Vertex, v = .E ∨ v = .N ∨ v = .W ∨ v = .S) ∧
    (∀ s : QRat, s = 1 - s → s = 1 / 2) ∧ ((1 / 2 : QRat) + 1 / 2 = 1) :=
  ⟨diamond_table.1, reflection_fixed_point_lemma_constructive,
    unit_recovered_from_half_step_constructive⟩

theorem DIAMOND_METRIC_RECOVERED_constructive :
    (∀ v : Vertex, v = .E ∨ v = .N ∨ v = .W ∨ v = .S) ∧
    vertexCoord .W = coordNeg (vertexCoord .E) ∧
    vertexCoord .S = coordNeg (vertexCoord .N) ∧
    reflectThroughCenter center = center ∧
    (∀ c, reflectThroughCenter (reflectThroughCenter c) = c) ∧
    ((1 / 2 : QRat) + 1 / 2 = 1) ∧
    (∀ s : Sym3, s = .I ∨ s = .N ∨ s = .F) ∧
    3 + 1 + 3 = 7 ∧ diamondMetric.length = 84 ∧ (∀ a s c, (a, s, c) ∈ diamondMetric) :=
  ⟨diamond_table.1, rfl, rfl, rfl, coordNeg_involutive, unit_recovered_from_half_step_constructive,
    diamond_table.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl, by decide, diamondMetric_complete⟩

theorem unit_reflection_involutive_of_constructive (s : ℚ) :
    unitReflection (unitReflection s) = s := by
  have h := unit_reflection_involutive_constructive (ofRat s)
  unfold unitReflectionQ at h; unfold unitReflection
  exact ofRat_injective (by simpa using h)

theorem reflection_fixed_point_lemma_of_constructive (s : ℚ) (h : s = 1 - s) : s = 1 / 2 :=
  ofRat_injective (by
    have := reflection_fixed_point_lemma_constructive (ofRat s) (by simpa using congrArg ofRat h)
    simpa using this)

theorem half_step_is_fixed_of_constructive : unitReflection (1 / 2) = 1 / 2 := by
  have h := half_step_is_fixed_constructive
  unfold unitReflectionQ at h; unfold unitReflection; qrat_transfer h

theorem unit_recovered_from_half_step_of_constructive : (1 / 2 : ℚ) + 1 / 2 = 1 := by
  have h := unit_recovered_from_half_step_constructive; qrat_transfer h

theorem build_chain_of_constructive :
    (∀ v : Vertex, v = .E ∨ v = .N ∨ v = .W ∨ v = .S) ∧
    (∀ s : ℚ, s = 1 - s → s = 1 / 2) ∧ ((1 / 2 : ℚ) + 1 / 2 = 1) :=
  ⟨build_chain_constructive.1, reflection_fixed_point_lemma_of_constructive,
    unit_recovered_from_half_step_of_constructive⟩

theorem DIAMOND_METRIC_RECOVERED_of_constructive :
    (∀ v : Vertex, v = .E ∨ v = .N ∨ v = .W ∨ v = .S) ∧
    vertexCoord .W = coordNeg (vertexCoord .E) ∧
    vertexCoord .S = coordNeg (vertexCoord .N) ∧
    reflectThroughCenter center = center ∧
    (∀ c, reflectThroughCenter (reflectThroughCenter c) = c) ∧
    ((1 / 2 : ℚ) + 1 / 2 = 1) ∧
    (∀ s : Sym3, s = .I ∨ s = .N ∨ s = .F) ∧
    3 + 1 + 3 = 7 ∧ diamondMetric.length = 84 ∧ (∀ a s c, (a, s, c) ∈ diamondMetric) := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10⟩ := DIAMOND_METRIC_RECOVERED_constructive
  exact ⟨h1, h2, h3, h4, h5, unit_recovered_from_half_step_of_constructive, h7, h8, h9, h10⟩

end Diamond

/-! ## `CoqCover6.manifold_chart_bounds` (`Manifold.v`) -/

theorem manifold_chart_bounds_constructive :
    (0 : QRat) ≤ 0 ∧ (0 : QRat) < 1 / 4 ∧ (0 : QRat) ≤ 1 / 4 ∧ (0 : QRat) < 1 / 3 ∧
    (1 / 4 : QRat) < 1 / 3 ∧ (0 : QRat) ≤ 1 / 3 ∧ (0 : QRat) < 1 / 2 ∧ (1 / 3 : QRat) < 1 / 2 ∧
    (0 : QRat) ≤ 1 / 2 ∧ (0 : QRat) < 1 ∧ (1 / 2 : QRat) < 1 := by
  decide

theorem manifold_chart_bounds_of_constructive :
    (0 : ℚ) ≤ 0 ∧ (0 : ℚ) < 1 / 4 ∧ (0 : ℚ) ≤ 1 / 4 ∧ (0 : ℚ) < 1 / 3 ∧ (1 / 4 : ℚ) < 1 / 3 ∧
    (0 : ℚ) ≤ 1 / 3 ∧ (0 : ℚ) < 1 / 2 ∧ (1 / 3 : ℚ) < 1 / 2 ∧ (0 : ℚ) ≤ 1 / 2 ∧ (0 : ℚ) < 1 ∧
    (1 / 2 : ℚ) < 1 := by
  have h := manifold_chart_bounds_constructive; qrat_transfer h

/-! ## `CoqCover9.MC` (`ManifoldCompleteness.v`) -/

section MC

open TDLean.Geometry.CoqCover9.MC (TrustLevel)

/-- `Depth` over `QRat`. -/
structure DepthQ where
  val : QRat
  pos : 0 < val
  le1 : val ≤ 1

/-- `classify` over `QRat`. -/
def classifyQ (d obs : DepthQ) : TrustLevel :=
  if d.val < obs.val then .causeZone
  else if d.val < 1 / 2 then .low
  else if d.val < 1 then .medium
  else .high

theorem classify_cause_zone_constructive (d obs : DepthQ) (h : d.val < obs.val) :
    classifyQ d obs = .causeZone :=
  if_pos h

theorem classify_effect_zone_not_cause_constructive (d obs : DepthQ) (h : obs.val ≤ d.val) :
    classifyQ d obs ≠ .causeZone := by
  unfold classifyQ
  rw [if_neg (QRat.not_lt.2 h)]
  by_cases h1 : d.val < 1 / 2
  · rw [if_pos h1]; exact fun e => TrustLevel.noConfusion e
  · rw [if_neg h1]
    by_cases h2 : d.val < 1
    · rw [if_pos h2]; exact fun e => TrustLevel.noConfusion e
    · rw [if_neg h2]; exact fun e => TrustLevel.noConfusion e

theorem CLASSIFY_EXHAUSTIVE_constructive (obs d : DepthQ) :
    classifyQ d obs = .causeZone ∨
      (classifyQ d obs = .low ∨ classifyQ d obs = .medium ∨ classifyQ d obs = .high) := by
  cases classifyQ d obs
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

/-- A classical `MC.Depth` as a `QRat` depth. -/
def ofDepthMC (d : TDLean.Geometry.CoqCover9.MC.Depth) : DepthQ :=
  ⟨ofRat d.val, by simpa using ofRat_lt.2 d.pos, by simpa using ofRat_le.2 d.le1⟩

theorem classify_ofQ (d obs : TDLean.Geometry.CoqCover9.MC.Depth) :
    TDLean.Geometry.CoqCover9.MC.classify d obs = classifyQ (ofDepthMC d) (ofDepthMC obs) := by
  have e1 : d.val < obs.val ↔ (ofDepthMC d).val < (ofDepthMC obs).val := ofRat_lt.symm
  have e2 : d.val < 1 / 2 ↔ (ofDepthMC d).val < 1 / 2 := by
    rw [show (1 / 2 : QRat) = ofRat (1 / 2) by rw [ofRat_div, ofRat_one, ofRat_ofNat]]
    exact ofRat_lt.symm
  have e3 : d.val < 1 ↔ (ofDepthMC d).val < 1 := by
    rw [show (1 : QRat) = ofRat 1 from ofRat_one.symm]
    exact ofRat_lt.symm
  unfold TDLean.Geometry.CoqCover9.MC.classify classifyQ
  by_cases h1 : d.val < obs.val
  · rw [if_pos h1, if_pos (e1.1 h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (e1.2 h))]
    by_cases h2 : d.val < 1 / 2
    · rw [if_pos h2, if_pos (e2.1 h2)]
    · rw [if_neg h2, if_neg (fun h => h2 (e2.2 h))]
      by_cases h3 : d.val < 1
      · rw [if_pos h3, if_pos (e3.1 h3)]
      · rw [if_neg h3, if_neg (fun h => h3 (e3.2 h))]

theorem classify_cause_zone_of_constructive (d obs : TDLean.Geometry.CoqCover9.MC.Depth)
    (h : d.val < obs.val) :
    TDLean.Geometry.CoqCover9.MC.classify d obs = .causeZone := by
  rw [classify_ofQ]; exact classify_cause_zone_constructive _ _ (ofRat_lt.2 h)

theorem classify_effect_zone_not_cause_of_constructive (d obs : TDLean.Geometry.CoqCover9.MC.Depth)
    (h : obs.val ≤ d.val) : TDLean.Geometry.CoqCover9.MC.classify d obs ≠ .causeZone := by
  rw [classify_ofQ]; exact classify_effect_zone_not_cause_constructive _ _ (ofRat_le.2 h)

theorem CLASSIFY_EXHAUSTIVE_of_constructive (obs d : TDLean.Geometry.CoqCover9.MC.Depth) :
    TDLean.Geometry.CoqCover9.MC.classify d obs = .causeZone ∨
      (TDLean.Geometry.CoqCover9.MC.classify d obs = .low ∨
        TDLean.Geometry.CoqCover9.MC.classify d obs = .medium ∨
        TDLean.Geometry.CoqCover9.MC.classify d obs = .high) := by
  rw [classify_ofQ]; exact CLASSIFY_EXHAUSTIVE_constructive _ _

end MC

/-! ## `SymbolTables` (`Manifold.v`) -/

section Tables

/-- `tower_chart` over `QRat`. -/
def towerChartQ : Fin 4 → QRat × QRat
  | 0 => (0, 1 / 4)
  | 1 => (1 / 4, 1 / 3)
  | 2 => (1 / 3, 1 / 2)
  | 3 => (1 / 2, 1)

theorem tower_covers_constructive (d : QRat) (h0 : 0 < d) (h1 : d ≤ 1) :
    ∃ i : Fin 4, (towerChartQ i).1 < d ∧ d ≤ (towerChartQ i).2 := by
  rcases QRat.le_or_lt d (1 / 4) with h | h
  · exact ⟨0, h0, h⟩
  rcases QRat.le_or_lt d (1 / 3) with h' | h'
  · exact ⟨1, h, h'⟩
  rcases QRat.le_or_lt d (1 / 2) with h'' | h''
  · exact ⟨2, h', h''⟩
  · exact ⟨3, h'', h1⟩

theorem towerChart_disjoint_constructive (i j : Fin 4) (d : QRat)
    (hi : (towerChartQ i).1 < d ∧ d ≤ (towerChartQ i).2)
    (hj : (towerChartQ j).1 < d ∧ d ≤ (towerChartQ j).2) : i = j := by
  have key : ∀ x y : QRat × QRat, x.2 ≤ y.1 → x.1 < d ∧ d ≤ x.2 → y.1 < d ∧ d ≤ y.2 → False :=
    fun x y hxy hx hy => QRat.lt_irrefl d (QRat.lt_of_le_of_lt (QRat.le_trans hx.2 hxy) hy.1)
  have s44 : (1 / 4 : QRat) ≤ 1 / 4 := by decide
  have s43 : (1 / 4 : QRat) ≤ 1 / 3 := by decide
  have s42 : (1 / 4 : QRat) ≤ 1 / 2 := by decide
  have s33 : (1 / 3 : QRat) ≤ 1 / 3 := by decide
  have s32 : (1 / 3 : QRat) ≤ 1 / 2 := by decide
  have s22 : (1 / 2 : QRat) ≤ 1 / 2 := by decide
  match i, j, hi, hj with
  | ⟨0, _⟩, ⟨0, _⟩, _, _ => exact rfl
  | ⟨1, _⟩, ⟨1, _⟩, _, _ => exact rfl
  | ⟨2, _⟩, ⟨2, _⟩, _, _ => exact rfl
  | ⟨3, _⟩, ⟨3, _⟩, _, _ => exact rfl
  | ⟨0, _⟩, ⟨1, _⟩, hi, hj => exact (key _ _ s44 hi hj).elim
  | ⟨0, _⟩, ⟨2, _⟩, hi, hj => exact (key _ _ s43 hi hj).elim
  | ⟨0, _⟩, ⟨3, _⟩, hi, hj => exact (key _ _ s42 hi hj).elim
  | ⟨1, _⟩, ⟨2, _⟩, hi, hj => exact (key _ _ s33 hi hj).elim
  | ⟨1, _⟩, ⟨3, _⟩, hi, hj => exact (key _ _ s32 hi hj).elim
  | ⟨2, _⟩, ⟨3, _⟩, hi, hj => exact (key _ _ s22 hi hj).elim
  | ⟨1, _⟩, ⟨0, _⟩, hi, hj => exact (key _ _ s44 hj hi).elim
  | ⟨2, _⟩, ⟨0, _⟩, hi, hj => exact (key _ _ s43 hj hi).elim
  | ⟨3, _⟩, ⟨0, _⟩, hi, hj => exact (key _ _ s42 hj hi).elim
  | ⟨2, _⟩, ⟨1, _⟩, hi, hj => exact (key _ _ s33 hj hi).elim
  | ⟨3, _⟩, ⟨1, _⟩, hi, hj => exact (key _ _ s32 hj hi).elim
  | ⟨3, _⟩, ⟨2, _⟩, hi, hj => exact (key _ _ s22 hj hi).elim
  | ⟨k + 4, h⟩, _, _, _ => exact absurd h (by omega)
  | _, ⟨k + 4, h⟩, _, _ => exact absurd h (by omega)

theorem towerChart_ofRat (i : Fin 4) :
    TDLean.Geometry.SymbolTables.towerChart i =
      (toRat (towerChartQ i).1, toRat (towerChartQ i).2) := by
  match i with
  | ⟨0, _⟩ => simp [TDLean.Geometry.SymbolTables.towerChart, towerChartQ]
  | ⟨1, _⟩ => simp [TDLean.Geometry.SymbolTables.towerChart, towerChartQ]
  | ⟨2, _⟩ => simp [TDLean.Geometry.SymbolTables.towerChart, towerChartQ]
  | ⟨3, _⟩ => simp [TDLean.Geometry.SymbolTables.towerChart, towerChartQ]

theorem tower_covers_of_constructive (d : ℚ) (h0 : 0 < d) (h1 : d ≤ 1) :
    ∃ i : Fin 4, (TDLean.Geometry.SymbolTables.towerChart i).1 < d ∧
      d ≤ (TDLean.Geometry.SymbolTables.towerChart i).2 := by
  obtain ⟨i, hi⟩ := tower_covers_constructive (ofRat d) (by simpa using ofRat_lt.2 h0)
    (by simpa using ofRat_le.2 h1)
  refine ⟨i, ?_⟩
  rw [towerChart_ofRat]
  exact ⟨by simpa using toRat_lt.2 hi.1, by simpa using toRat_le.2 hi.2⟩

theorem towerChart_disjoint_of_constructive (i j : Fin 4) (d : ℚ)
    (hi : (TDLean.Geometry.SymbolTables.towerChart i).1 < d ∧
      d ≤ (TDLean.Geometry.SymbolTables.towerChart i).2)
    (hj : (TDLean.Geometry.SymbolTables.towerChart j).1 < d ∧
      d ≤ (TDLean.Geometry.SymbolTables.towerChart j).2) : i = j := by
  rw [towerChart_ofRat] at hi hj
  exact towerChart_disjoint_constructive i j (ofRat d)
    ⟨by simpa using ofRat_lt.2 hi.1, by simpa using ofRat_le.2 hi.2⟩
    ⟨by simpa using ofRat_lt.2 hj.1, by simpa using ofRat_le.2 hj.2⟩

end Tables

end TDLean.Geometry.ConstructiveQ
