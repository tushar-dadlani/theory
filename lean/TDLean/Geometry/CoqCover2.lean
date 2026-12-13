/-
  TDLean.Geometry.CoqCover2 -- the unnamed results of `geometry-metric/DiamondMetric.v` and
  `geometry-metric/EightyFourMetric.v` (phase 2 of the Coq migration).

  Neither file contains a metric. `DiamondMetric.v` is four sign-coordinate vertices, the
  point reflection `(x, y) ↦ (−x, −y)` on sign pairs, the real fact that `1/2` is the unique
  fixed point of `s ↦ 1 − s` on ℚ, and a list of `3 · 7 · 4 = 84` triples of tags (called the
  "diamond metric"). `EightyFourMetric.v` is the same 84-element product list again. Every
  statement is a finite check (`decide` over a faithful transliteration, one TABLE theorem per
  file) except the two ℚ statements, ported here. Two `EightyFourMetric.v` "theorems" are
  tautologies and are not ported (`metric_determined_by_84` is `P → P`,
  `gauss_decomposition_total` is `∃ n, x = n`).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

namespace TDLean.Geometry.CoqCover2

/-! ### `DiamondMetric.v` -/

namespace Diamond

inductive Vertex | E | N | W | S deriving DecidableEq, Repr
inductive Sgn | pos | zero | neg deriving DecidableEq, Repr

structure SgnCoord where
  x : Sgn
  y : Sgn
  deriving DecidableEq, Repr

def vertexCoord : Vertex → SgnCoord
  | .E => ⟨.pos, .zero⟩ | .N => ⟨.zero, .pos⟩ | .W => ⟨.neg, .zero⟩ | .S => ⟨.zero, .neg⟩

def sgnNeg : Sgn → Sgn | .pos => .neg | .neg => .pos | .zero => .zero
def coordNeg (c : SgnCoord) : SgnCoord := ⟨sgnNeg c.x, sgnNeg c.y⟩

inductive Diagonal | EW | NS deriving DecidableEq, Repr
def diagonalVertices : Diagonal → List Vertex | .EW => [.E, .W] | .NS => [.N, .S]

def center : SgnCoord := ⟨.zero, .zero⟩
def reflectThroughCenter (c : SgnCoord) : SgnCoord := coordNeg c

inductive Sym3 | I | N | F deriving DecidableEq, Repr
def diagonalToAxis : Diagonal → Sym3 | .EW => .F | .NS => .N
def recoveredAxis : Sym3 := .I

inductive Sym7 | iIn | nIn | fIn | map | iOut | nOut | fOut deriving DecidableEq, Repr
inductive Comp | pos | dir | mag | phase deriving DecidableEq, Repr

def allAxes : List Sym3 := [.I, .N, .F]
def allInvariants : List Sym7 := [.iIn, .nIn, .fIn, .map, .iOut, .nOut, .fOut]
def allComponents : List Comp := [.pos, .dir, .mag, .phase]

/-- `DiamondMetric.v : diamond_metric`: the product list `Sym3 × Sym7 × Comp`. -/
def diamondMetric : List (Sym3 × Sym7 × Comp) :=
  allAxes.flatMap fun a => allInvariants.flatMap fun s => allComponents.map fun c => (a, s, c)

theorem coordNeg_involutive (c : SgnCoord) : coordNeg (coordNeg c) = c := by
  obtain ⟨x, y⟩ := c; cases x <;> cases y <;> rfl

theorem diamondMetric_complete (a : Sym3) (s : Sym7) (c : Comp) : (a, s, c) ∈ diamondMetric := by
  cases a <;> cases s <;> cases c <;> decide

/-- The finite statements of `DiamondMetric.v`.
  ORACLE: geometry-metric/DiamondMetric.v : diamond_four_vertices diamond_E_W_opposite diamond_N_S_opposite sgn_neg_involutive coord_neg_involutive each_diagonal_two_vertices diagonals_cover_all center_is_origin center_is_self_inverse reflection_involutive reflection_swaps_E_W reflection_swaps_N_S three_axes_after_recovery pre_recovery_two_axes post_recovery_three_axes seven_invariant three_one_three_is_seven four_diamond_components seven_times_four_is_28 diamond_metric_is_84 diamond_metric_complete build_chain_combinatorial -/
theorem diamond_table :
    (∀ v : Vertex, v = .E ∨ v = .N ∨ v = .W ∨ v = .S) ∧
    vertexCoord .W = coordNeg (vertexCoord .E) ∧
    vertexCoord .S = coordNeg (vertexCoord .N) ∧
    (∀ s, sgnNeg (sgnNeg s) = s) ∧
    (∀ c, coordNeg (coordNeg c) = c) ∧
    (∀ d, (diagonalVertices d).length = 2) ∧
    (∀ v, v ∈ diagonalVertices .EW ∨ v ∈ diagonalVertices .NS) ∧
    center = ⟨.zero, .zero⟩ ∧ coordNeg center = center ∧
    (∀ c, reflectThroughCenter (reflectThroughCenter c) = c) ∧
    reflectThroughCenter (vertexCoord .E) = vertexCoord .W ∧
    reflectThroughCenter (vertexCoord .N) = vertexCoord .S ∧
    (∀ s : Sym3, s = .I ∨ s = .N ∨ s = .F) ∧
    (diagonalToAxis .EW = .F ∧ diagonalToAxis .NS = .N) ∧
    (diagonalToAxis .EW = .F ∧ diagonalToAxis .NS = .N ∧ recoveredAxis = .I) ∧
    (∀ s : Sym7, s = .iIn ∨ s = .nIn ∨ s = .fIn ∨ s = .map ∨ s = .iOut ∨ s = .nOut ∨
      s = .fOut) ∧
    3 + 1 + 3 = 7 ∧
    (∀ c : Comp, c = .pos ∨ c = .dir ∨ c = .mag ∨ c = .phase) ∧
    7 * 4 = 28 ∧ diamondMetric.length = 84 ∧
    (∀ a s c, (a, s, c) ∈ diamondMetric) ∧
    ((∀ s : Sym3, s = .I ∨ s = .N ∨ s = .F) ∧ 3 + 1 + 3 = 7 ∧ 7 * 4 = 28 ∧ 3 * 28 = 84 ∧
      diamondMetric.length = 84) := by
  have h3 : ∀ s : Sym3, s = .I ∨ s = .N ∨ s = .F := by intro s; cases s <;> decide
  refine ⟨by intro v; cases v <;> decide, rfl, rfl, by intro s; cases s <;> rfl,
    coordNeg_involutive, by intro d; cases d <;> rfl, by intro v; cases v <;> decide, rfl, rfl,
    coordNeg_involutive, rfl, rfl, h3, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    by intro s; cases s <;> decide, rfl, by intro c; cases c <;> decide, rfl, by decide,
    diamondMetric_complete, h3, rfl, rfl, rfl, by decide⟩

/-- `DiamondMetric.v : unit_reflection`. -/
def unitReflection (s : ℚ) : ℚ := 1 - s

/-- ORACLE: geometry-metric/DiamondMetric.v : unit_reflection_involutive -/
theorem unit_reflection_involutive (s : ℚ) : unitReflection (unitReflection s) = s := by
  simp [unitReflection]

/-- ORACLE: geometry-metric/DiamondMetric.v : reflection_fixed_point_lemma -/
theorem reflection_fixed_point_lemma (s : ℚ) (h : s = 1 - s) : s = 1 / 2 := by
  linarith

/-- ORACLE: geometry-metric/DiamondMetric.v : half_step_is_fixed -/
theorem half_step_is_fixed : unitReflection (1 / 2) = 1 / 2 := by
  norm_num [unitReflection]

/-- ORACLE: geometry-metric/DiamondMetric.v : unit_recovered_from_half_step unit_is_full_diagonal -/
theorem unit_recovered_from_half_step : (1 / 2 : ℚ) + 1 / 2 = 1 := by norm_num

/-- ORACLE: geometry-metric/DiamondMetric.v : build_chain -/
theorem build_chain :
    (∀ v : Vertex, v = .E ∨ v = .N ∨ v = .W ∨ v = .S) ∧
    (∀ s : ℚ, s = 1 - s → s = 1 / 2) ∧ ((1 / 2 : ℚ) + 1 / 2 = 1) :=
  ⟨diamond_table.1, reflection_fixed_point_lemma, unit_recovered_from_half_step⟩

/-- ORACLE: geometry-metric/DiamondMetric.v : DIAMOND_METRIC_RECOVERED -/
theorem DIAMOND_METRIC_RECOVERED :
    (∀ v : Vertex, v = .E ∨ v = .N ∨ v = .W ∨ v = .S) ∧
    vertexCoord .W = coordNeg (vertexCoord .E) ∧
    vertexCoord .S = coordNeg (vertexCoord .N) ∧
    reflectThroughCenter center = center ∧
    (∀ c, reflectThroughCenter (reflectThroughCenter c) = c) ∧
    ((1 / 2 : ℚ) + 1 / 2 = 1) ∧
    (∀ s : Sym3, s = .I ∨ s = .N ∨ s = .F) ∧
    3 + 1 + 3 = 7 ∧ diamondMetric.length = 84 ∧ (∀ a s c, (a, s, c) ∈ diamondMetric) :=
  ⟨diamond_table.1, rfl, rfl, rfl, coordNeg_involutive, unit_recovered_from_half_step,
    diamond_table.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl, by decide, diamondMetric_complete⟩

end Diamond

/-! ### `EightyFourMetric.v` -/

namespace EightyFour

inductive Sym3 | I | N | F deriving DecidableEq, Repr
inductive Sym7 | iIn | nIn | fIn | map | iOut | nOut | fOut deriving DecidableEq, Repr
inductive Component4 | pos | dir | mag | phase deriving DecidableEq, Repr

def sevenCount : ℕ := 7
def fourCount : ℕ := 4
def localBlockSize : ℕ := sevenCount * fourCount
def allSym7 : List Sym7 := [.iIn, .nIn, .fIn, .map, .iOut, .nOut, .fOut]
def allComponents : List Component4 := [.pos, .dir, .mag, .phase]
def allSym3 : List Sym3 := [.I, .N, .F]
def localBlock : List (Sym7 × Component4) :=
  allSym7.flatMap fun s => allComponents.map fun c => (s, c)
def globalMetric : List (Sym3 × Sym7 × Component4) :=
  allSym3.flatMap fun d => allSym7.flatMap fun s => allComponents.map fun c => (d, s, c)
def globalSize : ℕ := 3 * localBlockSize
def stage0 : ℕ := 3
def stage1 : ℕ := 3 + 1 + 3
def stage2Local : ℕ := 7 * 4
def stage3Global : ℕ := 3 * stage2Local

inductive Axis | ax0 | ax45 | ax90 deriving DecidableEq, Repr

theorem globalMetric_complete (d : Sym3) (s : Sym7) (c : Component4) :
    (d, s, c) ∈ globalMetric := by
  cases d <;> cases s <;> cases c <;> decide

/-- The finite statements of `EightyFourMetric.v` (all literal arithmetic or enumeration).
  ORACLE: geometry-metric/EightyFourMetric.v : three_symbols stage1_three_one_three seven_symbols four_components stage2_three_four_seven local_block_is_28 local_block_length local_block_complete global_size_is_84 global_metric_length global_metric_complete expansion_chain composition_law composition_law_alt composition_law_axes eighty_four_is_complete eighty_four_is_minimal three_axes MASTER_84 -/
theorem eighty_four_table :
    (∀ s : Sym3, s = .I ∨ s = .N ∨ s = .F) ∧ 3 + 1 + 3 = 7 ∧
    (∀ s : Sym7, s = .iIn ∨ s = .nIn ∨ s = .fIn ∨ s = .map ∨ s = .iOut ∨ s = .nOut ∨
      s = .fOut) ∧
    (∀ c : Component4, c = .pos ∨ c = .dir ∨ c = .mag ∨ c = .phase) ∧ 3 + 4 = 7 ∧
    localBlockSize = 28 ∧ localBlock.length = 28 ∧ (∀ s c, (s, c) ∈ localBlock) ∧
    globalSize = 84 ∧ globalMetric.length = 84 ∧ (∀ d s c, (d, s, c) ∈ globalMetric) ∧
    (stage0 = 3 ∧ stage1 = 7 ∧ stage2Local = 28 ∧ stage3Global = 84) ∧
    84 = 3 * 7 * 4 ∧ 84 = 7 * 12 ∧ 84 = 28 * 3 ∧ 3 * 7 * 4 = 84 ∧
    (∀ a : Axis, a = .ax0 ∨ a = .ax45 ∨ a = .ax90) ∧
    (3 = 3 ∧ 3 + 1 + 3 = 7 ∧ 7 * 4 = 28 ∧ 3 * 28 = 84 ∧ 84 = 3 * 7 * 4 ∧ 84 = 7 * 12 ∧
      84 = 28 * 3 ∧ globalMetric.length = 84 ∧ (∀ d s c, (d, s, c) ∈ globalMetric) ∧
      3 * 7 * 4 = 84) := by
  refine ⟨by intro s; cases s <;> decide, rfl, by intro s; cases s <;> decide,
    by intro c; cases c <;> decide, rfl, rfl, by decide,
    by intro s c; cases s <;> cases c <;> decide, rfl, by decide, globalMetric_complete,
    ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, by intro a; cases a <;> decide,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, globalMetric_complete, rfl⟩

end EightyFour

end TDLean.Geometry.CoqCover2
