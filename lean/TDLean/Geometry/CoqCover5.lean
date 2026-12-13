/-
  TDLean.Geometry.CoqCover5 -- the unnamed results of `geometry-metric/TowerGrid.v`
  (phase 2 of the Coq migration).

  `TowerGrid.v` is not geometry: it is a hierarchy of "expressible" grid transforms
  (ARC-style: `Grid := ℕ → ℕ → ℕ`), levels 0–4 given by inductive predicates. Its
  `Parameter`s `extract_components`, `place_component` and `Axiom`s `spread_color`,
  `overlay_objects`, `mirror_complete` (uninterpreted functions) are fields of `Params` here.
  The inclusions, the constructor instances ("vanishing units") and the gap-analysis lemmas
  are ported.

  The two Admitted statements:
  * `tower_strictly_ascending`: its first two conjuncts are proved here
    (`tower_L1_not_L0`, `tower_L2_not_L1`). For the second, Rocq's witness
    `for_each_object identity_transform 1 1` does not work in general: when
    `extract_components` returns `[]` it is the identity, which is level 1. The witness here is
    a `conditional`, and the proof uses that every level-1 transform is *local*
    (`level1_local`: output cell = `f` of one input cell). The last two conjuncts depend on the
    uninterpreted parameters and are not decided.
  * `godelian_one_unreachable_at_4` (`∃ t, True ∧ ¬ level4 t`; `GodelianOne_transforms` is
    `fun _ => True`) likewise depends on the uninterpreted functions; not decided.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import Mathlib.Tactic.Common

namespace TDLean.Geometry.CoqCover5

abbrev Grid := ℕ → ℕ → ℕ
abbrev Transform := Grid → Grid

def identityTransform : Transform := fun g => g
def composeTransform (f g : Transform) : Transform := fun grid => f (g grid)

/-- ORACLE: geometry-metric/TowerGrid.v : compose_assoc -/
theorem compose_assoc (f g h : Transform) :
    composeTransform f (composeTransform g h) = composeTransform (composeTransform f g) h := rfl

/-- ORACLE: geometry-metric/TowerGrid.v : compose_id_right -/
theorem compose_id_right (f : Transform) : composeTransform f identityTransform = f := rfl

def level0Expressible (t : Transform) : Prop := t = identityTransform
def level0Needed (t : Transform) : Prop := t ≠ identityTransform

/-- ORACLE: geometry-metric/TowerGrid.v : level0_separation -/
theorem level0_separation (t : Transform) (h : level0Needed t) : ¬ level0Expressible t := h

def pointwise (f : ℕ → ℕ) : Transform := fun g r c => f (g r c)
def coordmap (sigma : ℕ → ℕ → ℕ × ℕ) (_rows _cols : ℕ) : Transform :=
  fun g r c => match sigma r c with | (r', c') => g r' c'

inductive Level1 : Transform → Prop
  | id : Level1 identityTransform
  | pointwise (f) : Level1 (pointwise f)
  | coordmap (sigma rows cols) : Level1 (coordmap sigma rows cols)
  | compose (t1 t2) : Level1 t1 → Level1 t2 → Level1 (composeTransform t1 t2)

structure Component where
  color : ℕ
  cells : List (ℕ × ℕ)

/-- The file's `Parameter`s and `Axiom`s (uninterpreted functions). -/
structure Params where
  extract : Grid → ℕ → ℕ → List Component
  place : Grid → Component → Grid → Grid
  spread : Grid → ℕ → ℕ → Grid
  overlay : Grid → ℕ → ℕ → Grid
  mirror : Grid → ℕ → ℕ → Grid

variable (P : Params)

def forEachObject (inner : Transform) (rows cols : ℕ) : Transform :=
  fun g => (P.extract g rows cols).foldl (fun acc comp => P.place acc comp (inner g)) g

def conditional (pred : Grid → Bool) (t1 t2 : Transform) : Transform :=
  fun g => if pred g then t1 g else t2 g

/-- `TowerGrid.v : fixpoint_iter` (its body is `if true then g else …`). -/
def fixpointIter (t : Transform) : ℕ → Grid → Grid
  | 0, g => g
  | n + 1, g => if true then g else fixpointIter t n (t g)

def fixpoint (t : Transform) (maxIter _rows _cols : ℕ) : Transform :=
  fun g => fixpointIter t maxIter g

def selectAndTransform (pred : Component → Bool) (inner : Transform) (rows cols : ℕ) :
    Transform :=
  fun g => ((P.extract g rows cols).filter pred).foldl
    (fun acc comp => P.place acc comp (inner g)) g

inductive Level2 : Transform → Prop
  | ofL1 (t) : Level1 t → Level2 t
  | foreach (inner rows cols) : Level1 inner → Level2 (forEachObject P inner rows cols)
  | conditional (pred t1 t2) : Level2 t1 → Level2 t2 → Level2 (conditional pred t1 t2)
  | fixpoint (inner maxIter rows cols) : Level2 inner → Level2 (fixpoint inner maxIter rows cols)
  | select (pred inner rows cols) : Level1 inner → Level2 (selectAndTransform P pred inner rows cols)
  | compose (t1 t2) : Level2 t1 → Level2 t2 → Level2 (composeTransform t1 t2)

def countObjects (g : Grid) (rows cols : ℕ) : ℕ := (P.extract g rows cols).length

def encodeCount (row col : ℕ) (g : Grid) (rows cols : ℕ) : Grid :=
  fun r c => if (r == row && c == col) then countObjects P g rows cols else g r c

def computedTransform (compute : Grid → ℕ → ℕ → ℕ) (use : ℕ → Transform) (rows cols : ℕ) :
    Transform := fun g => use (compute g rows cols) g

inductive Level3 : Transform → Prop
  | ofL2 (t) : Level2 P t → Level3 t
  | encode (row col rows cols) : Level3 (fun g => encodeCount P row col g rows cols)
  | computed (compute use rows cols) : (∀ n, Level2 P (use n)) →
      Level3 (computedTransform compute use rows cols)
  | compose (t1 t2) : Level3 t1 → Level3 t2 → Level3 (composeTransform t1 t2)

def selfTile (g : Grid) (rows cols : ℕ) : Grid :=
  fun r c =>
    if (decide (r / rows < rows) && decide (c / cols < cols)) then
      (if !(g (r / rows) (c / cols) == 0) then g (r % rows) (c % cols) else 0)
    else 0

def extractByColor (_color : ℕ) (g : Grid) (_rows _cols minR minC outRows outCols : ℕ) : Grid :=
  fun r c => if (decide (r < outRows) && decide (c < outCols)) then g (minR + r) (minC + c) else 0

inductive Level4 : Transform → Prop
  | ofL3 (t) : Level3 P t → Level4 t
  | selfTile (rows cols) : Level4 (fun g => selfTile g rows cols)
  | extract (color rows cols minR minC outR outC) :
      Level4 (fun g => extractByColor color g rows cols minR minC outR outC)
  | spread (rows cols) : Level4 (fun g => P.spread g rows cols)
  | overlay (rows cols) : Level4 (fun g => P.overlay g rows cols)
  | mirror (rows cols) : Level4 (fun g => P.mirror g rows cols)
  | compose (t1 t2) : Level4 t1 → Level4 t2 → Level4 (composeTransform t1 t2)

/-- ORACLE: geometry-metric/TowerGrid.v : level0_in_level1 -/
theorem level0_in_level1 (t : Transform) (h : level0Expressible t) : Level1 t := by
  rw [h]; exact .id

/-- ORACLE: geometry-metric/TowerGrid.v : level1_in_level2 -/
theorem level1_in_level2 (t : Transform) (h : Level1 t) : Level2 P t := .ofL1 t h

/-- ORACLE: geometry-metric/TowerGrid.v : level2_in_level3 -/
theorem level2_in_level3 (t : Transform) (h : Level2 P t) : Level3 P t := .ofL2 t h

/-- ORACLE: geometry-metric/TowerGrid.v : domain_monotone_chain -/
theorem domain_monotone_chain (t : Transform) (h : level0Expressible t) : Level3 P t :=
  .ofL2 t (.ofL1 t (level0_in_level1 t h))

/-- ORACLE: geometry-metric/TowerGrid.v : vanishing_unit_0_1 -/
theorem vanishing_unit_0_1 (f : ℕ → ℕ) (_h : (∀ x, f x = x) ∨ (∃ x, f x ≠ x))
    (hne : ∃ x, f x ≠ x) : ¬ level0Expressible (pointwise f) ∧ Level1 (pointwise f) := by
  refine ⟨fun h => ?_, .pointwise f⟩
  obtain ⟨x, hx⟩ := hne
  exact hx (congrFun (congrFun (congrFun h (fun _ _ => x)) 0) 0)

/-- ORACLE: geometry-metric/TowerGrid.v : vanishing_unit_1_2 -/
theorem vanishing_unit_1_2 (inner : Transform) (rows cols : ℕ) (h : Level1 inner) :
    Level2 P (forEachObject P inner rows cols) := .foreach inner rows cols h

/-- ORACLE: geometry-metric/TowerGrid.v : vanishing_unit_1_2_cond -/
theorem vanishing_unit_1_2_cond (pred : Grid → Bool) (t1 t2 : Transform) (h1 : Level2 P t1)
    (h2 : Level2 P t2) : Level2 P (conditional pred t1 t2) := .conditional pred t1 t2 h1 h2

/-- ORACLE: geometry-metric/TowerGrid.v : vanishing_unit_2_3 -/
theorem vanishing_unit_2_3 (row col rows cols : ℕ) :
    Level3 P (fun g => encodeCount P row col g rows cols) := .encode row col rows cols

/-- ORACLE: geometry-metric/TowerGrid.v : level3_in_level4 -/
theorem level3_in_level4 (t : Transform) (h : Level3 P t) : Level4 P t := .ofL3 t h

/-- ORACLE: geometry-metric/TowerGrid.v : domain_monotone_chain_4 -/
theorem domain_monotone_chain_4 (t : Transform) (h : level0Expressible t) : Level4 P t :=
  .ofL3 t (domain_monotone_chain P t h)

/-- ORACLE: geometry-metric/TowerGrid.v : vanishing_unit_3_4 -/
theorem vanishing_unit_3_4 (rows cols : ℕ) : Level4 P (fun g => selfTile g rows cols) :=
  .selfTile rows cols

/-! ### The first two conjuncts of the Admitted `tower_strictly_ascending` -/

/-- A transform is local if each output cell is a fixed function of one fixed input cell. -/
def Local (t : Transform) : Prop :=
  ∃ (f : ℕ → ℕ) (σ : ℕ → ℕ → ℕ × ℕ), ∀ g r c, t g r c = f (g (σ r c).1 (σ r c).2)

/-- Every level-1 transform is local. -/
theorem level1_local (t : Transform) (h : Level1 t) : Local t := by
  induction h with
  | id => exact ⟨fun x => x, fun r c => (r, c), fun _ _ _ => rfl⟩
  | pointwise f => exact ⟨f, fun r c => (r, c), fun _ _ _ => rfl⟩
  | coordmap sigma rows cols =>
    refine ⟨fun x => x, sigma, fun g r c => ?_⟩
    simp only [coordmap]
  | compose t1 t2 _ _ ih1 ih2 =>
    obtain ⟨f1, σ1, h1⟩ := ih1
    obtain ⟨f2, σ2, h2⟩ := ih2
    refine ⟨fun x => f1 (f2 x), fun r c => σ2 (σ1 r c).1 (σ1 r c).2, fun g r c => ?_⟩
    simp only [composeTransform]
    rw [h1, h2]

/-- Level 1 strictly extends level 0 (Rocq's own argument, `pointwise S`). -/
theorem tower_L1_not_L0 : ∃ t, Level1 t ∧ ¬ level0Expressible t :=
  ⟨pointwise Nat.succ, .pointwise _, fun h =>
    Nat.succ_ne_self 0 (congrFun (congrFun (congrFun h (fun _ _ => 0)) 0) 0)⟩

/-- The witness: constant `5` on grids with `g 0 0 = 0`, the identity otherwise. -/
def condWitness : Transform :=
  conditional (fun g => g 0 0 == 0) (pointwise fun _ => 5) identityTransform

theorem condWitness_not_local : ¬ Local condWitness := by
  rintro ⟨f, σ, h⟩
  let A : Grid := fun r c => if r = 0 ∧ c = 0 then 1 else 0
  have hA : ∀ r c, A r c = 0 ∨ A r c = 1 := by
    intro r c; simp only [A]; split <;> simp
  have hz : f 0 = 5 := by
    have := h (fun _ _ => 0) 0 0
    simpa [condWitness, conditional, pointwise] using this.symm
  have h00 : f (A (σ 0 0).1 (σ 0 0).2) = 1 := by
    have := h A 0 0
    simpa [condWitness, conditional, identityTransform, A] using this.symm
  have h10 : f (A (σ 1 0).1 (σ 1 0).2) = 0 := by
    have := h A 1 0
    simpa [condWitness, conditional, identityTransform, A] using this.symm
  have h1 : f 1 = 1 := by
    rcases hA (σ 0 0).1 (σ 0 0).2 with e | e <;> rw [e] at h00
    · rw [hz] at h00; exact absurd h00 (by decide)
    · exact h00
  rcases hA (σ 1 0).1 (σ 1 0).2 with e | e <;> rw [e] at h10
  · rw [hz] at h10; exact absurd h10 (by decide)
  · rw [h1] at h10; exact absurd h10 (by decide)

/-- Level 2 strictly extends level 1, for every interpretation of the parameters. -/
theorem tower_L2_not_L1 : ∃ t, Level2 P t ∧ ¬ Level1 t :=
  ⟨condWitness, .conditional _ _ _ (.ofL1 _ (.pointwise _)) (.ofL1 _ .id),
    fun h => condWitness_not_local (level1_local _ h)⟩

/-! ### Gap analysis -/

structure GapAnalysis where
  wrongCount : ℕ
  totalCells : ℕ
  dimChanged : Bool
  newColors : ℕ
  objectDelta : ℕ
  bestLoss : ℕ

def gapIsEmpty (g : GapAnalysis) : Prop := g.bestLoss = 0

def towerStepGap (old : Transform → Prop) (gap : GapAnalysis)
    (synth : GapAnalysis → List Transform) : Transform → Prop :=
  fun t => old t ∨ t ∈ synth gap

/-- ORACLE: geometry-metric/TowerGrid.v : tower_step_gap_monotone -/
theorem tower_step_gap_monotone (old : Transform → Prop) (gap : GapAnalysis)
    (synth : GapAnalysis → List Transform) (t : Transform) (h : old t) :
    towerStepGap old gap synth t := Or.inl h

/-- ORACLE: geometry-metric/TowerGrid.v : tower_step_gap_empty -/
theorem tower_step_gap_empty (old : Transform → Prop) (gap : GapAnalysis)
    (synth : GapAnalysis → List Transform) (_h : gapIsEmpty gap)
    (hs : ∀ t, t ∈ synth gap → old t) (t : Transform) : towerStepGap old gap synth t ↔ old t :=
  ⟨fun h => h.elim id (hs t), Or.inl⟩

/-- The "termination" statement is satisfied by one step (`max_levels` is unused).
  ORACLE: geometry-metric/TowerGrid.v : ghs_loop_terminates -/
theorem ghs_loop_terminates (_maxLevels : ℕ) (old : Transform → Prop) (gap : GapAnalysis)
    (synth : GapAnalysis → List Transform) :
    ∃ final : Transform → Prop, (∀ t, old t → final t) ∧
      (∀ t, final t → old t ∨ t ∈ synth gap) :=
  ⟨towerStepGap old gap synth, fun _ h => Or.inl h, fun _ h => h⟩

end TDLean.Geometry.CoqCover5
