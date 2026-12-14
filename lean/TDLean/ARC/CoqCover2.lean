/-
  TDLean.ARC.CoqCover2 -- the unnamed results of `arc-agi/ARC2_NAxisComponents.v` and
  `arc-agi/ARC2_ComponentRules.v` (phase 2 of the Coq -> Lean migration).

  Honest summary. The "N-axis Kleisli arrows" `count_components`, `filter_by_color`,
  `extract_objects`, `count_delta` are `Some (...)` of a total function, so their
  "totality" theorems are `⟨_, rfl⟩`. `pos_eqb` is `==` on `Nat × Nat`. The real content
  (BFS soundness, component bounds) is in `TDLean.ARC.Components` and
  `TDLean.ARC.ComponentRules`; here the remaining statements are restated over those
  definitions. The "phase" map sends 12 of 14 families to `N`.
-/
import TDLean.ARC.ComponentRules

namespace TDLean.ARC.CoqCover2

open TDLean.ARC TDLean.ARC.Components

/-! ## `ARC2_NAxisComponents.v` -/
namespace NC

/-- Rocq's `pos_eqb`. -/
def posEqb (p q : Pos) : Bool := (p.1 == q.1) && (p.2 == q.2)

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : pos_eqb_refl pos_eqb_eq -/
theorem posEqb_refl_eq : (∀ p, posEqb p p = true) ∧ (∀ p q, posEqb p q = true → p = q) := by
  refine ⟨fun p => by
    unfold posEqb; rw [beq_iff_eq.2 (rfl : p.1 = p.1), beq_iff_eq.2 (rfl : p.2 = p.2)]; rfl,
    fun p q h => ?_⟩
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  simp only [posEqb, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, h.2]

/-- `posInList` (whose test is `==` on pairs, i.e. Rocq's `pos_eqb`) distributes over append.
  ORACLE: arc-agi/ARC2_NAxisComponents.v : pos_in_list_app pos_in_list_cons -/
theorem posInList_app_cons (p : Pos) (xs ys : List Pos) (x : Pos) :
    posInList p (xs ++ ys) = (posInList p xs || posInList p ys) ∧
    posInList p (x :: xs) = (posEqb p x || posInList p xs) := by
  refine ⟨?_, ?_⟩
  · induction xs with
    | nil => rfl
    | cons z zs ih => simp only [List.cons_append, posInList, ih, Bool.or_assoc]
  · obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := x
    simp only [posInList, posEqb]
    congr 1

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : new_neighbors_le -/
theorem newNeighbors_le (visited cands : List Pos) :
    (newNeighbors visited cands).length ≤ cands.length := List.length_filter_le _ _

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : flat_map_const_length -/
theorem flatMap_const_length {A B : Type} (l : List A) (cs : List B) :
    (l.flatMap (fun _ => cs.map (fun x => x))).length = l.length * cs.length := by
  induction l with
  | nil => simp
  | cons x rest ih => simp [List.flatMap_cons, Nat.succ_mul, Nat.add_comm]

/-- Rocq's option-valued "Kleisli arrows" (`TN := option`). -/
def countComponents (g : Grid) : Option Nat := some (components g).length
def filterByColor (target : Nat) (g : Grid) : Option (List (List Pos)) :=
  some ((components g).filter (fun comp => componentColor g comp == target))
def extractObjects (g : Grid) : Option (List (Nat × List Pos)) :=
  some ((components g).map (fun comp => (componentColor g comp, comp)))
def countDelta (gIn gOut : Grid) : Option (Nat × Nat) :=
  some ((components gIn).length, (components gOut).length)
def countInvariant (gIn gOut : Grid) : Option Nat :=
  if (components gIn).length == (components gOut).length then some (components gIn).length
  else none
def sizeInvariant (gIn gOut : Grid) : Option (List Nat) :=
  if sizeSignature gIn == sizeSignature gOut then some (sizeSignature gIn) else none
def nSearchComponents : List (Grid × Grid) → Option (Bool × Bool)
  | [] => none
  | (gi, go) :: _ => some (nVerdictFor gi go)

/-- All of them are `some` of a total function.
  ORACLE: arc-agi/ARC2_NAxisComponents.v : filter_by_color_total extract_objects_total extract_objects_count_matches count_delta_total n_search_components_total_when_demos -/
theorem arrows_total :
    (∀ t g, ∃ cs, filterByColor t g = some cs) ∧ (∀ g, ∃ os, extractObjects g = some os) ∧
    (∀ g os, extractObjects g = some os → os.length = (components g).length) ∧
    (∀ gi go, ∃ d, countDelta gi go = some d) ∧
    (∀ p rest, ∃ v, nSearchComponents (p :: rest) = some v) := by
  refine ⟨fun _ _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun g os h => ?_, fun _ _ => ⟨_, rfl⟩,
    fun p _ => ⟨nVerdictFor p.1 p.2, rfl⟩⟩
  simp only [extractObjects, Option.some.injEq] at h
  rw [← h, List.length_map]

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : N_AXIS_COMPONENTS_OK -/
theorem n_axis_components_ok :
    (∀ p, (cellNeighbors p).length = 4) ∧ (∀ g p, (validNeighbors g p).length ≤ 4) ∧
    (∀ g p, posInList p (componentAt g p) = true) ∧
    (∀ g, (components g).length ≤ gridRows g * gridCols g) ∧
    (∀ g, ∃ n, countComponents g = some n) ∧ (∀ t g, ∃ cs, filterByColor t g = some cs) ∧
    (∀ g, ∃ os, extractObjects g = some os) ∧
    (∀ g, countInvariant g g = some (components g).length) ∧
    (∀ g, sizeInvariant g g = some (sizeSignature g)) ∧
    (∀ p rest, ∃ v, nSearchComponents (p :: rest) = some v) ∧
    (∀ g, (nVerdictFor g g).1 = true ∧ (nVerdictFor g g).2 = true) := by
  refine ⟨cellNeighbors_length, validNeighbors_le_four,
    fun g p => (posInList_iff _ _).2 (seed_in_component g p), components_count_bounded,
    fun _ => ⟨_, rfl⟩, arrows_total.1, arrows_total.2.1,
    fun g => by rw [countInvariant, if_pos (beq_iff_eq.2 rfl)],
    fun g => by rw [sizeInvariant, if_pos (beq_iff_eq.2 rfl)], arrows_total.2.2.2.2,
    fun g => by rw [nVerdict_self]; exact ⟨rfl, rfl⟩⟩

end NC

/-! ## `ARC2_ComponentRules.v` -/
namespace CR

open TDLean.ARC.ComponentRules

inductive Sym3 | I | N | F
  deriving DecidableEq

def familyPhase : NRuleFamily → Sym3
  | .preserve => .I
  | .unknown => .F
  | _ => .N

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : family_phase_total component_families_are_N_phase -/
theorem familyPhase_facts :
    (∀ f, familyPhase f = .I ∨ familyPhase f = .N ∨ familyPhase f = .F) ∧
    (familyPhase .keepLargest = .N ∧ familyPhase .keepSmallest = .N ∧
      familyPhase .recolorBySize = .N ∧ familyPhase .countToColor = .N ∧
      familyPhase .fillBackground = .N) := by
  refine ⟨fun f => ?_, rfl, rfl, rfl, rfl, rfl⟩
  cases f <;> simp [familyPhase]

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : detect_component_rule_total -/
theorem detectComponentRule_total (gIn gOut : Grid) :
    detectComponentRule gIn gOut = .keepLargest ∨ detectComponentRule gIn gOut = .keepSmallest ∨
    detectComponentRule gIn gOut = .recolorBySize ∨ detectComponentRule gIn gOut = .countToColor ∨
    detectComponentRule gIn gOut = .fillBackground ∨ detectComponentRule gIn gOut = .unknown := by
  unfold detectComponentRule
  split_ifs <;> simp

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : pos_eqb_refl components_bounded largest_in_components_total -/
theorem component_facts (g : Grid) :
    (∀ p : Pos, NC.posEqb p p = true) ∧
    (components g).length ≤ (allPositions g).length ∧
    (components g = [] ∨ largestComponent (components g) ∈ components g) :=
  ⟨NC.posEqb_refl_eq.1, extractComponentsAux_length_le g _ _, largest_in_components _⟩

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : COMPONENT_RULES_OK -/
theorem component_rules_ok :
    (familyPhase .keepLargest = .N ∧ familyPhase .keepSmallest = .N ∧
      familyPhase .recolorBySize = .N ∧ familyPhase .countToColor = .N ∧
      familyPhase .fillBackground = .N) ∧
    (∀ gIn gOut, detectComponentRule gIn gOut = .keepLargest ∨
      detectComponentRule gIn gOut = .keepSmallest ∨
      detectComponentRule gIn gOut = .recolorBySize ∨
      detectComponentRule gIn gOut = .countToColor ∨
      detectComponentRule gIn gOut = .fillBackground ∨ detectComponentRule gIn gOut = .unknown) ∧
    (∀ g, gridRows (countToColor g) = 1 ∧ gridCols (countToColor g) = 1) ∧
    (∀ g, fillBackground 0 g = g) ∧
    (∀ g, components g = [] ∨ largestComponent (components g) ∈ components g) ∧
    (∀ g, (components g).length ≤ (allPositions g).length) ∧
    (∀ f, familyPhase f = .I ∨ familyPhase f = .N ∨ familyPhase f = .F) ∧
    (∀ gIn gOut, ComponentRules.deriveFunction gIn gOut gIn = gOut) ∧
    (∀ g, ∃ g', applyComponentRule .countToColor g 0 = some g' ∧ gridRows g' = 1 ∧
      gridCols g' = 1) :=
  ⟨familyPhase_facts.2, detectComponentRule_total, countToColor_dims, fillBackground_zero,
    fun g => largest_in_components _, fun g => (component_facts g).2.1, familyPhase_facts.1,
    ComponentRules.deriveFunction_recovers_demo, fun g => ⟨_, rfl, countToColor_dims g⟩⟩

end CR

end TDLean.ARC.CoqCover2
