/-
  TDLean.ARC.ComponentRules -- the component-aware rules of `ARC2_ComponentRules.v`:
  keep the largest / smallest object, recolour by size rank, count objects, fill the
  background, and a demo-driven detector.

  ORACLE: arc-agi/ARC2_ComponentRules.v

  WHAT THE ROCQ FILE PROVES. That the six-way detector returns one of six values, that
  `count_to_color` is `1 × 1`, that filling with the background colour is the identity, that
  the largest component is one of the components, that the derived function returns the
  demo output on the demo input (circular: its first branch is the lookup), and that a
  `count_to_color` demo is generalised when the three earlier tests fail
  (`derive_count_to_color_applies`). The phase table ("all five families are N-phase") is a
  literal match.

  HERE. All of that, plus (absent in Rocq): the largest/smallest component really is
  maximal/minimal in size (`largestComponent_max`, `smallestComponent_min`), every rule but
  `count_to_color` preserves the grid's shape (`keepLargest_shape`, `recolorBySize_shape`), and
  evaluated examples. Corrected: `count_to_color` and `recolor_by_size` produce values that
  are not ARC colours once a grid has ten objects (`count_to_color_not_color`).
-/
import TDLean.ARC.Components

namespace TDLean.ARC.ComponentRules

open TDLean.ARC TDLean.ARC.Components

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : largest_aux -/
def largestAux : List Pos → Nat → List (List Pos) → List Pos
  | best, _, [] => best
  | best, n, c :: cs => if n < c.length then largestAux c c.length cs else largestAux best n cs

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : largest_component -/
def largestComponent : List (List Pos) → List Pos
  | [] => []
  | c :: cs => largestAux c c.length cs

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : smallest_aux -/
def smallestAux : List Pos → Nat → List (List Pos) → List Pos
  | best, _, [] => best
  | best, n, c :: cs => if c.length < n then smallestAux c c.length cs else smallestAux best n cs

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : smallest_component -/
def smallestComponent : List (List Pos) → List Pos
  | [] => []
  | c :: cs => smallestAux c c.length cs

/-- ORACLE: arc-agi/ARC2_ComponentRules.v -- auxiliary to this port -/
theorem largestAux_spec :
    ∀ (rest : List (List Pos)) (best : List Pos),
      largestAux best best.length rest ∈ best :: rest ∧
        ∀ c ∈ best :: rest, c.length ≤ (largestAux best best.length rest).length := by
  intro rest
  induction rest with
  | nil => intro best; simp [largestAux]
  | cons c cs ih =>
      intro best
      simp only [largestAux]
      split
      · obtain ⟨h1, h2⟩ := ih c
        refine ⟨List.mem_cons_of_mem _ h1, ?_⟩
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact (le_of_lt (by assumption)).trans (h2 c (by simp))
        · exact h2 d hd
      · rename_i hlt
        obtain ⟨h1, h2⟩ := ih best
        refine ⟨?_, ?_⟩
        · rcases List.mem_cons.1 h1 with h | h
          · rw [h]; simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
        · intro d hd
          rcases List.mem_cons.1 hd with rfl | hd
          · exact h2 _ (by simp)
          · rcases List.mem_cons.1 hd with rfl | hd
            · exact (Nat.not_lt.1 hlt).trans (h2 best (by simp))
            · exact h2 d (List.mem_cons_of_mem _ hd)

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : largest_in_components, largest_aux_in -/
theorem largest_in_components (comps : List (List Pos)) :
    comps = [] ∨ largestComponent comps ∈ comps := by
  cases comps with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr (largestAux_spec cs c).1

/-- The largest component is maximal. Absent in Rocq.
  ORACLE: arc-agi/ARC2_ComponentRules.v : largest_component -/
theorem largestComponent_max (comps : List (List Pos)) :
    ∀ c ∈ comps, c.length ≤ (largestComponent comps).length := by
  cases comps with
  | nil => simp
  | cons c cs => exact (largestAux_spec cs c).2

/-- ORACLE: arc-agi/ARC2_ComponentRules.v -- auxiliary to this port -/
theorem smallestAux_spec :
    ∀ (rest : List (List Pos)) (best : List Pos),
      smallestAux best best.length rest ∈ best :: rest ∧
        ∀ c ∈ best :: rest, (smallestAux best best.length rest).length ≤ c.length := by
  intro rest
  induction rest with
  | nil => intro best; simp [smallestAux]
  | cons c cs ih =>
      intro best
      simp only [smallestAux]
      split
      · obtain ⟨h1, h2⟩ := ih c
        refine ⟨List.mem_cons_of_mem _ h1, ?_⟩
        intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact (h2 c (by simp)).trans (le_of_lt (by assumption))
        · exact h2 d hd
      · rename_i hlt
        obtain ⟨h1, h2⟩ := ih best
        refine ⟨?_, ?_⟩
        · rcases List.mem_cons.1 h1 with h | h
          · rw [h]; simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
        · intro d hd
          rcases List.mem_cons.1 hd with rfl | hd
          · exact h2 _ (by simp)
          · rcases List.mem_cons.1 hd with rfl | hd
            · exact (h2 best (by simp)).trans (Nat.not_lt.1 hlt)
            · exact h2 d (List.mem_cons_of_mem _ hd)

/-- The smallest component is minimal and is a component. Absent in Rocq.
  ORACLE: arc-agi/ARC2_ComponentRules.v -- auxiliary to this port -/
theorem smallestComponent_min (comps : List (List Pos)) :
    (comps = [] ∨ smallestComponent comps ∈ comps) ∧
      ∀ c ∈ comps, (smallestComponent comps).length ≤ c.length := by
  cases comps with
  | nil => simp
  | cons c cs => exact ⟨Or.inr (smallestAux_spec cs c).1, (smallestAux_spec cs c).2⟩

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : update_row -/
def updateRow (target v : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | x :: rest, i => (if i == target then v else x) :: updateRow target v rest (i + 1)

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : update_grid -/
def updateGrid (row col v : Nat) : Grid → Nat → Grid
  | [], _ => []
  | r :: rs, i => (if i == row then updateRow col v r 0 else r) :: updateGrid row col v rs (i + 1)

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : set_cell -/
def setCell (p : Pos) (v : Nat) (g : Grid) : Grid := updateGrid p.1 p.2 v g 0

/-- ORACLE: arc-agi/ARC2_ComponentRules.v -- auxiliary to this port -/
theorem updateRow_length (t v : Nat) :
    ∀ (r : List Nat) (i : Nat), (updateRow t v r i).length = r.length
  | [], _ => rfl
  | _ :: rest, i => by simp [updateRow, updateRow_length t v rest (i + 1)]

/-- `set_cell` keeps the shape.
  ORACLE: arc-agi/ARC2_ComponentRules.v -- auxiliary to this port -/
theorem setCell_shape (p : Pos) (v : Nat) (g : Grid) :
    (setCell p v g).map List.length = g.map List.length := by
  suffices h : ∀ (g : Grid) (i : Nat),
      (updateGrid p.1 p.2 v g i).map List.length = g.map List.length from h g 0
  intro g
  induction g with
  | nil => intro; rfl
  | cons r rs ih =>
      intro i
      simp only [updateGrid, List.map_cons, ih]
      split <;> simp [updateRow_length]

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : mask_with_keep_aux -/
def maskWithKeepAux : List Pos → List Pos → Grid → Grid
  | [], _, g => g
  | p :: rest, keep, g =>
      if posInList p keep then maskWithKeepAux rest keep g
      else maskWithKeepAux rest keep (setCell p 0 g)

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : mask_with_keep -/
def maskWithKeep (g : Grid) (keep : List Pos) : Grid := maskWithKeepAux (allPositions g) keep g

/-- ORACLE: arc-agi/ARC2_ComponentRules.v -- auxiliary to this port -/
theorem maskWithKeepAux_shape (keep : List Pos) :
    ∀ (ps : List Pos) (g : Grid),
      (maskWithKeepAux ps keep g).map List.length = g.map List.length := by
  intro ps
  induction ps with
  | nil => intro; rfl
  | cons p rest ih =>
      intro g
      simp only [maskWithKeepAux]
      split
      · exact ih g
      · rw [ih, setCell_shape]

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : keep_largest_component -/
def keepLargestComponent (g : Grid) : Grid := maskWithKeep g (largestComponent (components g))

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : keep_smallest_component -/
def keepSmallestComponent (g : Grid) : Grid := maskWithKeep g (smallestComponent (components g))

/-- Keep-largest / keep-smallest preserve the shape. Absent in Rocq.
  ORACLE: arc-agi/ARC2_ComponentRules.v -- auxiliary to this port -/
theorem keepLargest_shape (g : Grid) :
    (keepLargestComponent g).map List.length = g.map List.length ∧
      (keepSmallestComponent g).map List.length = g.map List.length :=
  ⟨maskWithKeepAux_shape _ _ _, maskWithKeepAux_shape _ _ _⟩

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : insert_by_size -/
def insertBySize (c : List Pos) : List (List Pos) → List (List Pos)
  | [] => [c]
  | x :: rest => if x.length ≤ c.length then c :: x :: rest else x :: insertBySize c rest

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : sort_by_size -/
def sortBySize : List (List Pos) → List (List Pos)
  | [] => []
  | c :: rest => insertBySize c (sortBySize rest)

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : recolor_positions -/
def recolorPositions : Grid → List Pos → Nat → Grid
  | g, [], _ => g
  | g, p :: rest, c => recolorPositions (setCell p c g) rest c

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : apply_color_assignments -/
def applyColorAssignments : Grid → List (List Pos × Nat) → Grid
  | g, [] => g
  | g, (comp, col) :: rest => applyColorAssignments (recolorPositions g comp col) rest

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : enumerate_ranks, enumerate_ranks_aux -/
def enumerateRanks (xs : List (List Pos)) : List (List Pos × Nat) :=
  xs.zipIdx.map (fun p => (p.1, p.2 + 1))

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : recolor_by_size -/
def recolorBySize (g : Grid) : Grid :=
  applyColorAssignments g (enumerateRanks (sortBySize (components g)))

/-- ORACLE: arc-agi/ARC2_ComponentRules.v -- auxiliary to this port -/
theorem recolorPositions_shape : ∀ (g : Grid) (ps : List Pos) (c : Nat),
    (recolorPositions g ps c).map List.length = g.map List.length
  | _, [], _ => rfl
  | g, p :: rest, c => by
      rw [recolorPositions, recolorPositions_shape, setCell_shape]

/-- ORACLE: arc-agi/ARC2_ComponentRules.v -- auxiliary to this port -/
theorem applyColorAssignments_shape : ∀ (g : Grid) (cs : List (List Pos × Nat)),
    (applyColorAssignments g cs).map List.length = g.map List.length
  | _, [] => rfl
  | g, (comp, col) :: rest => by
      rw [applyColorAssignments, applyColorAssignments_shape, recolorPositions_shape]

/-- Recolour-by-size preserves the shape. Absent in Rocq.
  ORACLE: arc-agi/ARC2_ComponentRules.v -- auxiliary to this port -/
theorem recolorBySize_shape (g : Grid) : (recolorBySize g).map List.length = g.map List.length :=
  applyColorAssignments_shape _ _

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : count_to_color -/
def countToColor (g : Grid) : Grid := [[(components g).length]]

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : count_to_color_dims, count_dims_invariant,
  apply_count_to_color_dims -/
theorem countToColor_dims (g : Grid) :
    gridRows (countToColor g) = 1 ∧ gridCols (countToColor g) = 1 := ⟨rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : fill_background, fill_row -/
def fillBackground (target : Nat) (g : Grid) : Grid :=
  g.map (List.map (fun c => if c == 0 then target else c))

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : fill_background_default_is_id, fill_default_id,
  apply_fill_background_default_is_id -/
theorem fillBackground_zero (g : Grid) : fillBackground 0 g = g := by
  simp only [fillBackground]
  conv_rhs => rw [← List.map_id g]
  refine List.map_congr_left (fun r _ => ?_)
  conv_rhs => rw [← List.map_id r]
  refine List.map_congr_left (fun c _ => ?_)
  by_cases h : c = 0
  · rw [if_pos (beq_iff_eq.2 h), h]; rfl
  · rw [if_neg (fun e => h (beq_iff_eq.1 e))]; rfl

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : NRuleFamily -/
inductive NRuleFamily
  | preserve | recolorOnly | flipH | flipV | rotate90 | rotate180 | rotate270 | transpose
  | keepLargest | keepSmallest | recolorBySize | countToColor | fillBackground | unknown
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : first_color_or, colors_in, colors_in_row -/
def firstColorOr (d : Nat) (g : Grid) : Nat := (g.flatten.filter (fun c => c != 0)).headD d

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : detect_component_rule -/
def detectComponentRule (gIn gOut : Grid) : NRuleFamily :=
  if gridEqb gOut (keepLargestComponent gIn) then .keepLargest
  else if gridEqb gOut (keepSmallestComponent gIn) then .keepSmallest
  else if gridEqb gOut (recolorBySize gIn) then .recolorBySize
  else if gridEqb gOut (countToColor gIn) then .countToColor
  else if gridEqb gOut (fillBackground (firstColorOr 1 gOut) gIn) then .fillBackground
  else .unknown

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : apply_component_rule, apply_N_rule -/
def applyComponentRule (f : NRuleFamily) (g : Grid) (target : Nat) : Option Grid :=
  match f with
  | .keepLargest => some (keepLargestComponent g)
  | .keepSmallest => some (keepSmallestComponent g)
  | .recolorBySize => some (recolorBySize g)
  | .countToColor => some (countToColor g)
  | .fillBackground => some (fillBackground target g)
  | _ => none

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : derive_function -/
def deriveFunction (gIn gOut : Grid) (g : Grid) : Grid :=
  if gridEqb g gIn then gOut
  else match applyComponentRule (detectComponentRule gIn gOut) g (firstColorOr 1 gOut) with
    | some g' => g'
    | none => g

/-- Circular: the first branch is the lookup of the demo.
  ORACLE: arc-agi/ARC2_ComponentRules.v : derive_function_recovers_demo -/
theorem deriveFunction_recovers_demo (gIn gOut : Grid) : deriveFunction gIn gOut gIn = gOut := by
  simp [deriveFunction, gridEqb_refl]

/-- ORACLE: arc-agi/ARC2_ComponentRules.v : derive_count_to_color_applies -/
theorem derive_count_to_color_applies (gDemo g : Grid) (hne : gridEqb g gDemo = false)
    (h1 : gridEqb (countToColor gDemo) (keepLargestComponent gDemo) = false)
    (h2 : gridEqb (countToColor gDemo) (keepSmallestComponent gDemo) = false)
    (h3 : gridEqb (countToColor gDemo) (recolorBySize gDemo) = false) :
    deriveFunction gDemo (countToColor gDemo) g = countToColor g := by
  simp [deriveFunction, hne, detectComponentRule, h1, h2, h3, gridEqb_refl, applyComponentRule]

/-- Evaluated examples: keep-largest keeps the first largest object (ties go to the first
  in scan order), keep-smallest the first smallest; recolour-by-size ranks objects
  `1, 2, …` by decreasing size; a keep-largest demo is generalised to a new grid.
  ORACLE: arc-agi/ARC2_ComponentRules.v : keep_largest_component, keep_smallest_component,
  recolor_by_size, derive_function -/
theorem rule_examples :
    keepLargestComponent [[1, 1, 0], [0, 0, 2], [3, 0, 0]] = [[1, 1, 0], [0, 0, 0], [0, 0, 0]] ∧
      keepSmallestComponent [[1, 1, 0], [0, 0, 2], [3, 0, 0]] = [[0, 0, 0], [0, 0, 2], [0, 0, 0]] ∧
      recolorBySize [[4, 4, 0], [0, 0, 0], [7, 0, 0]] = [[1, 1, 0], [0, 0, 0], [2, 0, 0]] ∧
      deriveFunction [[1, 1, 0], [0, 0, 2]] [[1, 1, 0], [0, 0, 0]] [[3, 0, 5], [0, 0, 5]] =
        [[0, 0, 5], [0, 0, 5]] := by
  decide +kernel

/-- A grid with ten objects is sent by `count_to_color` to `[[10]]` and by
  `recolor_by_size` to a grid containing `10`: neither is an ARC colour (`0..9`), so these
  rules leave the `Color10` codomain the benchmarks serialise into.
  ORACLE: arc-agi/ARC2_ComponentRules.v : count_to_color, recolor_by_size -/
theorem count_to_color_not_color :
    countToColor [[1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]] = [[10]] ∧
      10 ∈ (recolorBySize [[1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]]).flatten := by
  decide +kernel

end TDLean.ARC.ComponentRules
