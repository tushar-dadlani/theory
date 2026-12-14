/-
  TDLean.ARC.Components -- 4-connected components by fuel-bounded BFS
  (`ARC2_NAxisComponents.v`; the same extractor is re-declared in `ARC2_ComponentRules.v`).

  ORACLE: arc-agi/ARC2_NAxisComponents.v, arc-agi/ARC2_ComponentRules.v

  WHAT THE ROCQ FILE PROVES. Bookkeeping only: four neighbours, at most four valid ones,
  the seed lies in its component, `#positions = rows · cols`, `#components ≤ rows · cols`,
  and that the `option`-valued wrappers (`count_components`, `filter_by_color`,
  `extract_objects`, …) always return `Some` (they are `Some` of a total function). Its
  banner says the components "partition the grid", that the BFS is "proven terminating", and
  that "two cells are in the same component iff their Gaussian coordinates differ by a sum of
  unit vectors {±1, ±i}". None of the three is proved; the last is false (every two lattice
  points differ by such a sum, yet `[[1,0],[0,1]]` has two components), and the first fails
  on ragged grids (`ragged_cell_missed`: `in_bounds` uses the first row's length).

  HERE. The extractor is computable. Proved in general and absent in Rocq: every position of
  `component_at g p` has the seed's colour (`componentAt_sound`) and lies in the grid when the
  seed does (`componentAt_inBounds`). Completeness and disjointness are checked by evaluation
  on explicit grids (`components_examples`).
-/
import TDLean.ARC.Grid
import Mathlib.Data.List.Sort

namespace TDLean.ARC.Components

open TDLean.ARC

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : Pos -/
abbrev Pos := Nat × Nat

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : cell_at -/
def cellAt (g : Grid) (p : Pos) : Nat := (g.getD p.1 []).getD p.2 0

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : in_bounds -/
def inBounds (g : Grid) (p : Pos) : Bool := decide (p.1 < gridRows g) && decide (p.2 < gridCols g)

/-- `pred0` is truncated predecessor.
  ORACLE: arc-agi/ARC2_NAxisComponents.v : cell_neighbors, pred0 -/
def cellNeighbors (p : Pos) : List Pos :=
  [(p.1 - 1, p.2), (p.1 + 1, p.2), (p.1, p.2 - 1), (p.1, p.2 + 1)]

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : cell_neighbors_length -/
theorem cellNeighbors_length (p : Pos) : (cellNeighbors p).length = 4 := rfl

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : valid_neighbors -/
def validNeighbors (g : Grid) (p : Pos) : List Pos := (cellNeighbors p).filter (inBounds g)

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : valid_neighbors_le_4 -/
theorem validNeighbors_le_four (g : Grid) (p : Pos) : (validNeighbors g p).length ≤ 4 :=
  (List.length_filter_le _ _).trans (le_of_eq (cellNeighbors_length p))

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : pos_in_list, pos_eqb -/
def posInList (p : Pos) : List Pos → Bool
  | [] => false
  | x :: rest => (p == x) || posInList p rest

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v -- auxiliary to this port -/
theorem posInList_iff (p : Pos) (xs : List Pos) : posInList p xs = true ↔ p ∈ xs := by
  induction xs with
  | nil => simp [posInList]
  | cons x xs ih => simp [posInList, ih]

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : pos_insert -/
def posInsert (p : Pos) (xs : List Pos) : List Pos := if posInList p xs then xs else p :: xs

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : pos_insert_mem -/
theorem posInsert_mem (p : Pos) (xs : List Pos) : p ∈ posInsert p xs := by
  unfold posInsert; split
  · exact (posInList_iff _ _).1 (by assumption)
  · simp

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v -- auxiliary to this port -/
theorem mem_posInsert {p q : Pos} {xs : List Pos} : q ∈ posInsert p xs ↔ q = p ∨ q ∈ xs := by
  unfold posInsert; split
  · rename_i h
    have := (posInList_iff _ _).1 h
    constructor
    · exact Or.inr
    · rintro (rfl | h'); exacts [this, h']
  · simp

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : new_neighbors, not_visited -/
def newNeighbors (visited cands : List Pos) : List Pos :=
  cands.filter (fun p => !posInList p visited)

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : bfs_step -/
def bfsStep (g : Grid) (target : Nat) (frontier visited : List Pos) : List Pos × List Pos :=
  let nb := frontier.flatMap (validNeighbors g)
  let same := nb.filter (fun p => cellAt g p == target)
  let nf := newNeighbors visited same
  (nf, nf.foldl (fun acc p => posInsert p acc) visited)

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : bfs -/
def bfs : Nat → Grid → Nat → List Pos → List Pos → List Pos
  | 0, _, _, _, visited => visited
  | _ + 1, _, _, [], visited => visited
  | f + 1, g, t, fr@(_ :: _), visited =>
      bfs f g t (bfsStep g t fr visited).1 (bfsStep g t fr visited).2

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : component_at -/
def componentAt (g : Grid) (p : Pos) : List Pos :=
  bfs (gridRows g * gridCols g + 1) g (cellAt g p) [p] [p]

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v -- auxiliary to this port -/
theorem mem_foldl_posInsert (nf : List Pos) :
    ∀ (v : List Pos) (q : Pos), q ∈ nf.foldl (fun acc p => posInsert p acc) v ↔ q ∈ v ∨ q ∈ nf := by
  induction nf with
  | nil => simp
  | cons x xs ih =>
      intro v q
      simp only [List.foldl_cons, ih, mem_posInsert, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        exacts [.inr (.inl h), .inl h, .inr (.inr h)]
      · rintro (h | h | h)
        exacts [.inl (.inr h), .inl (.inl h), .inr h]

/-- Everything BFS adds has the target colour and lies in the grid.
  ORACLE: arc-agi/ARC2_NAxisComponents.v -- auxiliary to this port -/
theorem mem_bfs (g : Grid) (t : Nat) :
    ∀ (f : Nat) (fr v : List Pos) (q : Pos), q ∈ bfs f g t fr v →
      q ∈ v ∨ (cellAt g q = t ∧ inBounds g q = true) := by
  intro f
  induction f with
  | zero => intro fr v q h; exact Or.inl (by simpa [bfs] using h)
  | succ f ih =>
      intro fr v q h
      cases fr with
      | nil => exact Or.inl (by simpa [bfs] using h)
      | cons x xs =>
          simp only [bfs] at h
          rcases ih _ _ q h with h1 | h1
          · simp only [bfsStep, mem_foldl_posInsert] at h1
            rcases h1 with h1 | h1
            · exact Or.inl h1
            · simp only [newNeighbors, List.mem_filter, List.mem_flatMap, validNeighbors,
                beq_iff_eq] at h1
              obtain ⟨⟨⟨_, _, h2⟩, h3⟩, _⟩ := h1
              exact Or.inr ⟨h3, h2.2⟩
          · exact Or.inr h1

/-- BFS never forgets a visited position.
  ORACLE: arc-agi/ARC2_NAxisComponents.v : bfs_preserves_visited, fold_pos_insert_preserves,
  pos_insert_preserves -/
theorem bfs_preserves (g : Grid) (t : Nat) :
    ∀ (f : Nat) (fr v : List Pos) (q : Pos), q ∈ v → q ∈ bfs f g t fr v := by
  intro f
  induction f with
  | zero => intro _ _ _ h; simpa [bfs] using h
  | succ f ih =>
      intro fr v q h
      cases fr with
      | nil => simpa [bfs] using h
      | cons x xs =>
          simp only [bfs]
          exact ih _ _ q (by simp only [bfsStep, mem_foldl_posInsert]; exact Or.inl h)

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : seed_in_component_clean -/
theorem seed_in_component (g : Grid) (p : Pos) : p ∈ componentAt g p :=
  bfs_preserves g _ _ _ _ p (by simp)

/-- Every position of a component has the seed's colour. Absent in Rocq.
  ORACLE: arc-agi/ARC2_NAxisComponents.v : component_at -/
theorem componentAt_sound (g : Grid) (p q : Pos) (h : q ∈ componentAt g p) :
    cellAt g q = cellAt g p := by
  rcases mem_bfs g _ _ _ _ q h with h1 | h1
  · rw [List.mem_singleton.1 h1]
  · exact h1.1

/-- A component of an in-bounds seed stays in the grid. Absent in Rocq.
  ORACLE: arc-agi/ARC2_NAxisComponents.v : component_at, in_bounds -/
theorem componentAt_inBounds (g : Grid) (p q : Pos) (hp : inBounds g p = true)
    (h : q ∈ componentAt g p) : inBounds g q = true := by
  rcases mem_bfs g _ _ _ _ q h with h1 | h1
  · rw [List.mem_singleton.1 h1]; exact hp
  · exact h1.2

/-- Rocq's `range k` (`range k ++ [k]`) is `List.range`.
  ORACLE: arc-agi/ARC2_NAxisComponents.v : all_positions, range -/
def allPositions (g : Grid) : List Pos :=
  (List.range (gridRows g)).flatMap (fun r => (List.range (gridCols g)).map (fun c => (r, c)))

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : all_positions_count, range_length,
  flat_map_row_length -/
theorem allPositions_length (g : Grid) : (allPositions g).length = gridRows g * gridCols g := by
  simp only [allPositions]
  induction gridRows g with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : extract_components_aux -/
def extractComponentsAux (g : Grid) : List Pos → List Pos → List (List Pos)
  | [], _ => []
  | p :: rest, visited =>
      if posInList p visited then extractComponentsAux g rest visited
      else if cellAt g p == 0 then extractComponentsAux g rest (p :: visited)
      else componentAt g p :: extractComponentsAux g rest (componentAt g p ++ visited)

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : components -/
def components (g : Grid) : List (List Pos) := extractComponentsAux g (allPositions g) []

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : extract_components_aux_length_le -/
theorem extractComponentsAux_length_le (g : Grid) :
    ∀ ps v, (extractComponentsAux g ps v).length ≤ ps.length := by
  intro ps
  induction ps with
  | nil => intro; simp [extractComponentsAux]
  | cons p rest ih =>
      intro v
      simp only [extractComponentsAux]
      split
      · exact (ih v).trans (by simp)
      · split
        · exact (ih _).trans (by simp)
        · simpa using ih _

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : components_count_bounded,
  count_components_bounded, count_components_total -/
theorem components_count_bounded (g : Grid) : (components g).length ≤ gridRows g * gridCols g :=
  allPositions_length g ▸ extractComponentsAux_length_le g _ _

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : component_color -/
def componentColor (g : Grid) : List Pos → Nat
  | [] => 0
  | p :: _ => cellAt g p

/-- Rocq's insertion sort `sort_sizes` is mathlib's `List.insertionSort (· ≤ ·)`.
  ORACLE: arc-agi/ARC2_NAxisComponents.v : size_signature, sort_sizes, insert_sorted -/
def sizeSignature (g : Grid) : List Nat :=
  ((components g).map List.length).insertionSort (· ≤ ·)

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : NVerdict, n_verdict_for -/
def nVerdictFor (gIn gOut : Grid) : Bool × Bool :=
  ((components gIn).length == (components gOut).length, sizeSignature gIn == sizeSignature gOut)

/-- ORACLE: arc-agi/ARC2_NAxisComponents.v : n_verdict_self_holds, count_invariant_refl,
  size_invariant_refl -/
theorem nVerdict_self (g : Grid) : nVerdictFor g g = (true, true) :=
  Prod.ext (beq_iff_eq.2 rfl) (beq_iff_eq.2 rfl)

/-- Evaluated examples (absent in Rocq, which never runs the extractor):
  three components with sizes `2, 2, 1`; diagonal neighbours are separate (`4`-connectivity),
  so the "Gaussian" characterisation in the banner is false; components are pairwise
  disjoint and their colours are read correctly.
  ORACLE: arc-agi/ARC2_NAxisComponents.v : components, extract_objects -/
theorem components_examples :
    ((components [[1, 1, 0], [0, 0, 2], [3, 0, 2]]).map List.length = [2, 2, 1]) ∧
      ((components [[1, 1, 0], [0, 0, 2], [3, 0, 2]]).map
        (componentColor [[1, 1, 0], [0, 0, 2], [3, 0, 2]]) = [1, 2, 3]) ∧
      (components [[1, 0], [0, 1]]).length = 2 ∧
      ((components [[1, 1, 0], [0, 0, 2], [3, 0, 2]]).flatten).Nodup ∧
      (components [[5, 5, 5], [5, 0, 5], [5, 5, 5]]).map List.length = [8] := by
  decide +kernel

/-- On a ragged grid the bounds use the first row, so cells are missed: the `5` of
  `[[1], [0, 0, 5]]` is in no component.
  ORACLE: arc-agi/ARC2_NAxisComponents.v : in_bounds, grid_cols -/
theorem ragged_cell_missed : components [[1], [0, 0, 5]] = [[(0, 0)]] := by decide +kernel

end TDLean.ARC.Components
