/-
  TDLean.ARC.Grid -- the shared grid core of `arc-agi/ARC2_*.v`.

  ORACLE: arc-agi/ARC2_GeometricTransforms.v, arc-agi/ARC2_Benchmark.v,
          arc-agi/ARC2_ComponentBenchmark.v, arc-agi/ARC2_CategoricalStructure.v

  WHAT THE ROCQ FILES DO. Each of the 29 `ARC2_*.v` files is self-contained and re-declares
  the same primitives (`Grid := list (list nat)` 26 times, `grid_eqb` 22 times, `flip_h`
  16 times, `transpose` 15 times, the `Color10` serialisation 14 times). This module is the
  one Lean copy; the per-file modules import it.

  WHAT IS PROVED HERE THAT ROCQ DOES NOT HAVE.
  * `grid_eqb` is decidable equality (`gridEqb_iff`); Rocq proves only reflexivity.
  * `transpose` (the fuel-driven `heads`/`tails` recursion) is the matrix transpose on
    rectangular grids (`transpose_eq_cols`), and it is an involution exactly when the grid is
    empty or has at least one column (`transpose_transpose`; `transpose_transpose_false` at
    `[[]]`). Rocq never proves anything about `transpose` beyond `transpose [] = []`.
  * Hence `rotate_90` has order 4 on rectangular grids (`rotate90_rotate90`,
    `rotate90_four`), and the eight transforms are pairwise distinct on `[[1,2],[3,4]]`
    (`d4_faithful`), so they do realise D₄ -- which Rocq asserts only in comments
    ("The full group is the dihedral group D_4 of order 8") and in `D4_order := 8`.
  * The serialisation `Color10 ↔ nat` round-trips (`deserialize_serialize`), and
    `serialize ∘ deserialize` is the identity exactly on grids with entries `< 10`.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.List.GetD
import Mathlib.Tactic.DeriveFintype

namespace TDLean.ARC

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : Color, Row, Grid -/
abbrev Grid := List (List Nat)

/-! ## Boolean equality -/

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : nat_list_eqb -/
def natListEqb : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && natListEqb xs ys
  | _, _ => false

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : grid_eqb -/
def gridEqb : Grid → Grid → Bool
  | [], [] => true
  | r :: rs, s :: ss => natListEqb r s && gridEqb rs ss
  | _, _ => false

/-- `nat_list_eqb` decides equality (Rocq proves only `nat_list_eqb_refl`).
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : nat_list_eqb_refl -/
theorem natListEqb_iff : ∀ xs ys : List Nat, natListEqb xs ys = true ↔ xs = ys
  | [], [] => by simp [natListEqb]
  | [], _ :: _ => by simp [natListEqb]
  | _ :: _, [] => by simp [natListEqb]
  | x :: xs, y :: ys => by
      simp only [natListEqb, Bool.and_eq_true, beq_iff_eq, natListEqb_iff xs ys,
        List.cons.injEq]

/-- `grid_eqb` decides equality.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : grid_eqb_refl -/
theorem gridEqb_iff : ∀ g h : Grid, gridEqb g h = true ↔ g = h
  | [], [] => by simp [gridEqb]
  | [], _ :: _ => by simp [gridEqb]
  | _ :: _, [] => by simp [gridEqb]
  | r :: rs, s :: ss => by
      simp only [gridEqb, Bool.and_eq_true, natListEqb_iff, gridEqb_iff rs ss,
        List.cons.injEq]

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem gridEqb_refl (g : Grid) : gridEqb g g = true := (gridEqb_iff g g).2 rfl

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem gridEqb_eq_decide (g h : Grid) : gridEqb g h = decide (g = h) := by
  by_cases e : g = h
  · simp [e, gridEqb_refl]
  · simp only [e, decide_false]
    cases hb : gridEqb g h
    · rfl
    · exact absurd ((gridEqb_iff g h).1 hb) e

/-! ## Geometric transforms -/

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : grid_rows -/
def gridRows (g : Grid) : Nat := g.length

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : grid_cols -/
def gridCols : Grid → Nat
  | [] => 0
  | r :: _ => r.length

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : flip_h -/
def flipH (g : Grid) : Grid := g.map List.reverse

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : flip_v -/
def flipV (g : Grid) : Grid := g.reverse

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : heads -/
def heads : Grid → List Nat
  | [] => []
  | [] :: rs => heads rs
  | (c :: _) :: rs => c :: heads rs

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : tails -/
def tails : Grid → Grid
  | [] => []
  | [] :: rs => tails rs
  | (_ :: r) :: rs => r :: tails rs

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : transpose_aux -/
def transposeAux : Nat → Grid → Grid
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, g@(_ :: _) =>
      if (heads g).length = 0 then [] else heads g :: transposeAux k (tails g)

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : transpose -/
def transpose (g : Grid) : Grid := transposeAux (gridCols g) g

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : rotate_90 -/
def rotate90 (g : Grid) : Grid := flipH (transpose g)

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : rotate_180 -/
def rotate180 (g : Grid) : Grid := flipV (flipH g)

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : rotate_270 -/
def rotate270 (g : Grid) : Grid := flipV (transpose g)

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : flip_h_involution, flip_h_apply_twice -/
theorem flipH_flipH (g : Grid) : flipH (flipH g) = g := by
  simp [flipH]

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : flip_v_involution, flip_v_apply_twice -/
theorem flipV_flipV (g : Grid) : flipV (flipV g) = g := by simp [flipV]

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : flip_h_flip_v_comm -/
theorem flipH_flipV (g : Grid) : flipH (flipV g) = flipV (flipH g) := by
  simp [flipH, flipV, List.map_reverse]

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : rotate_180_involution, rotate_180_apply_twice -/
theorem rotate180_rotate180 (g : Grid) : rotate180 (rotate180 g) = g := by
  unfold rotate180; rw [flipH_flipV, flipV_flipV, flipH_flipH]

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : flip_h_rows, flip_v_rows, rotate_180_rows,
  flip_h_preserves_dims, flip_v_preserves_dims, rotate_180_preserves_dims -/
theorem rows_preserved (g : Grid) :
    gridRows (flipH g) = gridRows g ∧ gridRows (flipV g) = gridRows g ∧
      gridRows (rotate180 g) = gridRows g := by
  simp [gridRows, flipH, flipV, rotate180]

/-! ## Rectangular grids and the transpose -/

/-- Every row has length `w`.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
def IsRect (w : Nat) (g : Grid) : Prop := ∀ r ∈ g, r.length = w

/-- Column `j` of a grid.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
def col (g : Grid) (j : Nat) : List Nat := g.map (fun r => r.getD j 0)

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem heads_of_rect {w : Nat} : ∀ {g : Grid}, IsRect (w + 1) g → heads g = col g 0
  | [], _ => rfl
  | [] :: _, h => absurd (h [] (.head _)).symm (Nat.succ_ne_zero w)
  | (c :: r) :: rs, h => by
      have h' : IsRect (w + 1) rs := fun s hs => h s (List.mem_cons_of_mem _ hs)
      simp [heads, col, heads_of_rect h', List.getD]

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem tails_of_rect {w : Nat} : ∀ {g : Grid}, IsRect (w + 1) g → tails g = g.map List.tail
  | [], _ => rfl
  | [] :: _, h => absurd (h [] (.head _)).symm (Nat.succ_ne_zero w)
  | (c :: r) :: rs, h => by
      have h' : IsRect (w + 1) rs := fun s hs => h s (List.mem_cons_of_mem _ hs)
      simp [tails, tails_of_rect h']

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem heads_of_rect_zero : ∀ {g : Grid}, IsRect 0 g → heads g = []
  | [], _ => rfl
  | [] :: rs, h => heads_of_rect_zero (g := rs) (fun s hs => h s (List.mem_cons_of_mem _ hs))
  | (_ :: _) :: _, h => by simp [IsRect] at h

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem col_tail (g : Grid) (j : Nat) : col (g.map List.tail) j = col g (j + 1) := by
  simp only [col, List.map_map]
  congr 1; funext r; cases r <;> simp [List.getD]

/-- The fuel-driven Rocq `transpose_aux` lists the columns.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : transpose_aux -/
theorem transposeAux_eq_cols : ∀ (w k : Nat) (g : Grid), g ≠ [] → IsRect w g → w ≤ k →
    transposeAux k g = (List.range w).map (col g)
  | 0, 0, g, _, _, _ => by simp [transposeAux]
  | 0, k + 1, [], hne, _, _ => absurd rfl hne
  | 0, k + 1, r :: rs, _, hr, _ => by
      simp [transposeAux, heads_of_rect_zero hr]
  | w + 1, 0, _, _, _, hk => absurd hk (by omega)
  | w + 1, k + 1, [], hne, _, _ => absurd rfl hne
  | w + 1, k + 1, r :: rs, _, hr, hk => by
      have hrect : IsRect w ((r :: rs).map List.tail) := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
        simp [hr t ht]
      have ih := transposeAux_eq_cols w k ((r :: rs).map List.tail) (by simp) hrect (by omega)
      have hh : (heads (r :: rs)).length ≠ 0 := by simp [heads_of_rect hr, col]
      rw [transposeAux, if_neg hh, tails_of_rect hr, ih, heads_of_rect hr,
        List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map]
      congr 1
      exact List.map_congr_left (fun j _ => col_tail (r :: rs) j)

/-- On a nonempty rectangular grid of width `w`, `transpose` is the matrix transpose:
  row `j` of the result is column `j`. Absent in Rocq.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : transpose -/
theorem transpose_eq_cols {w : Nat} {g : Grid} (hne : g ≠ []) (hr : IsRect w g) :
    transpose g = (List.range w).map (col g) := by
  obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hw : gridCols (r :: rs) = w := hr r (by simp)
  unfold transpose; rw [hw]
  exact transposeAux_eq_cols w w _ hne hr le_rfl

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem transpose_rect {w : Nat} {g : Grid} (hne : g ≠ []) (hr : IsRect w g) :
    IsRect g.length (transpose g) := by
  rw [transpose_eq_cols hne hr]
  intro s hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hs
  simp [col]

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem transpose_length {w : Nat} {g : Grid} (hne : g ≠ []) (hr : IsRect w g) :
    (transpose g).length = w := by
  rw [transpose_eq_cols hne hr]; simp

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem getElem_rect {w : Nat} {g : Grid} (hr : IsRect w g) {i : Nat} (hi : i < g.length) :
    (List.range w).map (fun j => g[i].getD j 0) = g[i] := by
  have hl : g[i].length = w := hr _ (List.getElem_mem hi)
  apply List.ext_getElem
  · simp [hl]
  · intro n h1 h2
    simp [List.getElem?_eq_getElem h2]

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem col_getD (g : Grid) (j : Nat) {i : Nat} (hi : i < g.length) :
    (col g j).getD i 0 = g[i].getD j 0 := by
  simp [col, List.getElem?_eq_getElem hi]

/-- `transpose` is an involution on every rectangular grid that is empty or has a column.
  Rocq states only `transpose_nil`.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : transpose_nil, apply_transpose -/
theorem transpose_transpose {w : Nat} {g : Grid} (hr : IsRect w g) (hw : g = [] ∨ 0 < w) :
    transpose (transpose g) = g := by
  rcases hw with rfl | hw
  · rfl
  by_cases hne : g = []
  · subst hne; rfl
  have hT : transpose g ≠ [] := by
    rw [← List.length_pos_iff, transpose_length hne hr]; exact hw
  rw [transpose_eq_cols hT (transpose_rect hne hr)]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [← getElem_rect hr h2, transpose_eq_cols hne hr]
    simp only [col, List.map_map]
    apply List.map_congr_left
    intro j _
    exact col_getD g j h2

/-- The width hypothesis is needed: one empty row is not fixed.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : transpose -/
theorem transpose_transpose_false : transpose (transpose [[]]) ≠ [[]] := by decide

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem col_reverse (g : Grid) (j : Nat) : col g.reverse j = (col g j).reverse := by
  simp [col, List.map_reverse]

/-- `transpose ∘ flip_v = flip_h ∘ transpose` on nonempty rectangular grids.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem transpose_flipV {w : Nat} {g : Grid} (hne : g ≠ []) (hr : IsRect w g) :
    transpose (flipV g) = flipH (transpose g) := by
  have hne' : flipV g ≠ [] := by simpa [flipV] using hne
  have hr' : IsRect w (flipV g) := fun r h => hr r (by simpa [flipV] using h)
  rw [transpose_eq_cols hne' hr', transpose_eq_cols hne hr]
  simp [flipH, flipV, col_reverse, Function.comp_def]

/-- `List.getD_eq_getElem` through core lemmas only (the mathlib proof uses `Classical.choice`). -/
private theorem getD_eq_getElem' (l : List Nat) (d : Nat) {n : Nat} (h : n < l.length) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem col_flipH {w : Nat} {g : Grid} (hr : IsRect w g) {j : Nat} (hj : j < w) :
    col (flipH g) j = col g (w - 1 - j) := by
  simp only [col, flipH, List.map_map]
  apply List.map_congr_left
  intro r hrg
  have hl : r.length = w := hr r hrg
  simp only [Function.comp_apply]
  rw [getD_eq_getElem' _ _ (by simpa [hl] using hj),
    getD_eq_getElem' _ _ (by rw [hl]; omega), List.getElem_reverse]
  congr 1; omega

/-- `transpose ∘ flip_h = flip_v ∘ transpose` on nonempty rectangular grids.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem transpose_flipH {w : Nat} {g : Grid} (hne : g ≠ []) (hr : IsRect w g) :
    transpose (flipH g) = flipV (transpose g) := by
  have hne' : flipH g ≠ [] := by simpa [flipH] using hne
  have hr' : IsRect w (flipH g) := by
    intro r h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    simp [hr s hs]
  rw [transpose_eq_cols hne' hr', transpose_eq_cols hne hr]
  apply List.ext_getElem
  · simp [flipV]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [flipV, List.getElem_map, List.getElem_range, List.getElem_reverse,
      List.length_map, List.length_range]
    rw [col_flipH hr h1]

/-- `rotate_90 ∘ rotate_90 = rotate_180` on rectangular grids with a column. Absent in Rocq.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : rotate_90, rotate_180 -/
theorem rotate90_rotate90 {w : Nat} {g : Grid} (hr : IsRect w g) (hw : 0 < w) :
    rotate90 (rotate90 g) = rotate180 g := by
  by_cases hne : g = []
  · subst hne; rfl
  have hT := transpose_rect hne hr
  have hTne : transpose g ≠ [] := by
    rw [← List.length_pos_iff, transpose_length hne hr]; exact hw
  unfold rotate90 rotate180
  rw [transpose_flipH hTne hT, transpose_transpose hr (Or.inr hw), flipH_flipV]

/-- `rotate_90` has order dividing 4 on rectangular grids with a column (Rocq: comment only,
  "Rotate270 = Rotate90 applied three times"). ORACLE: arc-agi/ARC2_GeometricTransforms.v : rotate_90 -/
theorem rotate90_four {w : Nat} {g : Grid} (hr : IsRect w g) (hw : 0 < w) :
    rotate90 (rotate90 (rotate90 (rotate90 g))) = g := by
  have hr180 : IsRect w (rotate180 g) := by
    intro r h
    simp only [rotate180, flipV, flipH, List.mem_reverse, List.mem_map] at h
    obtain ⟨s, hs, rfl⟩ := h
    simp [hr s hs]
  rw [rotate90_rotate90 hr hw, rotate90_rotate90 hr180 hw, rotate180_rotate180]

/-- `rotate_270 = rotate_90³` on rectangular grids with a column (Rocq: comment only).
  ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem rotate270_eq {w : Nat} {g : Grid} (hr : IsRect w g) (hw : 0 < w) :
    rotate270 g = rotate90 (rotate90 (rotate90 g)) := by
  rw [rotate90_rotate90 hr hw]
  by_cases hne : g = []
  · subst hne; rfl
  have hne' : flipH g ≠ [] := by simpa [flipH] using hne
  have hr' : IsRect w (flipH g) := by
    intro r h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    simp [hr s hs]
  unfold rotate270 rotate90 rotate180
  rw [transpose_flipV hne' hr', transpose_flipH hne hr, flipH_flipH]

/-- The eight transforms, listed as functions.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
def d4 : List (Grid → Grid) :=
  [id, flipH, flipV, rotate90, rotate180, rotate270, transpose, fun g => rotate180 (transpose g)]

/-- The eight are pairwise distinct on `[[1,2],[3,4]]`, so the action is faithful and the
  group generated is D₄ of order 8 (Rocq: `D4_order := 8`, a literal).
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : D4_order_is_8 -/
theorem d4_faithful : (d4.map (fun f => f [[1, 2], [3, 4]])).Nodup := by decide

/-! ## The ten colours and serialisation -/

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : Color10 -/
inductive Color10
  | C0 | C1 | C2 | C3 | C4 | C5 | C6 | C7 | C8 | C9
  deriving DecidableEq, Repr, Fintype, Inhabited

/-- ORACLE: arc-agi/ARC2_Benchmark.v : color_to_nat -/
def Color10.toNat : Color10 → Nat
  | .C0 => 0 | .C1 => 1 | .C2 => 2 | .C3 => 3 | .C4 => 4
  | .C5 => 5 | .C6 => 6 | .C7 => 7 | .C8 => 8 | .C9 => 9

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : nat_to_color -/
def natToColor : Nat → Option Color10
  | 0 => some .C0 | 1 => some .C1 | 2 => some .C2 | 3 => some .C3 | 4 => some .C4
  | 5 => some .C5 | 6 => some .C6 | 7 => some .C7 | 8 => some .C8 | 9 => some .C9
  | _ => none

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : nat_to_color_total -/
def natToColorTotal (n : Nat) : Color10 := (natToColor n).getD .C0

/-- ORACLE: arc-agi/ARC2_Benchmark.v : CGrid -/
abbrev CGrid := List (List Color10)

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : serialize_grid, serialize_row -/
def serializeGrid (g : CGrid) : Grid := g.map (List.map Color10.toNat)

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : deserialize_grid, deserialize_row -/
def deserializeGrid (g : Grid) : CGrid := g.map (List.map natToColorTotal)

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v -- auxiliary to this port -/
theorem natToColorTotal_toNat (c : Color10) : natToColorTotal c.toNat = c := by
  cases c <;> rfl

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v -- auxiliary to this port -/
theorem toNat_lt (c : Color10) : c.toNat < 10 := by cases c <;> decide

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v -- auxiliary to this port -/
theorem toNat_natToColorTotal {n : Nat} (h : n < 10) : (natToColorTotal n).toNat = n := by
  obtain _|_|_|_|_|_|_|_|_|_|n := n <;> first | rfl | omega

/-- Deserialising a serialised grid gives it back.
  ORACLE: arc-agi/ARC2_Benchmark.v : color_to_nat -/
theorem deserialize_serialize (g : CGrid) : deserializeGrid (serializeGrid g) = g := by
  simp [deserializeGrid, serializeGrid, Function.comp_def, natToColorTotal_toNat]

/-- `serialize ∘ deserialize` fixes a grid iff all its entries are `< 10`.
  ORACLE: arc-agi/ARC2_Benchmark.v -- auxiliary to this port -/
theorem serialize_deserialize_iff (g : Grid) :
    serializeGrid (deserializeGrid g) = g ↔ ∀ r ∈ g, ∀ x ∈ r, x < 10 := by
  constructor
  · intro h r hr x hx
    rw [← h] at hr
    simp only [serializeGrid, deserializeGrid, List.map_map, List.mem_map] at hr
    obtain ⟨s, _, rfl⟩ := hr
    simp only [Function.comp_apply, List.map_map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact toNat_lt _
  · intro h
    simp only [serializeGrid, deserializeGrid, List.map_map]
    conv_rhs => rw [← List.map_id g]
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply, List.map_map, id]
    conv_rhs => rw [← List.map_id r]
    exact List.map_congr_left (fun x hx => toNat_natToColorTotal (h r hr x hx))

/-! ## Demos, solvers, lookup -/

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : NatDemo -/
abbrev NatDemo := Grid × Grid

/-- ORACLE: arc-agi/ARC2_Benchmark.v : Demo -/
abbrev Demo := CGrid × CGrid

/-- ORACLE: arc-agi/ARC2_CategoricalStructure.v : Solver -/
abbrev Solver := List Demo → CGrid → CGrid

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : demo_lookup -/
def demoLookup : List NatDemo → Grid → Option Grid
  | [], _ => none
  | (gi, go) :: rest, g => if gridEqb g gi then some go else demoLookup rest g

/-- `demo_lookup` returns the output of the first demo whose input matches.
  ORACLE: arc-agi/ARC2_ComponentBenchmark.v -- auxiliary to this port -/
theorem demoLookup_eq (ds : List NatDemo) (g : Grid) :
    demoLookup ds g = (ds.find? (fun d => d.1 == g)).map Prod.snd := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      obtain ⟨gi, go⟩ := d
      by_cases h : g = gi
      · subst h
        rw [List.find?_cons_of_pos (p := fun d : NatDemo => d.1 == g) (beq_iff_eq.2 rfl)]
        simp only [demoLookup, gridEqb_refl, ↓reduceIte, Option.map]
      · have hb : gridEqb g gi = false := by
          cases hb : gridEqb g gi
          · rfl
          · exact absurd ((gridEqb_iff _ _).1 hb) h
        have hb' : (gi == g) = false := by simpa using Ne.symm h
        simp [demoLookup, hb, hb', ih]

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : serialize_demos, serialize_demo -/
def serializeDemos (ds : List Demo) : List NatDemo :=
  ds.map (fun d => (serializeGrid d.1, serializeGrid d.2))

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : bind_solver -/
def bindSolver (ns : List NatDemo → Grid → Grid) : Solver :=
  fun demos test => deserializeGrid (ns (serializeDemos demos) (serializeGrid test))

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : Task -/
structure Task where
  train : List Demo
  test : List CGrid

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : run_task -/
def runTask (solve : Solver) (t : Task) : List CGrid := t.test.map (solve t.train)

end TDLean.ARC
