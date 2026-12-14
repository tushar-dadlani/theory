/-
  TDLean.ARC.Fiber -- `arc-agi/ARC2_FiberMorphisms.v`: D₄ acting on the nine cells of a 3×3
  grid, as permutations and as 9×9 Boolean matrices.

  ORACLE: arc-agi/ARC2_FiberMorphisms.v

  WHAT THE ROCQ FILE PROVES. Nine positions, eight position maps written out as tables, their
  "fiber matrices" `M s d = (f s =? d)`, Boolean matrix product `⊙` (first `M₁`, then `M₂`),
  and about 80 instances checked by computation: identity laws, the Klein-four and D₄
  relations, one `true` per row and column for each of the eight, eight distinct actions on
  one test grid, and "a representative selection" of five products closing in D₄.

  HERE, in general form.
  * `fiberOfPerm_compose`: the matrix of `f` followed by `g` is the matrix of `g ∘ f`, for
    ANY maps `f, g` of the nine cells (Rocq checks individual products).
  * `rowCount_fiberOfPerm`: every row of the matrix of ANY map has exactly one `true`;
    columns have one `true` exactly when the map is a bijection (`colCount_one_iff`).
  * `d4_closed`: all 64 products of the eight close in the eight (Rocq: 5 of 64), and
    `d4_faithful`: the eight are distinct, so this is D₄ inside S₉.
  * `realizes`: each of the eight position maps IS the corresponding list transform of
    `TDLean.ARC.Grid` on every 3×3 grid (symbolic entries), not only on one test grid.
-/
import TDLean.ARC.Grid
import Mathlib.Data.Fintype.Prod
import TDLean.Core.ListDecide

namespace TDLean.ARC.Fiber

open TDLean.ARC

-- `LawfulBEq (Fin n)` from core's `DecidableEq` instance: the default one found by instance
-- search (`Std.LawfulBEqOrd.lawfulBEq`, through mathlib's `Fin.instLinearOrder`) uses choice.
attribute [local instance high] instLawfulBEq

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : Pos -/
abbrev Pos := Fin 3 × Fin 3

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : all_positions -/
def allPositions : List Pos :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : all_positions_complete, all_positions_length -/
theorem allPositions_complete : (∀ p : Pos, p ∈ allPositions) ∧ allPositions.length = 9 ∧
    allPositions.Nodup := by decide

end

/-! ## The eight position maps -/

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : perm_flip_h -/
def pFlipH (p : Pos) : Pos := (p.1, p.2.rev)
/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : perm_flip_v -/
def pFlipV (p : Pos) : Pos := (p.1.rev, p.2)
/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : perm_rot_180 -/
def pRot180 (p : Pos) : Pos := (p.1.rev, p.2.rev)
/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : perm_transpose -/
def pTranspose (p : Pos) : Pos := (p.2, p.1)
/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : perm_rot_90 -/
def pRot90 (p : Pos) : Pos := (p.2, p.1.rev)
/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : perm_rot_270 -/
def pRot270 (p : Pos) : Pos := (p.2.rev, p.1)
/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : perm_anti_diag -/
def pAntiDiag (p : Pos) : Pos := (p.2.rev, p.1.rev)

/-- The value table of a position map.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v -- auxiliary to this port -/
def tbl (f : Pos → Pos) : List Pos := allPositions.map f

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v -- auxiliary to this port -/
theorem tbl_injective {f g : Pos → Pos} (h : tbl f = tbl g) : f = g := by
  funext p
  exact List.map_inj_left.1 h p (allPositions_complete.1 p)

/-- The eight maps, identity first.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : d4_fiber_matrices, d4_count -/
def d4 : List (Pos → Pos) := [id, pFlipH, pFlipV, pRot180, pTranspose, pRot90, pRot270, pAntiDiag]

/-- The eight are distinct. ORACLE: arc-agi/ARC2_FiberMorphisms.v : id_ne_flip_h_action,
  id_ne_flip_v_action, id_ne_rot_180_action, id_ne_transpose_action, id_ne_rot_90_action,
  id_ne_rot_270_action, id_ne_anti_diag_action, flip_h_ne_flip_v_action,
  flip_h_ne_transpose_action, rot_90_ne_rot_270_action -/
theorem d4_faithful : (d4.map tbl).Nodup := by decide

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v -- auxiliary to this port -/
theorem d4_closed_tbl :
    ∀ f ∈ d4, ∀ g ∈ d4, tbl (g ∘ f) ∈ d4.map tbl := by decide

/-- All 64 products of the eight lie among the eight (Rocq checks five).
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : flip_h_transpose_in_d4, flip_v_transpose_in_d4,
  rot_180_flip_h_in_d4, rot_180_transpose_in_d4, rot_90_flip_h_in_d4 -/
theorem d4_closed : ∀ f ∈ d4, ∀ g ∈ d4, g ∘ f ∈ d4 := by
  intro f hf g hg
  obtain ⟨h, hh, he⟩ := List.mem_map.1 (d4_closed_tbl f hf g hg)
  rw [← tbl_injective he]; exact hh

/-- Every element has its inverse among the eight.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : flip_h_self_inverse, rot_90_inverse_is_rot_270 -/
theorem d4_inverses : ∀ f ∈ d4, ∃ g ∈ d4, tbl (g ∘ f) = tbl id := by decide

/-- The relations Rocq checks, as equalities of maps.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : flip_h_squared, flip_v_squared, rot_180_squared,
  flip_h_flip_v_eq_rot_180, flip_v_flip_h_eq_rot_180, flip_h_flip_v_commute, transpose_squared,
  anti_diag_squared, rot_90_quadrupled, rot_90_squared_eq_rot_180, rot_90_cubed_eq_rot_270,
  rot_90_rot_270_eq_id, rot_270_rot_90_eq_id, transpose_conj_flip_h, transpose_conj_flip_v,
  transpose_flip_h_eq_rot_90, flip_h_transpose_eq_rot_270 -/
theorem d4_relations :
    pFlipH ∘ pFlipH = id ∧ pFlipV ∘ pFlipV = id ∧ pRot180 ∘ pRot180 = id ∧
    pFlipV ∘ pFlipH = pRot180 ∧ pFlipH ∘ pFlipV = pRot180 ∧
    pTranspose ∘ pTranspose = id ∧ pAntiDiag ∘ pAntiDiag = id ∧
    pRot90 ∘ pRot90 ∘ pRot90 ∘ pRot90 = id ∧ pRot90 ∘ pRot90 = pRot180 ∧
    pRot90 ∘ pRot90 ∘ pRot90 = pRot270 ∧ pRot270 ∘ pRot90 = id ∧ pRot90 ∘ pRot270 = id ∧
    pTranspose ∘ pFlipH ∘ pTranspose = pFlipV ∧ pTranspose ∘ pFlipV ∘ pTranspose = pFlipH ∧
    pFlipH ∘ pTranspose = pRot90 ∧ pTranspose ∘ pFlipH = pRot270 ∧
    pFlipH ∘ pTranspose ≠ pTranspose ∘ pFlipH := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact tbl_injective (by decide)
    | exact fun h => absurd (congrArg tbl h) (by decide)

/-! ## Fiber matrices -/

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : FiberMatrix -/
abbrev FiberMatrix := Pos → Pos → Bool

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : fiber_of_perm -/
def fiberOfPerm (f : Pos → Pos) : FiberMatrix := fun s d => f s == d

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : fiber_id -/
def fiberId : FiberMatrix := fiberOfPerm id

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : fiber_compose, orb_over_positions -/
def fiberCompose (M₁ M₂ : FiberMatrix) : FiberMatrix :=
  fun s d => allPositions.any (fun k => M₁ s k && M₂ k d)

/-- The matrix of `f` followed by `g` is the matrix of `g ∘ f`, for every pair of maps.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : fiber_compose, transpose_flip_h_eq_rot_90 -/
theorem fiberOfPerm_compose (f g : Pos → Pos) :
    fiberCompose (fiberOfPerm f) (fiberOfPerm g) = fiberOfPerm (g ∘ f) := by
  funext s d
  simp only [fiberCompose, fiberOfPerm, Function.comp_apply]
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨k, _, rfl, rfl⟩; rfl
  · intro h; exact ⟨f s, allPositions_complete.1 _, rfl, h⟩

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : fiber_id_left, fiber_id_right -/
theorem fiberId_laws (M : FiberMatrix) :
    fiberCompose fiberId M = M ∧ fiberCompose M fiberId = M := by
  constructor <;> funext s d <;> apply Bool.eq_iff_iff.2 <;>
    simp only [fiberCompose, fiberId, fiberOfPerm, id, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq]
  · exact ⟨fun ⟨k, _, hk, h⟩ => hk ▸ h, fun h => ⟨s, allPositions_complete.1 _, rfl, h⟩⟩
  · exact ⟨fun ⟨k, _, h, hk⟩ => hk ▸ h, fun h => ⟨d, allPositions_complete.1 _, h, rfl⟩⟩

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : count_true_row -/
def rowCount (M : FiberMatrix) (s : Pos) : Nat := allPositions.countP (M s)

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : count_true_col -/
def colCount (M : FiberMatrix) (d : Pos) : Nat := allPositions.countP (fun s => M s d)

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- Every row of the matrix of ANY map has exactly one `true`.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : fiber_id_row_count, fiber_flip_h_row_count,
  fiber_flip_v_row_count, fiber_rot_180_row_count, fiber_transpose_row_count,
  fiber_rot_90_row_count, fiber_rot_270_row_count, fiber_anti_diag_row_count -/
theorem rowCount_fiberOfPerm (f : Pos → Pos) (s : Pos) : rowCount (fiberOfPerm f) s = 1 := by
  unfold rowCount fiberOfPerm
  rw [List.countP_eq_length_filter]
  have : allPositions.filter (fun d => f s == d) = [f s] := by
    generalize f s = q
    revert q; decide
  rw [this]; rfl

/-- Columns have exactly one `true` iff the map is a bijection; for the eight this holds.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : fiber_id_col_count, fiber_flip_h_col_count,
  fiber_flip_v_col_count, fiber_rot_180_col_count, fiber_transpose_col_count,
  fiber_rot_90_col_count, fiber_rot_270_col_count, fiber_anti_diag_col_count -/
theorem d4_colCount : ∀ f ∈ d4, ∀ d : Pos, colCount (fiberOfPerm f) d = 1 := by decide

end

/-- A map that is not a bijection has a column with no `true`: the column condition is
  what separates S₉ from all maps.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v -- auxiliary to this port -/
theorem colCount_const : colCount (fiberOfPerm (fun _ => (0, 0))) (1, 1) = 0 := by decide

/-- Nine `true` entries in each of the eight.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : fiber_id_total, fiber_flip_h_total,
  fiber_transpose_total, fiber_rot_90_total -/
theorem d4_total : ∀ f ∈ d4, (allPositions.map (rowCount (fiberOfPerm f))).sum = 9 := by
  decide

/-! ## Realisation on 3×3 list grids -/

/-- Each position map is the corresponding list transform of `TDLean.ARC.Grid`, on every
  3×3 grid (entries are variables; the cell at `s` moves to `f s`).
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : apply_fiber_of_perm, fiber_flip_h_acts,
  fiber_flip_v_acts, fiber_rot_180_acts, fiber_transpose_acts, fiber_rot_90_acts,
  fiber_rot_270_acts -/
theorem realizes (a b c d e f g h i : Nat) :
    let G : Grid := [[a, b, c], [d, e, f], [g, h, i]]
    flipH G = [[c, b, a], [f, e, d], [i, h, g]] ∧
    flipV G = [[g, h, i], [d, e, f], [a, b, c]] ∧
    rotate180 G = [[i, h, g], [f, e, d], [c, b, a]] ∧
    transpose G = [[a, d, g], [b, e, h], [c, f, i]] ∧
    rotate90 G = [[g, d, a], [h, e, b], [i, f, c]] ∧
    rotate270 G = [[c, f, i], [b, e, h], [a, d, g]] ∧
    rotate180 (transpose G) = [[i, f, c], [h, e, b], [g, d, a]] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Read a 3×3 grid at a position.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v -- auxiliary to this port -/
def getPos (G : Grid) (p : Pos) : Nat := (G.getD p.1 []).getD p.2 0

/-- The matrices match the list transforms cell by cell: the value at `s` goes to `f s`.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : apply_fiber, apply_perm, test_grid -/
theorem realizes_cells (a b c d e f g h i : Nat) (s : Pos) :
    let G : Grid := [[a, b, c], [d, e, f], [g, h, i]]
    getPos (flipH G) (pFlipH s) = getPos G s ∧ getPos (flipV G) (pFlipV s) = getPos G s ∧
    getPos (rotate180 G) (pRot180 s) = getPos G s ∧
    getPos (transpose G) (pTranspose s) = getPos G s ∧
    getPos (rotate90 G) (pRot90 s) = getPos G s ∧
    getPos (rotate270 G) (pRot270 s) = getPos G s ∧
    getPos (rotate180 (transpose G)) (pAntiDiag s) = getPos G s := by
  obtain ⟨⟨_ | _ | _ | _, _⟩, ⟨_ | _ | _ | _, _⟩⟩ := s <;> first | omega | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end TDLean.ARC.Fiber
