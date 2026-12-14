/-
  TDLean.ARC.CoqCover10 -- the unnamed results of `arc-agi/ARC2_FiberMorphisms.v` and
  `arc-agi/ARC2_FullHomomorphism.v` (phase 2, fork A).

  Honest summary. `FiberMorphisms.v` checks finitely many instances of the D₄ action on the
  nine cells of a 3×3 grid; `TDLean.ARC.Fiber` already proves the general forms
  (`fiberOfPerm_compose`, `rowCount_fiberOfPerm`, `d4_closed`, `realizes`). Here the remaining
  instances (four totals, the non-commutation, the action of `apply_fiber` on `test_grid`, the
  four composition checks) are evaluated, `apply_fiber` is ported (as `find?` over the nine
  positions, which is Rocq's nine-way `if` chain), and the composition law
  `apply_fiber (M ⊙ N) = apply_fiber N ∘ apply_fiber M` is checked for ALL 64 pairs of the
  eight on `test_grid` (Rocq: four). `FIBER_MORPHISMS_OK` is restated as one conjunction.
  `FullHomomorphism.v`'s remaining lemmas are list facts (`map_app`), the serialisation
  round trips (proved in `TDLean.ARC.Grid`), and four concrete homomorphism instances, all
  true by evaluation.
-/
import TDLean.ARC.Fiber
import TDLean.ARC.Homomorphism
import TDLean.Core.ListDecide

namespace TDLean.ARC.CoqCover10

open TDLean.ARC TDLean.ARC.Fiber

-- `LawfulBEq (Fin n)` from core's `DecidableEq` instance: the default one found by instance
-- search (`Std.LawfulBEqOrd.lawfulBEq`, through mathlib's `Fin.instLinearOrder`) uses choice.
attribute [local instance high] instLawfulBEq

/-! ## `ARC2_FiberMorphisms.v` -/

/-- Every position is listed (choice-free form of `allPositions_complete`).
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : all_positions_complete -/
theorem mem_allPositions (p : Pos) : p ∈ allPositions := by
  obtain ⟨⟨_ | _ | _ | i, hi⟩, ⟨_ | _ | _ | j, hj⟩⟩ := p <;>
    first | (revert hi hj; decide) | exact absurd hi (by omega) | exact absurd hj (by omega)

/-- Auxiliary to this port. -/
theorem forall_pos {P : Pos → Prop} (h : ∀ s ∈ allPositions, P s) : ∀ s, P s :=
  fun s => h s (mem_allPositions s)

/-- `pos_eqb` is Boolean equality on positions.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : pos_eqb_refl pos_eqb_eq -/
theorem posEqb_refl_eq :
    (∀ p : Pos, (p == p) = true) ∧ (∀ p q : Pos, (p == q) = true → p = q) :=
  ⟨fun _ => beq_iff_eq.2 rfl, fun _ _ h => beq_iff_eq.1 h⟩

/-- Transpose and horizontal flip do not commute as fiber matrices.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : transpose_flip_h_non_commute -/
theorem transpose_flipH_non_commute :
    ¬ (∀ s d : Pos, fiberCompose (fiberOfPerm pTranspose) (fiberOfPerm pFlipH) s d =
        fiberCompose (fiberOfPerm pFlipH) (fiberOfPerm pTranspose) s d) :=
  fun h => absurd (h (0, 0) (0, 2)) (by decide)

/-- `count_true_total`: the number of `true` entries of a matrix.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : count_true_total -/
def countTrueTotal (M : FiberMatrix) : Nat := (allPositions.map (rowCount M)).sum

/-- The four totals not named by `Fiber.d4_total` (which proves all eight).
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : fiber_flip_v_total fiber_rot_180_total fiber_rot_270_total fiber_anti_diag_total -/
theorem fiber_totals :
    countTrueTotal (fiberOfPerm pFlipV) = 9 ∧ countTrueTotal (fiberOfPerm pRot180) = 9 ∧
    countTrueTotal (fiberOfPerm pRot270) = 9 ∧ countTrueTotal (fiberOfPerm pAntiDiag) = 9 := by
  decide

/-- A 3×3 grid of naturals, as a function of the position.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : Grid3 -/
abbrev Grid3 := Pos → Nat

/-- The value at `d` is read from the first source `s` with `M s d`.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : apply_fiber -/
def applyFiber (M : FiberMatrix) (g : Grid3) : Grid3 := fun d =>
  match allPositions.find? (fun s => M s d) with
  | some s => g s
  | none => 0

/-- Entries `1 … 9` in row-major order.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : test_grid -/
def testGrid : Grid3 := fun p => 3 * p.1.val + p.2.val + 1

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- ORACLE: arc-agi/ARC2_FiberMorphisms.v : fiber_id_acts_as_identity -/
theorem fiber_id_acts : applyFiber fiberId testGrid = testGrid :=
  funext (forall_pos (by decide))

/-- The composition law on `test_grid` for all 64 ordered pairs of the eight (Rocq: four).
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : fiber_compose_acts_double_flip fiber_compose_acts_flip_h_flip_v fiber_compose_acts_transpose_flip_h fiber_compose_acts_rot_90_squared -/
theorem fiber_compose_acts_all :
    ∀ f ∈ Fiber.d4, ∀ g ∈ Fiber.d4, ∀ d ∈ allPositions,
      applyFiber (fiberCompose (fiberOfPerm f) (fiberOfPerm g)) testGrid d =
        applyFiber (fiberOfPerm g) (applyFiber (fiberOfPerm f) testGrid) d := by
  decide

/-- The four Rocq instances, as equalities of grids.
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : fiber_compose_acts_double_flip fiber_compose_acts_flip_h_flip_v fiber_compose_acts_transpose_flip_h fiber_compose_acts_rot_90_squared -/
theorem fiber_compose_acts :
    applyFiber (fiberCompose (fiberOfPerm pFlipH) (fiberOfPerm pFlipH)) testGrid =
      applyFiber (fiberOfPerm pFlipH) (applyFiber (fiberOfPerm pFlipH) testGrid) ∧
    applyFiber (fiberCompose (fiberOfPerm pFlipH) (fiberOfPerm pFlipV)) testGrid =
      applyFiber (fiberOfPerm pFlipV) (applyFiber (fiberOfPerm pFlipH) testGrid) ∧
    applyFiber (fiberCompose (fiberOfPerm pTranspose) (fiberOfPerm pFlipH)) testGrid =
      applyFiber (fiberOfPerm pFlipH) (applyFiber (fiberOfPerm pTranspose) testGrid) ∧
    applyFiber (fiberCompose (fiberOfPerm pRot90) (fiberOfPerm pRot90)) testGrid =
      applyFiber (fiberOfPerm pRot90) (applyFiber (fiberOfPerm pRot90) testGrid) := by
  refine ⟨funext (forall_pos ?_), funext (forall_pos ?_), funext (forall_pos ?_),
    funext (forall_pos ?_)⟩ <;> decide

/-- The master theorem, restated: every conjunct of Rocq's `FIBER_MORPHISMS_OK` (matrix
  equalities `≃` pointwise; `Grid3` records as functions of the position; faithfulness for
  all pairs of distinct elements rather than five).
  ORACLE: arc-agi/ARC2_FiberMorphisms.v : FIBER_MORPHISMS_OK -/
theorem fiber_morphisms_ok :
    allPositions.length = 9 ∧ (∀ p : Pos, p ∈ allPositions) ∧
    (∀ p : Pos, (p == p) = true) ∧ (∀ p q : Pos, (p == q) = true → p = q) ∧
    (∀ M : FiberMatrix, fiberCompose fiberId M = M ∧ fiberCompose M fiberId = M) ∧
    (∀ s ∈ allPositions, ∀ d ∈ allPositions,
      fiberCompose (fiberOfPerm pFlipH) (fiberOfPerm pFlipH) s d = fiberId s d ∧
      fiberCompose (fiberOfPerm pFlipV) (fiberOfPerm pFlipV) s d = fiberId s d ∧
      fiberCompose (fiberOfPerm pRot180) (fiberOfPerm pRot180) s d = fiberId s d ∧
      fiberCompose (fiberOfPerm pFlipH) (fiberOfPerm pFlipV) s d = fiberOfPerm pRot180 s d ∧
      fiberCompose (fiberOfPerm pFlipV) (fiberOfPerm pFlipH) s d = fiberOfPerm pRot180 s d ∧
      fiberCompose (fiberOfPerm pTranspose) (fiberOfPerm pTranspose) s d = fiberId s d ∧
      fiberCompose (fiberOfPerm pAntiDiag) (fiberOfPerm pAntiDiag) s d = fiberId s d ∧
      fiberCompose (fiberOfPerm pRot90) (fiberOfPerm pRot90) s d = fiberOfPerm pRot180 s d ∧
      fiberCompose (fiberCompose (fiberOfPerm pRot90) (fiberOfPerm pRot90)) (fiberOfPerm pRot90)
        s d = fiberOfPerm pRot270 s d ∧
      fiberCompose (fiberOfPerm pRot90) (fiberOfPerm pRot270) s d = fiberId s d ∧
      fiberCompose (fiberOfPerm pRot270) (fiberOfPerm pRot90) s d = fiberId s d ∧
      fiberCompose (fiberOfPerm pTranspose) (fiberOfPerm pFlipH) s d = fiberOfPerm pRot90 s d ∧
      fiberCompose (fiberOfPerm pFlipH) (fiberOfPerm pTranspose) s d = fiberOfPerm pRot270 s d ∧
      fiberCompose (fiberOfPerm pRot180) (fiberOfPerm pFlipH) s d = fiberOfPerm pFlipV s d ∧
      fiberCompose (fiberOfPerm pRot180) (fiberOfPerm pTranspose) s d =
        fiberOfPerm pAntiDiag s d ∧
      fiberCompose (fiberOfPerm pRot90) (fiberOfPerm pFlipH) s d = fiberOfPerm pTranspose s d ∧
      fiberCompose (fiberOfPerm pFlipV) (fiberOfPerm pTranspose) s d = fiberOfPerm pRot90 s d) ∧
    ¬ (∀ s d : Pos, fiberCompose (fiberOfPerm pTranspose) (fiberOfPerm pFlipH) s d =
        fiberCompose (fiberOfPerm pFlipH) (fiberOfPerm pTranspose) s d) ∧
    (∀ f ∈ Fiber.d4, ∀ s ∈ allPositions,
      rowCount (fiberOfPerm f) s = 1 ∧ colCount (fiberOfPerm f) s = 1) ∧
    (∀ f ∈ Fiber.d4, countTrueTotal (fiberOfPerm f) = 9) ∧
    applyFiber fiberId testGrid = testGrid ∧
    (∀ f ∈ Fiber.d4, ∀ g ∈ Fiber.d4, ∀ d ∈ allPositions,
      applyFiber (fiberCompose (fiberOfPerm f) (fiberOfPerm g)) testGrid d =
        applyFiber (fiberOfPerm g) (applyFiber (fiberOfPerm f) testGrid) d) ∧
    Fiber.d4.length = 8 ∧
    (∀ f ∈ Fiber.d4, ∀ g ∈ Fiber.d4, tbl f ≠ tbl g →
      (allPositions.map (applyFiber (fiberOfPerm f) testGrid)) ≠
        allPositions.map (applyFiber (fiberOfPerm g) testGrid)) := by
  refine ⟨rfl, mem_allPositions, posEqb_refl_eq.1, posEqb_refl_eq.2, fiberId_laws,
    by decide, transpose_flipH_non_commute, by decide, by decide, fiber_id_acts,
    fiber_compose_acts_all, rfl, by decide⟩

end

/-! ## `ARC2_FullHomomorphism.v` -/

section Hom
open TDLean.ARC.Homomorphism

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : demos_to_transforms_app demo_lookup_app_none_iff -/
theorem demosToTransforms_append_lookup (xs ys : List NatDemo) (g : Grid) :
    demosToTransforms (xs ++ ys) = demosToTransforms xs ++ demosToTransforms ys ∧
    (demoLookup (xs ++ ys) g = none ↔ demoLookup xs g = none ∧ demoLookup ys g = none) :=
  ⟨List.map_append, demoLookup_append_none xs ys g⟩

/-- Serialisation round trips, rows and grids.
  ORACLE: arc-agi/ARC2_FullHomomorphism.v : serialize_deserialize_row_bounded serialize_deserialize_grid_bounded deserialize_serialize_row deserialize_serialize_grid -/
theorem serialize_round_trips :
    (∀ xs : List Nat, (∀ n ∈ xs, n < 10) → (xs.map natToColorTotal).map Color10.toNat = xs) ∧
    (∀ g : Grid, (∀ r ∈ g, ∀ x ∈ r, x < 10) → serializeGrid (deserializeGrid g) = g) ∧
    (∀ r : List Color10, (r.map Color10.toNat).map natToColorTotal = r) ∧
    (∀ g : CGrid, deserializeGrid (serializeGrid g) = g) := by
  refine ⟨fun xs h => ?_, fun g h => (serialize_deserialize_iff g).2 h, fun r => ?_,
    deserialize_serialize⟩
  · rw [List.map_map]
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left (fun x hx => toNat_natToColorTotal (h x hx))
  · rw [List.map_map]
    conv_rhs => rw [← List.map_id r]
    exact List.map_congr_left (fun c _ => natToColorTotal_toNat c)

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : flip_v_task -/
def flipVTask : List Demo :=
  [([[.C1, .C2], [.C3, .C4], [.C5, .C6]], [[.C5, .C6], [.C3, .C4], [.C1, .C2]])]
/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : flip_h_task -/
def flipHTask : List Demo :=
  [([[.C1, .C2, .C3], [.C4, .C5, .C6]], [[.C3, .C2, .C1], [.C6, .C5, .C4]])]
/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : transpose_task -/
def transposeTask : List Demo :=
  [([[.C1, .C2, .C3], [.C4, .C5, .C6]], [[.C1, .C4], [.C2, .C5], [.C3, .C6]])]

/-- Concrete homomorphism instances, by evaluation.
  ORACLE: arc-agi/ARC2_FullHomomorphism.v : color_homomorphism_flip_h_flip_v color_homomorphism_transpose_flip_h nat_homomorphism_flip_h_double nat_homomorphism_flip_h_flip_v -/
theorem homomorphism_instances :
    taskMorphism (flipHTask ++ flipVTask) [[.C1, .C2], [.C3, .C4]] =
      taskMorphism flipHTask (taskMorphism flipVTask [[.C1, .C2], [.C3, .C4]]) ∧
    taskMorphism (transposeTask ++ flipHTask) [[.C1, .C2], [.C3, .C4]] =
      taskMorphism transposeTask (taskMorphism flipHTask [[.C1, .C2], [.C3, .C4]]) ∧
    kleisliFull ([([[1, 2, 3], [4, 5, 6]], [[3, 2, 1], [6, 5, 4]])] ++
        [([[1, 2, 3], [4, 5, 6]], [[3, 2, 1], [6, 5, 4]])]) [[7, 8], [9, 0]] =
      kleisliFull [([[1, 2, 3], [4, 5, 6]], [[3, 2, 1], [6, 5, 4]])]
        (kleisliFull [([[1, 2, 3], [4, 5, 6]], [[3, 2, 1], [6, 5, 4]])] [[7, 8], [9, 0]]) ∧
    kleisliFull ([([[1, 2, 3], [4, 5, 6]], [[3, 2, 1], [6, 5, 4]])] ++
        [([[1, 2], [3, 4], [5, 6]], [[5, 6], [3, 4], [1, 2]])]) [[1, 2], [3, 4]] =
      kleisliFull [([[1, 2, 3], [4, 5, 6]], [[3, 2, 1], [6, 5, 4]])]
        (kleisliFull [([[1, 2], [3, 4], [5, 6]], [[5, 6], [3, 4], [1, 2]])] [[1, 2], [3, 4]]) := by
  decide

end Hom

end TDLean.ARC.CoqCover10
