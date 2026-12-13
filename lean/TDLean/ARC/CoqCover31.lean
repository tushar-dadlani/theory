/-
  TDLean.ARC.CoqCover31 -- the unnamed results of `arc-agi/ARC2_TaskCategory.v`, on the
  objects of `TDLean.ARC.TaskCategory` (`taskMorphism`, the four concrete tasks, `base`).

  Honest summary. `A ;; B` is the function `taskMorphism B ∘ taskMorphism A`, not a task, so
  every "category law" is a law of function composition (`rfl`), with the empty task acting
  as the identity (`TaskCategory.taskMorphism_nil`). The concrete facts are evaluations on
  the 2×2 grid `base`, which matches no demo input, so they exercise the transform path only.
  `task_associativity_pointwise` is literally `x = x` and is not restated.
-/
import TDLean.ARC.TaskCategory

namespace TDLean.ARC.CoqCover31

open TDLean.ARC TDLean.ARC.TaskCategory

/-- `A ;; B` of the Rocq file. -/
def taskCompose (A B : List Demo) : CGrid → CGrid := taskMorphism B ∘ taskMorphism A

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : task_power -/
def taskPower (T : List Demo) : Nat → CGrid → CGrid
  | 0 => id
  | k + 1 => fun g => taskMorphism T (taskPower T k g)

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : deserialize_serialize_row deserialize_serialize_grid -/
theorem deserialize_serialize_row_grid :
    (∀ r : List Color10, (r.map Color10.toNat).map natToColorTotal = r) ∧
    (∀ g : CGrid, deserializeGrid (serializeGrid g) = g) := by
  refine ⟨fun r => ?_, deserialize_serialize⟩
  have := deserialize_serialize [r]
  simpa [deserializeGrid, serializeGrid] using this

/-- Identity laws for `;;`, from `taskMorphism_nil`.
  ORACLE: arc-agi/ARC2_TaskCategory.v : task_left_identity task_right_identity task_id_left_pointwise task_id_right_pointwise id_then_flip_h flip_h_then_id -/
theorem task_identity_laws (A : List Demo) (x : CGrid) :
    taskCompose [] A = taskMorphism A ∧ taskCompose A [] = taskMorphism A ∧
    taskCompose [] A x = taskMorphism A x ∧ taskCompose A [] x = taskMorphism A x := by
  have h1 : taskCompose [] A = taskMorphism A := by
    simp only [taskCompose, taskMorphism_nil, Function.comp_id]
  have h2 : taskCompose A [] = taskMorphism A := by
    simp only [taskCompose, taskMorphism_nil, Function.id_comp]
  exact ⟨h1, h2, by rw [h1], by rw [h2]⟩

/-- The composition laws are those of functions; `;;` unfolds to composition.
  ORACLE: arc-agi/ARC2_TaskCategory.v : mor_compose_assoc mor_compose_id_left mor_compose_id_right task_compose_via_mor_compose task_assoc_via_mor task_compose_pointwise task_assoc_via_morphism task_compose_unfolds -/
theorem compose_laws (f g h : CGrid → CGrid) (A B C : List Demo) (x : CGrid) :
    (f ∘ g) ∘ h = f ∘ (g ∘ h) ∧ id ∘ f = f ∧ f ∘ id = f ∧
    taskCompose A B = taskMorphism B ∘ taskMorphism A ∧
    taskMorphism C ∘ (taskMorphism B ∘ taskMorphism A) =
      (taskMorphism C ∘ taskMorphism B) ∘ taskMorphism A ∧
    taskCompose A B x = taskMorphism B (taskMorphism A x) ∧
    taskMorphism C (taskMorphism B (taskMorphism A x)) =
      (taskMorphism C ∘ taskMorphism B ∘ taskMorphism A) x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : task_power_zero task_power_one -/
theorem task_power_zero_one (T : List Demo) (g : CGrid) :
    taskPower T 0 g = g ∧ taskPower T 1 g = taskMorphism T g := ⟨rfl, rfl⟩

/-- The concrete evaluations on `base = [[1,2],[3,4]]`, by `decide`.
  ORACLE: arc-agi/ARC2_TaskCategory.v : flip_v_task_concrete rotate_180_task_concrete transpose_task_concrete flip_h_twice_is_identity_concrete flip_h_then_rotate_180_is_flip_v transpose_twice_is_identity_concrete flip_h_flip_v_commute flip_h_transpose_dont_commute flip_h_power_two transpose_power_two rotate_180_power_two flip_v_power_two d4_orbit_identity d4_orbit_flip_h d4_orbit_flip_v d4_orbit_rotate_180 d4_orbit_transpose d4_orbit_distinctness_flip_h_flip_v -/
theorem taskCategory_table :
    taskMorphism flipVTask base = [[.C3, .C4], [.C1, .C2]] ∧
    taskMorphism rotate180Task base = [[.C4, .C3], [.C2, .C1]] ∧
    taskMorphism transposeTask base = [[.C1, .C3], [.C2, .C4]] ∧
    taskCompose flipHTask flipHTask base = base ∧
    taskCompose flipHTask rotate180Task base = taskMorphism flipVTask base ∧
    taskCompose transposeTask transposeTask base = base ∧
    taskCompose flipHTask flipVTask base = taskCompose flipVTask flipHTask base ∧
    taskCompose flipHTask transposeTask base ≠ taskCompose transposeTask flipHTask base ∧
    taskPower flipHTask 2 base = base ∧ taskPower transposeTask 2 base = base ∧
    taskPower rotate180Task 2 base = base ∧ taskPower flipVTask 2 base = base ∧
    taskMorphism [] base = [[.C1, .C2], [.C3, .C4]] ∧
    taskMorphism flipHTask base = [[.C2, .C1], [.C4, .C3]] ∧
    taskMorphism flipHTask base ≠ taskMorphism flipVTask base := by
  decide

end TDLean.ARC.CoqCover31
