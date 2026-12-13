/-
  TDLean.ARC.CoqCover32 -- the unnamed results of `arc-agi/ARC2_TaskConcat.v`, on the
  objects of `TDLean.ARC.TaskCategory` (`taskMorphism`, `nAxis`, the concrete tasks).

  Honest summary. `A +++ B` is `List.append`, so the monoid facts are list facts. The
  concrete "factorisation" checks are evaluations on 2×2 grids that match no demo input;
  the general statement is `TaskCategory.nAxis_append` (an ANTI-homomorphism,
  `nAxis (A ++ B) = nAxis A ∘ nAxis B`), and the full solver fails to factor on demo inputs
  (`TaskCategory.taskMorphism_append_false`). `n_axis_flip_h_flip_v_concrete` etc. hold
  because flips commute; with transpose the order shows.
-/
import TDLean.ARC.TaskCategory

namespace TDLean.ARC.CoqCover32

open TDLean.ARC TDLean.ARC.TaskCategory

/-- ORACLE: arc-agi/ARC2_TaskConcat.v : task_concat_power -/
def taskConcatPower (T : List Demo) : Nat → List Demo
  | 0 => []
  | k + 1 => T ++ taskConcatPower T k

/-- The 2×2 test grid `[[7,8],[9,0]]` of the Rocq file. -/
def g7890 : CGrid := [[.C7, .C8], [.C9, .C0]]

/-- ORACLE: arc-agi/ARC2_TaskConcat.v : deserialize_serialize_row deserialize_serialize_grid -/
theorem deserialize_serialize_row_grid :
    (∀ r : List Color10, (r.map Color10.toNat).map natToColorTotal = r) ∧
    (∀ g : CGrid, deserializeGrid (serializeGrid g) = g) := by
  refine ⟨fun r => ?_, deserialize_serialize⟩
  have := deserialize_serialize [r]
  simpa [deserializeGrid, serializeGrid] using this

/-- List-monoid facts about `+++`.
  ORACLE: arc-agi/ARC2_TaskConcat.v : flip_h_double_demo_count id_concat_flip_h flip_h_concat_id flip_combo_associativity task_concat_power_zero task_concat_power_one demo_count_concat_id_left demo_count_concat_id_right -/
theorem concat_list_facts (T A : List Demo) :
    (flipHTask ++ flipHTask).length = 2 ∧ [] ++ flipHTask = flipHTask ∧
    flipHTask ++ [] = flipHTask ∧
    (flipHTask ++ flipVTask) ++ rotate180Task = flipHTask ++ (flipVTask ++ rotate180Task) ∧
    taskConcatPower T 0 = [] ∧ taskConcatPower T 1 = T ++ [] ∧
    ([] ++ A).length = A.length ∧ (A ++ []).length = A.length := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩

/-- The concrete evaluations, by `decide`.
  ORACLE: arc-agi/ARC2_TaskConcat.v : flip_h_double_acts_as_identity_on_2x2 n_axis_flip_h_double_concrete n_axis_flip_h_flip_v_concrete n_axis_transpose_flip_h_concrete n_axis_flip_h_transpose_concrete full_solver_agrees_n_axis_flip_h_flip_v full_solver_agrees_n_axis_transpose_flip_h task_morphism_concat_factors_flip_h_flip_v task_morphism_concat_factors_transpose_double flip_h_concat_squared_is_id_on_2x2 flip_v_concat_squared_is_id_on_2x2 rotate_180_concat_squared_is_id_on_2x2 transpose_concat_squared_is_id_on_2x2 flip_v_concat_flip_h_is_rotate_180 flip_h_flip_v_commute_under_concat triple_concat_left flip_h_power_two_concat_is_id transpose_power_two_concat_is_id -/
theorem taskConcat_table :
    taskMorphism (flipHTask ++ flipHTask) g7890 = g7890 ∧
    nAxis (flipHTask ++ flipHTask) g7890 = g7890 ∧
    nAxis (flipHTask ++ flipVTask) base = [[.C4, .C3], [.C2, .C1]] ∧
    nAxis (transposeTask ++ flipHTask) base = [[.C2, .C4], [.C1, .C3]] ∧
    nAxis (flipHTask ++ transposeTask) base = [[.C3, .C1], [.C4, .C2]] ∧
    taskMorphism (flipHTask ++ flipVTask) base = nAxis (flipHTask ++ flipVTask) base ∧
    taskMorphism (transposeTask ++ flipHTask) base = nAxis (transposeTask ++ flipHTask) base ∧
    taskMorphism (flipHTask ++ flipVTask) base =
      taskMorphism flipVTask (taskMorphism flipHTask base) ∧
    taskMorphism (transposeTask ++ transposeTask) base =
      taskMorphism transposeTask (taskMorphism transposeTask base) ∧
    taskMorphism (flipVTask ++ flipVTask) g7890 = g7890 ∧
    taskMorphism (rotate180Task ++ rotate180Task) g7890 = g7890 ∧
    taskMorphism (transposeTask ++ transposeTask) g7890 = g7890 ∧
    taskMorphism (flipVTask ++ flipHTask) base = taskMorphism rotate180Task base ∧
    taskMorphism (flipHTask ++ flipVTask) base = taskMorphism (flipVTask ++ flipHTask) base ∧
    taskMorphism ((flipHTask ++ flipVTask) ++ rotate180Task) base =
      taskMorphism (flipHTask ++ (flipVTask ++ rotate180Task)) base ∧
    taskMorphism (taskConcatPower flipHTask 2) g7890 = g7890 ∧
    taskMorphism (taskConcatPower transposeTask 2) g7890 = g7890 := by
  decide

end TDLean.ARC.CoqCover32
