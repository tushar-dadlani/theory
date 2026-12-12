/-
  TDLean.ARC.TaskCategory -- the demo-driven D₄ solver, "task composition" and
  "task concatenation".

  ORACLE: arc-agi/ARC2_TaskCategory.v, arc-agi/ARC2_TaskConcat.v

  WHAT THE ROCQ FILES DO. Both files re-declare the same solver: a five-letter transform
  AST (`TF_Identity`, `TF_FlipH`, `TF_FlipV`, `TF_Rotate180`, `TF_Transpose`, `TF_Compose`),
  `demo_to_transform` (the first of the five that maps the demo input to its output, and
  `TF_Identity` if none does), `compose_list`, and `kleisli_full`, which first looks the test
  up among the demo inputs and only then evaluates the composed transform. A task is its
  demo list; `task_morphism T := kleisli_color_full T`.
  * `ARC2_TaskCategory.v` claims "tasks form a category". Its composition `A ;; B` is a
    function `CGrid → CGrid`, not a task, so `(A ;; B) ;; C` does not typecheck; the
    banner's associativity law is never stated, and `task_associativity_pointwise` is
    `x = x`. Every "law" is a law of function composition.
  * `ARC2_TaskConcat.v` takes `A +++ B := A ++ B` (a free monoid) and asks whether
    `task_morphism` is a homomorphism. It checks factorisations on four concrete grids, in
    BOTH orders (`n_axis_flip_h_flip_v_factors` says `B ∘ A`, `n_axis_flip_h_transpose_factors`
    says `A ∘ B`), and its closing summary asserts `task_morphism (A +++ B) test =
    task_morphism B (task_morphism A test)` on non-demo grids and calls the N-axis map a
    "group homomorphism into Aut(CGrid)".

  HERE.
  * The pure transform part IS a monoid anti-homomorphism, for every pair of tasks and every
    grid: `nAxis (A ++ B) = nAxis A ∘ nAxis B` (`nAxis_append`; Rocq: four instances).
  * The summary's order is wrong (`concat_order_false`), the full solver is not a
    homomorphism in either order (`taskMorphism_append_false`, the demo lookup), and the
    maps are not automorphisms (`nAxis_not_injective`).
  * The full solver factors when no lookup fires (`taskMorphism_append_of_no_lookup`).
-/
import TDLean.ARC.Categorical

namespace TDLean.ARC.TaskCategory

open TDLean.ARC TDLean.ARC.Categorical

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : Transform -/
inductive Transform
  | identity | flipH | flipV | rotate180 | transpose
  | compose (t₁ t₂ : Transform)
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : eval, arc_compose -/
def eval : Transform → Grid → Grid
  | .identity => id
  | .flipH => ARC.flipH
  | .flipV => ARC.flipV
  | .rotate180 => ARC.rotate180
  | .transpose => ARC.transpose
  | .compose t₁ t₂ => eval t₁ ∘ eval t₂

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : demo_to_transform -/
def demoToTransform (gi go : Grid) : Transform :=
  if gridEqb gi go then .identity
  else if gridEqb go (ARC.flipH gi) then .flipH
  else if gridEqb go (ARC.flipV gi) then .flipV
  else if gridEqb go (ARC.rotate180 gi) then .rotate180
  else if gridEqb go (ARC.transpose gi) then .transpose
  else .identity

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : compose_list -/
def composeList : List Transform → Transform
  | [] => .identity
  | [t] => t
  | t :: ts => .compose t (composeList ts)

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : multi_demo_to_transform, demos_to_transforms -/
def multiDemoToTransform (ds : List NatDemo) : Transform :=
  composeList (ds.map fun p => demoToTransform p.1 p.2)

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : kleisli_full -/
def kleisliFull (ds : List NatDemo) (test : Grid) : Grid :=
  match demoLookup ds test with
  | some go => go
  | none => eval (multiDemoToTransform ds) test

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : task_morphism, kleisli_color_full -/
def taskMorphism (T : List Demo) : CGrid → CGrid := bindSolver kleisliFull T

/-- The pure transform ("N-axis") solver.
  ORACLE: arc-agi/ARC2_TaskConcat.v : n_axis_morphism, n_axis_solver, n_axis_solver_nat -/
def nAxis (T : List Demo) : CGrid → CGrid :=
  bindSolver (fun ds => eval (multiDemoToTransform ds)) T

/-- `compose_list` evaluates to the composite of its letters, first letter applied last.
  ORACLE: arc-agi/ARC2_TaskConcat.v -- auxiliary to this port -/
theorem eval_composeList : ∀ ts : List Transform,
    eval (composeList ts) = (ts.map eval).foldr (· ∘ ·) id
  | [] => rfl
  | [t] => by simp [composeList, Function.comp_id]
  | t :: t' :: ts => by
      rw [show composeList (t :: t' :: ts) = .compose t (composeList (t' :: ts)) from rfl, eval,
        eval_composeList (t' :: ts)]; rfl

/-- ORACLE: arc-agi/ARC2_TaskConcat.v : n_axis_flip_h_transpose_factors -/
theorem eval_composeList_append (xs ys : List Transform) :
    eval (composeList (xs ++ ys)) = eval (composeList xs) ∘ eval (composeList ys) := by
  simp only [eval_composeList, List.map_append, List.foldr_append]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih]; rfl

/-- Every transform preserves the image of the serialisation (entries `< 10`).
  ORACLE: arc-agi/ARC2_TaskConcat.v -- auxiliary to this port -/
theorem eval_preservesImage : ∀ t : Transform, PreservesImage (eval t)
  | .identity => fun _ h => h
  | .flipH => flipH_preservesImage
  | .flipV => flipV_preservesImage
  | .rotate180 => rotate180_preservesImage
  | .transpose => transpose_preservesImage
  | .compose t₁ t₂ => fun g h => eval_preservesImage t₁ _ (eval_preservesImage t₂ g h)

/-- ORACLE: arc-agi/ARC2_TaskConcat.v : n_axis_morphism_id, n_axis_morphism_id_function -/
theorem nAxis_nil : nAxis [] = id := by
  funext x; simp [nAxis, bindSolver, serializeDemos, multiDemoToTransform, composeList, eval,
    deserialize_serialize]

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : id_task_morphism_is_identity, task_morphism_id;
  arc-agi/ARC2_TaskConcat.v : task_morphism_id -/
theorem taskMorphism_nil : taskMorphism [] = id := by
  funext x; simp [taskMorphism, bindSolver, serializeDemos, kleisliFull, demoLookup,
    multiDemoToTransform, composeList, eval, deserialize_serialize]

/-- The N-axis map is an anti-homomorphism from `(List Demo, ++)` to `CGrid → CGrid`, for
  all tasks and all grids. Rocq checks four instances on 2×2 grids.
  ORACLE: arc-agi/ARC2_TaskConcat.v : n_axis_flip_h_double_factors,
  n_axis_flip_h_flip_v_factors, n_axis_transpose_flip_h_factors,
  n_axis_flip_h_transpose_factors -/
theorem nAxis_append (A B : List Demo) : nAxis (A ++ B) = nAxis A ∘ nAxis B := by
  have h : ∀ T : List Demo,
      nAxis T = bindMorphism (eval (multiDemoToTransform (serializeDemos T))) := fun _ => rfl
  rw [h, h, h, ← bind_comp (eval_preservesImage _)]
  simp only [multiDemoToTransform, serializeDemos, List.map_append, eval_composeList_append]

/-- The task monoid laws: `List` append.
  ORACLE: arc-agi/ARC2_TaskConcat.v : task_concat_left_identity, task_concat_right_identity,
  task_concat_associativity, demo_count_concat -/
theorem concat_monoid (A B C : List Demo) :
    [] ++ A = A ∧ A ++ [] = A ∧ (A ++ B) ++ C = A ++ (B ++ C) ∧
      (A ++ B).length = A.length + B.length :=
  ⟨rfl, List.append_nil A, List.append_assoc A B C, List.length_append⟩

/-! ## The concrete tasks -/

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : flip_h_task -/
def flipHTask : List Demo := [([[.C1, .C2, .C3], [.C4, .C5, .C6]], [[.C3, .C2, .C1], [.C6, .C5, .C4]])]

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : flip_v_task -/
def flipVTask : List Demo :=
  [([[.C1, .C2], [.C3, .C4], [.C5, .C6]], [[.C5, .C6], [.C3, .C4], [.C1, .C2]])]

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : rotate_180_task -/
def rotate180Task : List Demo :=
  [([[.C1, .C2, .C3], [.C4, .C5, .C6]], [[.C6, .C5, .C4], [.C3, .C2, .C1]])]

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : transpose_task -/
def transposeTask : List Demo :=
  [([[.C1, .C2, .C3], [.C4, .C5, .C6]], [[.C1, .C4], [.C2, .C5], [.C3, .C6]])]

/-- ORACLE: arc-agi/ARC2_TaskCategory.v : base_grid_2x2 -/
def base : CGrid := [[.C1, .C2], [.C3, .C4]]

/-- The concrete checks of both files, by evaluation.
  ORACLE: arc-agi/ARC2_TaskCategory.v : TASK_CATEGORY_OK, flip_h_task_concrete,
  transpose_task_concrete, flip_h_then_rotate_180_is_flip_v, flip_h_transpose_dont_commute,
  d4_orbit_distinctness_flip_h_flip_v -/
theorem taskCategory_concrete :
    taskMorphism flipHTask [[.C7, .C8], [.C9, .C0]] = [[.C8, .C7], [.C0, .C9]] ∧
    taskMorphism transposeTask base = [[.C1, .C3], [.C2, .C4]] ∧
    taskMorphism rotate180Task (taskMorphism flipHTask base) = taskMorphism flipVTask base ∧
    taskMorphism transposeTask (taskMorphism flipHTask base) ≠
      taskMorphism flipHTask (taskMorphism transposeTask base) := by
  decide

/-- ORACLE: arc-agi/ARC2_TaskConcat.v : TASK_CONCAT_OK, n_axis_concat_non_commutative,
  flip_h_concat_flip_v_is_rotate_180, flip_h_transpose_dont_commute_under_concat -/
theorem taskConcat_concrete :
    taskMorphism (flipHTask ++ flipHTask) [[.C7, .C8], [.C9, .C0]] = [[.C7, .C8], [.C9, .C0]] ∧
    taskMorphism (flipHTask ++ flipVTask) base = taskMorphism rotate180Task base ∧
    nAxis (transposeTask ++ flipHTask) base ≠ nAxis (flipHTask ++ transposeTask) base := by
  decide

/-- The closing summary of `ARC2_TaskConcat.v` ("`task_morphism (A +++ B) test =
  task_morphism B (task_morphism A test)` on grids that match no demo input") has the order
  wrong: `base` matches no demo input here.
  ORACLE: arc-agi/ARC2_TaskConcat.v : task_morphism_concat_factors_transpose_flip_h -/
theorem concat_order_false :
    taskMorphism (flipHTask ++ transposeTask) base ≠
      taskMorphism transposeTask (taskMorphism flipHTask base) := by
  decide

/-- The full solver is a homomorphism in neither order: on a demo input the lookup fires.
  ORACLE: arc-agi/ARC2_TaskConcat.v : task_morphism -/
theorem taskMorphism_append_false :
    ∃ (A B : List Demo) (x : CGrid), taskMorphism (A ++ B) x ≠ taskMorphism A (taskMorphism B x) ∧
      taskMorphism (A ++ B) x ≠ taskMorphism B (taskMorphism A x) :=
  ⟨flipHTask, flipHTask, [[.C1, .C2, .C3], [.C4, .C5, .C6]], by decide⟩

/-- Off the lookup, the full solver is the N-axis solver.
  ORACLE: arc-agi/ARC2_TaskConcat.v -- auxiliary to this port -/
theorem taskMorphism_of_no_lookup {T : List Demo} {x : CGrid}
    (h : demoLookup (serializeDemos T) (serializeGrid x) = none) :
    taskMorphism T x = nAxis T x := by
  simp [taskMorphism, nAxis, bindSolver, kleisliFull, h]

/-- When none of the three lookups fires, the full solver factors (as `A ∘ B`).
  ORACLE: arc-agi/ARC2_TaskConcat.v : full_solver_agrees_n_axis_when_no_lookup_concrete,
  task_morphism_concat_factors_flip_h_double -/
theorem taskMorphism_append_of_no_lookup {A B : List Demo} {x : CGrid}
    (hAB : demoLookup (serializeDemos (A ++ B)) (serializeGrid x) = none)
    (hB : demoLookup (serializeDemos B) (serializeGrid x) = none)
    (hA : demoLookup (serializeDemos A) (serializeGrid (taskMorphism B x)) = none) :
    taskMorphism (A ++ B) x = taskMorphism A (taskMorphism B x) := by
  rw [taskMorphism_of_no_lookup hAB, taskMorphism_of_no_lookup hA, nAxis_append,
    taskMorphism_of_no_lookup hB]; rfl

/-- The induced maps are not automorphisms ("group homomorphism into Aut(CGrid)"):
  transpose sends `[[]]` and `[]` to `[]`.
  ORACLE: arc-agi/ARC2_TaskConcat.v : n_axis_morphism -/
theorem nAxis_not_injective : ¬ Function.Injective (nAxis transposeTask) := by
  intro h
  have : nAxis transposeTask [[]] = nAxis transposeTask [] := by decide
  exact absurd (h this) (by decide)

end TDLean.ARC.TaskCategory
