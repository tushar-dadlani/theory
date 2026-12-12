/-
  TDLean.ARC.Integrated -- `arc-agi/ARC2_IntegratedSolver.v`: the "end-to-end" solver,
  run, and shown to answer the identity on a consistent two-demo `flip_h` task.

  ORACLE: arc-agi/ARC2_IntegratedSolver.v, arc-agi/ARC2_TaskRunner.v

  WHAT THE ROCQ FILE PROVES. Totality (`∃ g, f x = g`), first-demo recovery (the solver
  begins with a lookup of the test among the demo inputs), `kleisli_solver [] = id`, an AST
  size bound `≤ 2d + 1`, and the shape of `multi_demo_to_transform` on one and two demos.
  No theorem says anything about a test grid that is not a demo input.

  WHAT IS WRONG.
  * Multi-demo "composition" composes the per-demo transforms: two demos of the SAME
    transform `t` yield `t ∘ t`. For `flip_h` that is the identity, so on a consistent
    two-demo `flip_h` task the solver returns the test unchanged
    (`composition_generalization_false`). The banner reads this as "multiplication in the
    unit group of Z[i]; associativity makes it bracket-independent".
  * `keep_largest`, `keep_smallest`, `recolor_by_size`, `fill_background` are `fun g => g`;
    their detection branches come after the `g_in = g_out` test and are dead
    (`stubs_never_detected`).
  * `ARC2_TaskRunner.v`'s "KEY OBSERVATION" ("the output values are LITERAL COPIES of demo
    cells — therefore in 0..9") is false for this solver: `count_to_color` outputs the row
    count, which reaches 10 (`output_out_of_range`); bound to `Color10` it reads `C0`.

  HERE, besides the confirmed lemmas: `demoToTransform_sound` (absent in this Rocq file: the
  detected transform reproduces the demo, or detection fell back to the identity) and an
  evaluation of the reader's example task.
-/
import TDLean.ARC.Grid

namespace TDLean.ARC.Integrated

open TDLean.ARC

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : recolor_grid, recolor_row -/
def recolorGrid (a b : Nat) (g : Grid) : Grid := g.map (List.map fun c => if c = a then b else c)

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : count_to_color -/
def countToColor (g : Grid) : Grid := [[g.length]]

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : Transform -/
inductive Transform
  | identity | flipH | flipV | rotate90 | rotate180 | rotate270 | transpose
  | keepLargest | keepSmallest | recolorBySize | countToColor | fillBackground
  | recolor (a b : Nat)
  | compose (t₁ t₂ : Transform)
  deriving DecidableEq, Repr

/-- The four stubs are `id`, as in Rocq.
  ORACLE: arc-agi/ARC2_IntegratedSolver.v : eval, keep_largest, keep_smallest,
  recolor_by_size, fill_background -/
def eval : Transform → Grid → Grid
  | .identity => id
  | .flipH => ARC.flipH
  | .flipV => ARC.flipV
  | .rotate90 => ARC.rotate90
  | .rotate180 => ARC.rotate180
  | .rotate270 => ARC.rotate270
  | .transpose => ARC.transpose
  | .keepLargest => id
  | .keepSmallest => id
  | .recolorBySize => id
  | .countToColor => Integrated.countToColor
  | .fillBackground => id
  | .recolor a b => recolorGrid a b
  | .compose t₁ t₂ => eval t₁ ∘ eval t₂

/-- The non-background colours, in reading order.
  ORACLE: arc-agi/ARC2_IntegratedSolver.v : colors_in, colors_in_row -/
def colorsIn (g : Grid) : List Nat := g.flatten.filter (· ≠ 0)

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : first_color_or -/
def firstColorOr (d : Nat) (g : Grid) : Nat := (colorsIn g).headD d

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : demo_to_transform -/
def demoToTransform (gi go : Grid) : Transform :=
  if gridEqb gi go then .identity
  else if gridEqb go (ARC.flipH gi) then .flipH
  else if gridEqb go (ARC.flipV gi) then .flipV
  else if gridEqb go (ARC.rotate180 gi) then .rotate180
  else if gridEqb go (ARC.transpose gi) then .transpose
  else if gridEqb go (ARC.rotate90 gi) then .rotate90
  else if gridEqb go (ARC.rotate270 gi) then .rotate270
  else if gridEqb go gi then .keepLargest
  else if gridEqb go gi then .keepSmallest
  else if gridEqb go gi then .recolorBySize
  else if gridEqb go (Integrated.countToColor gi) then .countToColor
  else if gridEqb go gi then .fillBackground
  else if gridEqb go (recolorGrid (firstColorOr 1 gi) (firstColorOr 1 go) gi) then
    .recolor (firstColorOr 1 gi) (firstColorOr 1 go)
  else .identity

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : demo_to_transform_self -/
theorem demoToTransform_self (g : Grid) : demoToTransform g g = .identity := by
  simp [demoToTransform, gridEqb_refl]

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : demo_to_transform_flip_h -/
theorem demoToTransform_flipH (g : Grid) (h : g ≠ ARC.flipH g) :
    demoToTransform g (ARC.flipH g) = .flipH := by
  simp [demoToTransform, gridEqb_eq_decide, h]

/-- The detected transform reproduces the demo, unless detection fell back to the identity.
  Absent in this Rocq file. ORACLE: arc-agi/ARC2_IntegratedSolver.v : demo_to_transform -/
theorem demoToTransform_sound (gi go : Grid) :
    eval (demoToTransform gi go) gi = go ∨ demoToTransform gi go = .identity := by
  unfold demoToTransform
  simp only [gridEqb_eq_decide, decide_eq_true_eq]
  split_ifs <;> first | (right; rfl) | (left; rename_i h; exact h.symm)

/-- The stub branches are dead code: `g_out = g_in` is tested first.
  ORACLE: arc-agi/ARC2_IntegratedSolver.v : demo_to_transform, keep_largest -/
theorem stubs_never_detected (gi go : Grid) :
    demoToTransform gi go ∉ [.keepLargest, .keepSmallest, .recolorBySize, .fillBackground] := by
  unfold demoToTransform
  simp only [gridEqb_eq_decide, decide_eq_true_eq]
  split_ifs <;>
    first | decide | exact absurd (by assumption : go = gi).symm (by assumption) | simp

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : compose_list -/
def composeList : List Transform → Transform
  | [] => .identity
  | [t] => t
  | t :: rest => .compose t (composeList rest)

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : multi_demo_to_transform, demos_to_transforms -/
def multiDemoToTransform (ds : List (Grid × Grid)) : Transform :=
  composeList (ds.map fun p => demoToTransform p.1 p.2)

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : kleisli_solver -/
def kleisliSolver (ds : List (Grid × Grid)) (test : Grid) : Grid :=
  match demoLookup ds test with
  | some go => go
  | none => eval (multiDemoToTransform ds) test

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : solver_first_demo_recovery,
  solver_recovers_first_demo, demo_lookup_head_match -/
theorem solver_first_demo_recovery (p : Grid × Grid) (rest : List (Grid × Grid)) :
    kleisliSolver (p :: rest) p.1 = p.2 := by
  simp [kleisliSolver, demoLookup, gridEqb_refl]

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : solver_empty_demos, empty_demos_eval -/
theorem solver_empty_demos (test : Grid) : kleisliSolver [] test = test := rfl

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : single_demo_composition, two_demo_composition -/
theorem demo_composition (p q : Grid × Grid) :
    multiDemoToTransform [p] = demoToTransform p.1 p.2 ∧
      multiDemoToTransform [p, q] = .compose (demoToTransform p.1 p.2) (demoToTransform q.1 q.2) :=
  ⟨rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : transform_size -/
def transformSize : Transform → Nat
  | .compose t₁ t₂ => transformSize t₁ + transformSize t₂ + 1
  | _ => 1

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : demo_to_transform_size_one -/
theorem demoToTransform_size (gi go : Grid) : transformSize (demoToTransform gi go) = 1 := by
  unfold demoToTransform; split_ifs <;> rfl

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v -- auxiliary to this port -/
theorem composeList_size : ∀ ts : List Transform, (∀ t ∈ ts, transformSize t = 1) →
    transformSize (composeList ts) ≤ 2 * ts.length + 1
  | [], _ => by simp [composeList, transformSize]
  | [t], h => by simp [composeList, h t (by simp)]
  | t :: t' :: rest, h => by
      have ih := composeList_size (t' :: rest) (fun u hu => h u (List.mem_cons_of_mem _ hu))
      simp only [composeList, transformSize, h t (by simp), List.length_cons] at ih ⊢
      omega

/-- ORACLE: arc-agi/ARC2_IntegratedSolver.v : solver_AST_size_bound, compose_list_size_bound -/
theorem solver_AST_size_bound (ds : List (Grid × Grid)) :
    transformSize (multiDemoToTransform ds) ≤ 2 * ds.length + 1 := by
  have := composeList_size (ds.map fun p => demoToTransform p.1 p.2) (by
    intro t ht
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 ht
    exact demoToTransform_size _ _)
  simpa [multiDemoToTransform] using this

/-- **Composition is not generalisation.** Two demos consistent with `flip_h`; on a fresh
  test the solver applies `flip_h ∘ flip_h = id`, answering `[[5,6]]` instead of `[[6,5]]`.
  ORACLE: arc-agi/ARC2_IntegratedSolver.v : kleisli_solver, multi_demo_to_transform,
  two_demo_eval, INTEGRATED_SOLVER_OK -/
theorem composition_generalization_false :
    kleisliSolver [([[1, 2]], ARC.flipH [[1, 2]]), ([[3, 4]], ARC.flipH [[3, 4]])] [[5, 6]] =
        [[5, 6]] ∧
      ARC.flipH [[5, 6]] ≠ [[5, 6]] := by
  decide

/-- **Outputs leave `0..9`** (`ARC2_TaskRunner.v` "KEY OBSERVATION"): the demo
  `([[0],[0]], [[2]])` detects as `count_to_color`, and a 10-row test gives `[[10]]`, which
  the binding reads back as `[[C0]]`.
  ORACLE: arc-agi/ARC2_TaskRunner.v : kleisli_color_solver, parse_grid_with_default -/
theorem output_out_of_range :
    kleisliSolver [([[0], [0]], [[2]])] (List.replicate 10 [0]) = [[10]] ∧
      bindSolver kleisliSolver [([[.C0], [.C0]], [[.C2]])] (List.replicate 10 [.C0]) =
        [[.C0]] := by
  decide

/-- The reader's example task (`ARC2_TaskReader.v : example_raw_task`) run on the integrated
  solver: a horizontal flip, which a single demo does identify.
  ORACLE: arc-agi/ARC2_TaskReader.v : example_raw_task -/
theorem example_task_solved :
    kleisliSolver [([[1, 2], [3, 4]], [[2, 1], [4, 3]])] [[5, 6], [7, 8]] = [[6, 5], [8, 7]] := by
  decide

end TDLean.ARC.Integrated
