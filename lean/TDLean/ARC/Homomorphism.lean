/-
  TDLean.ARC.Homomorphism -- `arc-agi/ARC2_FullHomomorphism.v`: the multi-demo solver and its
  "monoid homomorphism" law.

  ORACLE: arc-agi/ARC2_FullHomomorphism.v

  WHAT THE ROCQ FILE PROVES. Here the solver reads ALL demos, detects one transform per demo
  (five candidates) and applies their COMPOSITE (`compose_list`). Hence
  `n_axis (xs ++ ys) = n_axis xs ∘ n_axis ys`, and the full solver (lookup first) factors
  the same way when three lookups miss. Concrete instances are checked by `reflexivity`.

  HERE. The homomorphism laws are ported in general form (`nAxis_append`,
  `kleisliFull_factors`), with the `idTask` laws and the decidable miss test. The finding:
  the law holds because demos are COMPOSED rather than required to agree, so the solver is
  wrong on the simplest two-demo task. Two horizontal-flip demos compose to the identity,
  and a new test grid comes back unflipped (`two_flip_demos_cancel`; at colour level,
  `color_flipH_double_is_identity`, which is the very instance Rocq displays as
  `color_homomorphism_flip_h_double`). The "group homomorphism into Aut(Grid)" of the
  header also fails: `transpose` is not injective on grids (`transpose_not_injective`).
-/
import TDLean.ARC.Grid

namespace TDLean.ARC.Homomorphism

open TDLean.ARC

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : Transform -/
inductive Transform
  | identity | flipH | flipV | rotate180 | transpose
  | compose (t₁ t₂ : Transform)
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : eval, arc_compose -/
def eval : Transform → Grid → Grid
  | .identity => id
  | .flipH => ARC.flipH
  | .flipV => ARC.flipV
  | .rotate180 => ARC.rotate180
  | .transpose => ARC.transpose
  | .compose t₁ t₂ => fun g => eval t₁ (eval t₂ g)

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : demo_to_transform -/
def demoToTransform (gi go : Grid) : Transform :=
  if gridEqb gi go then .identity
  else if gridEqb go (ARC.flipH gi) then .flipH
  else if gridEqb go (ARC.flipV gi) then .flipV
  else if gridEqb go (ARC.rotate180 gi) then .rotate180
  else if gridEqb go (ARC.transpose gi) then .transpose
  else .identity

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : demos_to_transforms -/
def demosToTransforms (ds : List NatDemo) : List Transform :=
  ds.map (fun p => demoToTransform p.1 p.2)

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : compose_list -/
def composeList : List Transform → Transform
  | [] => .identity
  | [t] => t
  | t :: ts => .compose t (composeList ts)

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : multi_demo_to_transform -/
def multiDemoToTransform (ds : List NatDemo) : Transform := composeList (demosToTransforms ds)

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : n_axis_solver_nat -/
def nAxis (ds : List NatDemo) (test : Grid) : Grid := eval (multiDemoToTransform ds) test

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : kleisli_full -/
def kleisliFull (ds : List NatDemo) (test : Grid) : Grid :=
  match demoLookup ds test with
  | some go => go
  | none => nAxis ds test

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v -- auxiliary to this port -/
theorem eval_composeList_cons (t : Transform) (ts : List Transform) (g : Grid) :
    eval (composeList (t :: ts)) g = eval t (eval (composeList ts) g) := by
  cases ts with
  | nil => rfl
  | cons _ _ => rfl

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : eval_compose_list_app -/
theorem eval_composeList_append (xs ys : List Transform) (g : Grid) :
    eval (composeList (xs ++ ys)) g = eval (composeList xs) (eval (composeList ys) g) := by
  induction xs with
  | nil => rfl
  | cons t ts ih => rw [List.cons_append, eval_composeList_cons, ih, eval_composeList_cons]

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : n_axis_solver_homomorphism,
  n_axis_solver_strict_homomorphism, eval_multi_demo_to_transform_app -/
theorem nAxis_append (xs ys : List NatDemo) : nAxis (xs ++ ys) = nAxis xs ∘ nAxis ys := by
  funext g
  simp only [nAxis, multiDemoToTransform, demosToTransforms, List.map_append,
    eval_composeList_append, Function.comp_apply]

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : demo_lookup_app_none_intro, FULL_HOMOMORPHISM_OK -/
theorem demoLookup_append_none (xs ys : List NatDemo) (g : Grid) :
    demoLookup (xs ++ ys) g = none ↔ demoLookup xs g = none ∧ demoLookup ys g = none := by
  simp [demoLookup_eq, List.find?_append, Option.or_eq_none_iff]

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : kleisli_full_no_lookup -/
theorem kleisliFull_no_lookup (ds : List NatDemo) (test : Grid) (h : demoLookup ds test = none) :
    kleisliFull ds test = nAxis ds test := by
  simp [kleisliFull, h]

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : full_homomorphism_nat -/
theorem full_homomorphism (xs ys : List NatDemo) (test : Grid)
    (h₁ : demoLookup (xs ++ ys) test = none) (h₂ : demoLookup xs (nAxis ys test) = none) :
    kleisliFull (xs ++ ys) test = kleisliFull xs (nAxis ys test) := by
  rw [kleisliFull_no_lookup _ _ h₁, kleisliFull_no_lookup _ _ h₂, nAxis_append]; rfl

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : kleisli_full_factors -/
theorem kleisliFull_factors (xs ys : List NatDemo) (test : Grid)
    (h₁ : demoLookup (xs ++ ys) test = none) (h₂ : demoLookup xs (nAxis ys test) = none)
    (h₃ : demoLookup ys test = none) :
    kleisliFull (xs ++ ys) test = kleisliFull xs (kleisliFull ys test) := by
  rw [kleisliFull_no_lookup ys test h₃]; exact full_homomorphism xs ys test h₁ h₂

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : task_morphism, kleisli_color_full -/
def taskMorphism (T : List Demo) : CGrid → CGrid := bindSolver kleisliFull T

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : task_morphism_id, task_morphism_id_concat,
  task_morphism_concat_id, serialize_demos_app -/
theorem taskMorphism_id (A : List Demo) (g : CGrid) :
    taskMorphism [] g = g ∧ taskMorphism ([] ++ A) g = taskMorphism A g ∧
      taskMorphism (A ++ []) g = taskMorphism A g := by
  refine ⟨?_, by rw [List.nil_append], by rw [List.append_nil]⟩
  simp [taskMorphism, bindSolver, kleisliFull, serializeDemos, demoLookup, nAxis,
    multiDemoToTransform, demosToTransforms, composeList, eval, deserialize_serialize]

/-- ORACLE: arc-agi/ARC2_FullHomomorphism.v : demo_lookup_misses, demo_lookup_misses_iff -/
theorem demoLookup_misses_iff (ds : List NatDemo) (g : Grid) :
    (demoLookup ds g).isNone = true ↔ demoLookup ds g = none := Option.isNone_iff_eq_none

/-! ## The finding: demos are composed, not reconciled -/

/-- Two horizontal-flip demos compose to the identity: a new test comes back unflipped.
  ORACLE: arc-agi/ARC2_FullHomomorphism.v : multi_demo_to_transform, compose_list -/
theorem two_flip_demos_cancel :
    let d : NatDemo := ([[1, 2, 3], [4, 5, 6]], [[3, 2, 1], [6, 5, 4]])
    kleisliFull [d, d] [[7, 8], [9, 0]] = [[7, 8], [9, 0]] ∧
    kleisliFull [d] [[7, 8], [9, 0]] = [[8, 7], [0, 9]] := by
  decide

open Color10 in
/-- Rocq's `color_homomorphism_flip_h_double` instance: both sides are the UNCHANGED input.
  ORACLE: arc-agi/ARC2_FullHomomorphism.v : color_homomorphism_flip_h_double, flip_h_task -/
theorem color_flipH_double_is_identity :
    let T : List Demo := [([[C1, C2, C3], [C4, C5, C6]], [[C3, C2, C1], [C6, C5, C4]])]
    taskMorphism (T ++ T) [[C7, C8], [C9, C0]] = [[C7, C8], [C9, C0]] ∧
    taskMorphism T (taskMorphism T [[C7, C8], [C9, C0]]) = [[C7, C8], [C9, C0]] ∧
    taskMorphism T [[C7, C8], [C9, C0]] = [[C8, C7], [C0, C9]] := by
  decide

/-- `transpose` is not injective on grids, so it is not an automorphism of `Grid`.
  ORACLE: arc-agi/ARC2_FullHomomorphism.v : transpose -/
theorem transpose_not_injective : ARC.transpose [[]] = ARC.transpose [] ∧ ([[]] : Grid) ≠ [] := by
  decide

end TDLean.ARC.Homomorphism
