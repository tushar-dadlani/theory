/-
  TDLean.ARC.TwoCategory -- the "2-category" of ARC tasks.

  ORACLE: arc-agi/ARC2_TwoCategory.v

  WHAT THE ROCQ FILE DOES. 1-cells are demo lists under `++`; it offers two notions of
  2-cell. `A ~~ B` ("induce the same map on every test grid") is an equivalence relation;
  `task_equiv_strict A B := serialize_demos A = serialize_demos B` supports whiskering,
  horizontal composition and an "interchange law" (whose statement is only that
  `A +++ B ~~_s A'' +++ B''`). Its comments admit that `~~` is not preserved by whiskering,
  yet the banner says 1-cells modulo `~~` "gives a quotient monoid".

  HERE.
  * `serialize_demos` is injective, so `~~_s` IS equality (`strict_iff_eq`): the "strict
    2-category" is the discrete 2-category on the free monoid of demo lists, and every law
    about it is a law of `=`.
  * `~~` is an equivalence (`taskEquiv_equivalence`) and is function equality
    (`taskEquiv_iff`), but it is not a congruence for `++` (`whisker_false`): a demo list
    that acts as the identity changes the result once concatenated, through the lookup. So
    there is no quotient monoid.
  * Vertical composition laws (Rocq `eq2_vcomp_*`) hold by proof irrelevance and are not
    stated.
-/
import TDLean.ARC.TaskCategory

namespace TDLean.ARC.TwoCategory

open TDLean.ARC TDLean.ARC.TaskCategory

/-- ORACLE: arc-agi/ARC2_TwoCategory.v : task_equiv -/
def TaskEquiv (A B : List Demo) : Prop := ∀ x, taskMorphism A x = taskMorphism B x

/-- ORACLE: arc-agi/ARC2_TwoCategory.v : eq2_id, eq2_sym, eq2_vcomp -/
theorem taskEquiv_equivalence : Equivalence TaskEquiv :=
  ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h₁ h₂ x => (h₁ x).trans (h₂ x)⟩

/-- ORACLE: arc-agi/ARC2_TwoCategory.v : equiv_iff_morphism_eq -/
theorem taskEquiv_iff (A B : List Demo) : TaskEquiv A B ↔ taskMorphism A = taskMorphism B :=
  ⟨funext, fun h x => congrFun h x⟩

/-- ORACLE: arc-agi/ARC2_TwoCategory.v -- auxiliary to this port -/
theorem serializeGrid_injective : Function.Injective serializeGrid :=
  Function.LeftInverse.injective deserialize_serialize

/-- ORACLE: arc-agi/ARC2_TwoCategory.v : task_equiv_strict -/
def StrictEquiv (A B : List Demo) : Prop := serializeDemos A = serializeDemos B

/-- The "strict" 2-cells are equalities, so the strict 2-category is discrete.
  ORACLE: arc-agi/ARC2_TwoCategory.v : strict_refl, strict_sym, strict_trans,
  strict_whisker_left, strict_whisker_right, strict_hcomp, strict_interchange,
  strict_left_unitor, strict_right_unitor, strict_associator -/
theorem strict_iff_eq (A B : List Demo) : StrictEquiv A B ↔ A = B := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hinj : Function.Injective
      (fun d : Demo => (serializeGrid d.1, serializeGrid d.2)) := by
    intro d e hde
    simp only [Prod.mk.injEq] at hde
    exact Prod.ext (serializeGrid_injective hde.1) (serializeGrid_injective hde.2)
  exact List.map_injective_iff.2 hinj h

/-- ORACLE: arc-agi/ARC2_TwoCategory.v : strict_implies_equiv, morphism_resp_strict_equiv -/
theorem strict_implies_equiv {A B : List Demo} (h : StrictEquiv A B) : TaskEquiv A B := by
  rw [(strict_iff_eq A B).1 h]; exact fun _ => rfl

/-- The identity-pair task `[([[1,2]], [[1,2]])]` acts as the identity.
  ORACLE: arc-agi/ARC2_TwoCategory.v -- auxiliary to this port -/
def idPair : List Demo := [([[.C1, .C2]], [[.C1, .C2]])]

/-- ORACLE: arc-agi/ARC2_TwoCategory.v -- auxiliary to this port -/
theorem kleisliFull_idPair (g : Grid) : kleisliFull [([[1, 2]], [[1, 2]])] g = g := by
  have hT : multiDemoToTransform [([[1, 2]], [[1, 2]])] = .identity := by decide
  unfold kleisliFull
  simp only [demoLookup]
  by_cases h : gridEqb g [[1, 2]] = true
  · rw [if_pos h]; exact ((gridEqb_iff _ _).1 h).symm
  · rw [if_neg h]
    show eval (multiDemoToTransform _) g = g
    rw [hT]; rfl

/-- ORACLE: arc-agi/ARC2_TwoCategory.v -- auxiliary to this port -/
theorem idPair_equiv_nil : TaskEquiv idPair [] := by
  intro x
  rw [taskMorphism_nil]
  show deserializeGrid (kleisliFull (serializeDemos idPair) (serializeGrid x)) = x
  rw [show serializeDemos idPair = [([[1, 2]], [[1, 2]])] from rfl, kleisliFull_idPair]
  exact deserialize_serialize x

/-- Pointwise 2-cells do not whisker: `idPair ~~ []` but `idPair ++ flipHTask ≁ flipHTask`.
  Hence `~~` is not a congruence and "1-cells modulo 2-cells" is no monoid.
  ORACLE: arc-agi/ARC2_TwoCategory.v : task_equiv, morphism_resp_strict_equiv -/
theorem whisker_false :
    ∃ A A' C : List Demo, TaskEquiv A A' ∧ ¬ TaskEquiv (A ++ C) (A' ++ C) :=
  ⟨idPair, [], flipHTask, idPair_equiv_nil, fun h => absurd (h [[.C1, .C2]]) (by decide)⟩

/-- Unitors and associator on `~~`: equalities of lists.
  ORACLE: arc-agi/ARC2_TwoCategory.v : two_cell_id_left, two_cell_id_right, two_cell_assoc -/
theorem two_cell_unit_assoc (A B C : List Demo) :
    TaskEquiv ([] ++ A) A ∧ TaskEquiv (A ++ []) A ∧ TaskEquiv ((A ++ B) ++ C) (A ++ (B ++ C)) := by
  refine ⟨fun _ => rfl, fun _ => by rw [List.append_nil], fun _ => by rw [List.append_assoc]⟩

end TDLean.ARC.TwoCategory
