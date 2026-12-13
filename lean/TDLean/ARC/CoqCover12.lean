/-
  TDLean.ARC.CoqCover12 -- the unnamed results of `arc-agi/ARC2_TwoCategory.v`,
  `arc-agi/ARC2_TriadicCategory.v` and `arc-agi/ARC2_KleisliSearch.v` (phase 2, fork A).

  Honest summary.
  * TwoCategory: the vertical-composition laws of the pointwise 2-cells `A ~~ B` are laws
    about PROOFS of a proposition; in Lean they hold by proof irrelevance (`rfl`), in Rocq by
    path induction. `eq_trans_assoc` is the groupoid associativity of `Eq.trans`. The strict
    2-cells are equalities (`TwoCategory.strict_iff_eq`), so whiskering, horizontal
    composition and interchange are congruence of `++`. The concrete 2-cells are list
    identities. `TWO_CATEGORY_OK` is restated as one conjunction. Nothing here is a
    non-discrete 2-category.
  * TriadicCategory: `tri_op` is the 3-element monoid `{I, N, F}` with `N² = I` and `F`
    absorbing (ℤ/2 with a zero adjoined); the "category ARC" is `Grid → Grid` under
    composition (laws by `rfl`); the Kleisli left-identity laws are the monad laws of
    `List`, `Option` and the pair monad; `pipeline_total` is vacuous (any function is total:
    NOT-PORTED); the "idempotent" lemmas never use their idempotence hypothesis.
  * KleisliSearch: four `reflexivity` facts about `F_search`/`N_search` (only the FIRST demo
    is read) and `solve_task_total` (vacuous, NOT-PORTED).
-/
import TDLean.ARC.TwoCategory
import TDLean.ARC.Kleisli

namespace TDLean.ARC.CoqCover12

open TDLean.ARC

/-! ## `ARC2_TwoCategory.v` -/

section Two
open TDLean.ARC.TaskCategory TDLean.ARC.TwoCategory

/-- ORACLE: arc-agi/ARC2_TwoCategory.v : eq2_id -/
theorem eq2Id (A : List Demo) : TaskEquiv A A := fun _ => rfl

/-- ORACLE: arc-agi/ARC2_TwoCategory.v : eq2_vcomp -/
theorem eq2Vcomp (A B C : List Demo) (h₁ : TaskEquiv A B) (h₂ : TaskEquiv B C) :
    TaskEquiv A C := fun t => (h₁ t).trans (h₂ t)

/-- Unit and associativity laws of vertical composition: equalities of proofs, which hold by
  proof irrelevance.
  ORACLE: arc-agi/ARC2_TwoCategory.v : eq2_vcomp_left_id eq2_vcomp_right_id eq2_vcomp_assoc -/
theorem eq2Vcomp_laws (A B C D : List Demo) (α : TaskEquiv A B) (β : TaskEquiv B C)
    (γ : TaskEquiv C D) (test : CGrid) :
    eq2Vcomp A A B (eq2Id A) α test = α test ∧ eq2Vcomp A B B α (eq2Id B) test = α test ∧
    eq2Vcomp A B D α (eq2Vcomp B C D β γ) test = eq2Vcomp A C D (eq2Vcomp A B C α β) γ test :=
  ⟨rfl, rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_TwoCategory.v : eq_trans_assoc -/
theorem eqTrans_assoc {T : Sort _} {a b c d : T} (p : a = b) (q : b = c) (r : c = d) :
    p.trans (q.trans r) = (p.trans q).trans r := rfl

/-- `map` distributes over `++` for the serialisation and the per-demo detector, and equal
  serialisations give equal lookups.
  ORACLE: arc-agi/ARC2_TwoCategory.v : serialize_demos_app demos_to_transforms_app demo_lookup_serialize_eq -/
theorem twoCategory_list_facts (A B : List Demo) (xs ys : List NatDemo) (g : Grid) :
    serializeDemos (A ++ B) = serializeDemos A ++ serializeDemos B ∧
    (xs ++ ys).map (fun p => demoToTransform p.1 p.2) =
      xs.map (fun p => demoToTransform p.1 p.2) ++ ys.map (fun p => demoToTransform p.1 p.2) ∧
    (serializeDemos A = serializeDemos B →
      demoLookup (serializeDemos A) g = demoLookup (serializeDemos B) g) :=
  ⟨List.map_append, List.map_append, fun h => by rw [h]⟩

/-- Strict whiskering and horizontal composition: congruence of `++`. Auxiliary to this port. -/
theorem strict_hcomp2 {A A' B B' : List Demo} (h₁ : StrictEquiv A A') (h₂ : StrictEquiv B B') :
    StrictEquiv (A ++ B) (A' ++ B') := by
  unfold StrictEquiv at *
  unfold serializeDemos at *
  rw [List.map_append, List.map_append, h₁, h₂]

/-- The concrete 2-cells.
  ORACLE: arc-agi/ARC2_TwoCategory.v : flip_h_id_left_2cell flip_h_id_right_2cell flip_h_self_equiv flip_h_triple_id_equiv flip_h_v_strict_self -/
theorem concrete_two_cells :
    TaskEquiv ([] ++ flipHTask) flipHTask ∧ TaskEquiv (flipHTask ++ []) flipHTask ∧
    TaskEquiv flipHTask flipHTask ∧ TaskEquiv (([] ++ flipHTask) ++ []) flipHTask ∧
    StrictEquiv (flipHTask ++ flipVTask) (flipHTask ++ flipVTask) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- The master theorem, restated.
  ORACLE: arc-agi/ARC2_TwoCategory.v : TWO_CATEGORY_OK -/
theorem two_category_ok :
    (∀ A, TaskEquiv A A) ∧ (∀ A B, TaskEquiv A B → TaskEquiv B A) ∧
    (∀ A B C, TaskEquiv A B → TaskEquiv B C → TaskEquiv A C) ∧
    (∀ A B (α : TaskEquiv A B) test, eq2Vcomp A A B (eq2Id A) α test = α test) ∧
    (∀ A B (α : TaskEquiv A B) test, eq2Vcomp A B B α (eq2Id B) test = α test) ∧
    (∀ A B C D (α : TaskEquiv A B) (β : TaskEquiv B C) (γ : TaskEquiv C D) test,
      eq2Vcomp A B D α (eq2Vcomp B C D β γ) test =
        eq2Vcomp A C D (eq2Vcomp A B C α β) γ test) ∧
    (∀ A, StrictEquiv A A) ∧ (∀ A B, StrictEquiv A B → StrictEquiv B A) ∧
    (∀ A B C, StrictEquiv A B → StrictEquiv B C → StrictEquiv A C) ∧
    (∀ A B, StrictEquiv A B → TaskEquiv A B) ∧
    (∀ A A' C, StrictEquiv A A' → StrictEquiv (A ++ C) (A' ++ C)) ∧
    (∀ C A A', StrictEquiv A A' → StrictEquiv (C ++ A) (C ++ A')) ∧
    (∀ A A' B B', StrictEquiv A A' → StrictEquiv B B' → StrictEquiv (A ++ B) (A' ++ B')) ∧
    (∀ A A' A'' B B' B'', StrictEquiv A A' → StrictEquiv A' A'' → StrictEquiv B B' →
      StrictEquiv B' B'' → StrictEquiv (A ++ B) (A'' ++ B'')) ∧
    (∀ A, StrictEquiv ([] ++ A) A) ∧ (∀ A, StrictEquiv (A ++ []) A) ∧
    (∀ A B C, StrictEquiv ((A ++ B) ++ C) (A ++ (B ++ C))) ∧
    (∀ A, TaskEquiv ([] ++ A) A) ∧ (∀ A, TaskEquiv (A ++ []) A) ∧
    (∀ A B C, TaskEquiv ((A ++ B) ++ C) (A ++ (B ++ C))) ∧
    (∀ A A', StrictEquiv A A' → ∀ test, taskMorphism A test = taskMorphism A' test) ∧
    (∀ A B, TaskEquiv A B ↔ taskMorphism A = taskMorphism B) ∧
    TaskEquiv ([] ++ flipHTask) flipHTask ∧ TaskEquiv (flipHTask ++ []) flipHTask ∧
    TaskEquiv flipHTask flipHTask ∧ TaskEquiv (([] ++ flipHTask) ++ []) flipHTask ∧
    StrictEquiv (flipHTask ++ flipVTask) (flipHTask ++ flipVTask) := by
  refine ⟨eq2Id, fun _ _ h t => (h t).symm, eq2Vcomp, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h₁ h₂ => h₁.trans h₂,
    fun _ _ h => strict_implies_equiv h, fun _ _ _ h => strict_hcomp2 h rfl,
    fun _ _ _ h => strict_hcomp2 rfl h, fun _ _ _ _ h₁ h₂ => strict_hcomp2 h₁ h₂,
    fun _ _ _ _ _ _ h₁ h₂ h₃ h₄ => strict_hcomp2 (h₁.trans h₂) (h₃.trans h₄),
    fun _ => rfl, fun A => by rw [List.append_nil]; exact rfl, fun A B C => by rw [List.append_assoc]; exact rfl,
    fun _ _ => rfl, fun A t => by rw [List.append_nil], fun A B C t => by rw [List.append_assoc],
    fun _ _ h => strict_implies_equiv h, taskEquiv_iff, concrete_two_cells⟩

end Two

/-! ## `ARC2_TriadicCategory.v` -/

section Triadic

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : Sym3 -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : tri_op -/
def triOp : Sym3 → Sym3 → Sym3
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

/-- The five operation-table facts.
  ORACLE: arc-agi/ARC2_TriadicCategory.v : I_left I_right N_self_inverse F_absorbs_left F_absorbs_right -/
theorem triOp_table :
    (∀ s, triOp .I s = s) ∧ (∀ s, triOp s .I = s) ∧ triOp .N .N = .I ∧
    (∀ s, triOp .F s = .F) ∧ (∀ s, triOp s .F = .F) := by
  refine ⟨fun s => ?_, fun s => ?_, rfl, fun s => ?_, fun s => ?_⟩ <;> cases s <;> rfl

/-- `tri_op` is associative and commutative: `{I, N, F}` is ℤ/2 with a zero adjoined (absent
  in Rocq). ORACLE: arc-agi/ARC2_TriadicCategory.v : tri_op -/
theorem triOp_comm_assoc (a b c : Sym3) :
    triOp a b = triOp b a ∧ triOp (triOp a b) c = triOp a (triOp b c) := by
  cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : GridMor -/
abbrev GridMor := Grid → Grid
/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : arc_id -/
def arcId : GridMor := fun g => g
/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : arc_compose -/
def arcCompose (f g : GridMor) : GridMor := fun x => f (g x)

/-- The category laws of `Grid → Grid`, and the idempotence lemmas (whose idempotence
  hypothesis is unused).
  ORACLE: arc-agi/ARC2_TriadicCategory.v : arc_id_left arc_id_right arc_compose_assoc id_is_idempotent idempotent_compose_id_left idempotent_compose_id_right -/
theorem arc_category_laws (f g h : GridMor) :
    arcCompose arcId f = f ∧ arcCompose f arcId = f ∧
    arcCompose f (arcCompose g h) = arcCompose (arcCompose f g) h ∧
    arcCompose arcId arcId = arcId := ⟨rfl, rfl, rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : bind_F -/
def bindF {A B : Type} : List A → (A → List B) → List B
  | [], _ => []
  | x :: xs, k => k x ++ bindF xs k

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : bind_F_app -/
theorem bindF_append {A B : Type} (m₁ m₂ : List A) (k : A → List B) :
    bindF (m₁ ++ m₂) k = bindF m₁ k ++ bindF m₂ k := by
  induction m₁ with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, bindF, bindF, ih, List.append_assoc]

/-- Auxiliary to this port. -/
theorem bindF_pure {A : Type} : ∀ m : List A, bindF m (fun a => [a]) = m
  | [] => rfl
  | x :: xs => by rw [bindF, bindF_pure xs]; rfl

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : law_solves id_solves_diagonal -/
theorem id_solves_diagonal (ds : List NatDemo) (h : ∀ p ∈ ds, p.1 = p.2) :
    Kleisli.LawSolves arcId ds := h

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : arc_pipeline -/
def arcPipeline (g : Grid) : Option (List (Nat × Nat × Nat)) × Option (List (Nat × Nat × Nat)) :=
  (some (Kleisli.fStage 0 g), some (Kleisli.fStage 0 g))

/-- ORACLE: arc-agi/ARC2_TriadicCategory.v : pipeline_empty -/
theorem pipeline_empty : arcPipeline [] = (some [], some []) := rfl

/-- The three Kleisli left-identity laws.
  ORACLE: arc-agi/ARC2_TriadicCategory.v : kleisliF_id_left kleisliN_id_left kleisliI_id_left -/
theorem kleisli_id_left {A B : Type} (f : A → List B) (g : A → Option B)
    (h : A → Kleisli.Diag B) (a : A) :
    bindF [a] f = f a ∧ (some a).bind g = g a ∧ Kleisli.Diag.bind (Kleisli.Diag.pure a) h = h a :=
  ⟨List.append_nil _, rfl, rfl⟩

/-- The master theorem, restated (the vacuous totality conjunct included).
  ORACLE: arc-agi/ARC2_TriadicCategory.v : ARC_master -/
theorem arc_master :
    (∀ f, arcCompose arcId f = f) ∧ (∀ f, arcCompose f arcId = f) ∧
    (∀ f g h, arcCompose f (arcCompose g h) = arcCompose (arcCompose f g) h) ∧
    (∀ (A B : Type) (a : A) (k : A → List B), bindF [a] k = k a) ∧
    (∀ (A : Type) (m : List A), bindF m (fun a => [a]) = m) ∧
    (∀ (A B : Type) (a : A) (k : A → Option B), (some a).bind k = k a) ∧
    (∀ (A : Type) (m : Option A), m.bind some = m) ∧
    (∀ (A B : Type) (a : A) (k : A → Kleisli.Diag B),
      Kleisli.Diag.bind (Kleisli.Diag.pure a) k = k a) ∧
    (∀ (A : Type) (m : Kleisli.Diag A), Kleisli.Diag.bind m Kleisli.Diag.pure = m) ∧
    (Kleisli.Diag Unit → ∀ x : Kleisli.Diag Unit, x = ((), ())) ∧
    (∃ l : List Unit, l.length = 2) ∧
    (∀ g : Grid, ∃ r, arcPipeline g = r) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => List.append_nil _,
    fun _ => bindF_pure, fun _ _ _ _ => rfl, fun _ m => by cases m <;> rfl,
    fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ⟨[(), ()], rfl⟩, fun g => ⟨_, rfl⟩⟩

end Triadic

/-! ## `ARC2_KleisliSearch.v` -/

section KS
open TDLean.ARC.Kleisli

/-- Only the first demo is read; the empty-demo defaults.
  ORACLE: arc-agi/ARC2_KleisliSearch.v : F_search_empty_is_nil apply_frule_nil_is_id N_search_empty F_search_uses_first_demo_only N_search_uses_first_demo_only -/
theorem search_first_demo (p : NatDemo) (rest : List NatDemo) (c : Nat) :
    fSearch [] = [] ∧ applyFrule [] c = c ∧ nSearch [] = ((0, 0), (0, 0)) ∧
    fSearch (p :: rest) = fSearchOne p ∧ nSearch (p :: rest) = (gridDims p.1, gridDims p.2) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end KS

end TDLean.ARC.CoqCover12
