/-
  TDLean.AIML.CoqCover1 -- unnamed `ai-ml/` results, part 1 (phase 2 of the Coq migration):
  `BalancedComputer.v`, `DiamondLearning.v`, `FieldDerivedClassifier.v`, `Language.v`,
  `LanguageFunctor.v`, `Transformer.v`, `SAT3English.v`, `MemoryTriple.v`.

  Each theorem restates one or more Coq results in the Lean objects of the existing AIML
  modules (COVERED), checks a batch of finite facts at once (TABLE), or ports a small missing
  definition with its lemma (PORTED). Records: `docs/migration/dispositions/ai-ml.tsv`.

  Tier: L1 at most (`propext`, `Classical.choice`, `Quot.sound`); the real-number facts use
  mathlib's `ℝ`. No `sorry`, `axiom`, `opaque`, `unsafe`, `native_decide`.
-/
import TDLean.AIML.ComputerBalanced
import TDLean.AIML.LearningDiamond
import TDLean.AIML.Language
import TDLean.AIML.Transformer
import TDLean.AIML.SAT3English
import TDLean.Spectral.TowerConstruction
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.AIML.CoqCover1

/-! ## `BalancedComputer.v` -/

namespace Balanced

open TDLean.AIML.ComputerBalanced

/-- The literal interval facts behind `midpoint`, `lookup_table_computer`,
  `brute_force_computer`.
  ORACLE: ai-ml/BalancedComputer.v : half_in_01 zero_in_01 one_in_01 -/
theorem unit_interval_literals :
    ((0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1) ∧ ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1) ∧
      ((0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1) := by
  norm_num

/-- `RH_map`, `PNP_map` and `Poincare_map` are all *defined* as `self_dual = 1 - t`, so each
  "condition" at the balanced computer is `self_dual (1/2) = 1/2`, the fixed-point fact.
  ORACLE: ai-ml/BalancedComputer.v : balanced_at_PNP balanced_at_RH balanced_on_clifford_torus -/
theorem balanced_fixed : selfDual (1 / 2) = 1 / 2 :=
  (self_dual_unique_fixed_point _).2 rfl

/-- The two summary theorems: involution, unique fixed point `1/2`, time = space = `1/2` at the
  balanced computer, and the linear cost bound `n + 1 ≤ c n + c`.
  ORACLE: ai-ml/BalancedComputer.v : balanced_finds_RH_linearly master_theorem -/
theorem balanced_master :
    (∀ t : ℝ, selfDual (selfDual t) = t) ∧ (∀ t : ℝ, selfDual t = t ↔ t = 1 / 2) ∧
      selfDual (1 / 2) = 1 / 2 ∧ (1 / 2 : ℝ) = selfDual (1 / 2) ∧
      ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, n + 1 ≤ c * n + c :=
  ⟨self_dual_involution, self_dual_unique_fixed_point, balanced_fixed, balanced_fixed.symm,
    total_cost_is_linear⟩

end Balanced

/-! ## `DiamondLearning.v` -/

namespace Diamond

open TDLean.AIML.LearningDiamond

/-- Coq `Vertex`. -/
inductive Vertex | E | N | W | S
  deriving DecidableEq

/-- ORACLE: ai-ml/DiamondLearning.v : four_vertices -/
theorem four_vertices (v : Vertex) : v = .E ∨ v = .N ∨ v = .W ∨ v = .S := by
  cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem sym3_cases (x : Sym3) : x = .I ∨ x = .N ∨ x = .F := by
  cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- ORACLE: ai-ml/DiamondLearning.v : tensor_from_diamond_total -/
theorem tensor_from_diamond_total (a : Axis) (o : Op) (i : Inv) :
    diamond a o i = .I ∨ diamond a o i = .N ∨ diamond a o i = .F :=
  sym3_cases _

/-- Coq `CellReason`. -/
inductive CellReason | idPass | nnResolve | fAbsorb | diamondActive
  deriving DecidableEq

/-- Coq `explain_cell`. -/
def explainCell (M : Tensor) (a : Axis) (o : Op) (i : Inv) : CellReason :=
  match M a o i, diamond a o i with
  | .F, _ => .fAbsorb
  | _, .F => .fAbsorb
  | .N, .N => .nnResolve
  | .I, .I => .idPass
  | _, _ => .diamondActive

/-- ORACLE: ai-ml/DiamondLearning.v : explanation_total -/
theorem explanation_total (M : Tensor) (a : Axis) (o : Op) (i : Inv) :
    explainCell M a o i = .idPass ∨ explainCell M a o i = .nnResolve ∨
      explainCell M a o i = .fAbsorb ∨ explainCell M a o i = .diamondActive := by
  generalize explainCell M a o i = r
  cases r
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- `T_compose M_in tensor_from_diamond` is `learnStep M_in`; `F` absorbs on either side.
  ORACLE: ai-ml/DiamondLearning.v : explanation_matches_F_absorb -/
theorem explanation_matches_F_absorb (M : Tensor) (a : Axis) (o : Op) (i : Inv)
    (h : M a o i = .F ∨ diamond a o i = .F) : learnStep M a o i = .F := by
  unfold learnStep
  rcases h with h | h
  · rw [h]; generalize diamond a o i = x; cases x <;> rfl
  · rw [h]; generalize M a o i = x; cases x <;> rfl

def allAxes : List Axis := [.I, .N, .F]
def allOps : List Op := [.pos, .dir, .mag, .phase]
def allInvs : List Inv := [.inI, .inN, .inF, .mp, .otI, .otN, .otF]

/-- ORACLE: ai-ml/DiamondLearning.v : axis_count op_count inv_count cell_count -/
theorem counts :
    allAxes.length = 3 ∧ allOps.length = 4 ∧ allInvs.length = 7 ∧ 3 * 4 * 7 = 84 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Diamond

/-! ## `FieldDerivedClassifier.v` (byte-identical to `number-systems/FieldInverse.v`) -/

namespace FieldDerived

open TDLean.AIML.LearningDiamond

/-- Coq `FieldToken`. -/
structure FieldToken where
  chars : ℕ
  vowels : ℕ

/-- Coq `ft_position`. -/
def ftPosition (t : FieldToken) : ℕ := 2 * (t.chars / 2) + t.chars % 2

/-- ORACLE: ai-ml/FieldDerivedClassifier.v : position_is_chars -/
theorem position_is_chars (t : FieldToken) : ftPosition t = t.chars := by
  unfold ftPosition; omega

/-- `field_full` on the eight token lengths 2–9 (`LearningDiamond.fieldFull` is `field_full`).
  ORACLE: ai-ml/FieldDerivedClassifier.v : verify_is verify_not verify_true verify_false verify_exists verify_theorem verify_identity verify_therefore -/
theorem verify_table :
    fieldFull 2 = .I ∧ fieldFull 3 = .F ∧ fieldFull 4 = .I ∧ fieldFull 5 = .N ∧
      fieldFull 6 = .F ∧ fieldFull 7 = .N ∧ fieldFull 8 = .I ∧ fieldFull 9 = .F := by
  decide

/-- Coq `CoqCandidate`. -/
inductive CoqCandidate
  | refl | exact | impl | iff | discr | contra | neg | univ | exist | arith | epos
  deriving DecidableEq

/-- Coq `generate`. -/
def generate : Sym3 → List CoqCandidate
  | .I => [.refl, .exact, .impl, .iff]
  | .N => [.discr, .contra, .neg]
  | .F => [.univ, .exist, .arith, .epos]

/-- Coq `pipeline` (`field_fold` is `LearningDiamond.fieldFold`). -/
def pipeline (cc : List ℕ) : List CoqCandidate := generate (fieldFold cc)

/-- ORACLE: ai-ml/FieldDerivedClassifier.v : pipeline_nonempty pipeline_bounded -/
theorem pipeline_facts (cc : List ℕ) : pipeline cc ≠ [] ∧ (pipeline cc).length ≤ 4 := by
  unfold pipeline
  generalize fieldFold cc = s
  cases s <;> decide

end FieldDerived

/-! ## `Language.v` -/

namespace LanguageV

open TDLean.AIML.Language

/-- Terms of the fragment: variables, `SShape`, `SDescend`. -/
inductive Tm where
  | var (x : String)
  | shape (src obs : String)
  | descend (init step : Tm)

/-- Types of the fragment: the ported `SType`s and `TTransition`. -/
inductive Ty where
  | base (T : SType)
  | trans (A B : Ty)

/-- Coq `count_observers_at` (depths in `ℤ`, as in `Language.HasType`). -/
def countObserversAt : Ctx → ℤ → ℕ
  | [], _ => 0
  | (_, ty, d', ls) :: rest, d =>
    if ty = SType.TObserver ∧ ls = Lin.Available ∧ d' = d then countObserversAt rest d + 1
    else countObserversAt rest d

/-- The rules `T_Var`, `T_Shape`, `T_Descend` of Coq `has_type` (`Language.v:304`), with the
  effect-zone relation `iez` and the depth `disc_point` left abstract. These are the only rules
  of the Coq judgment whose conclusion is an `SShape` or `SDescend` term, so the inversion
  lemmas below are the Coq ones. -/
inductive HT (iez : ℤ → ℤ → Prop) (discPoint : ℤ) : Ctx → Tm → Ty → ℤ → Prop
  | T_Var {G x T d} : lookup G x = some (T, d, Lin.Available) → HT iez discPoint G (.var x) (.base T) d
  | T_Shape {G src obs T ds dO} :
      lookup G src = some (SType.TLocated T, ds, Lin.Available) →
      lookup G obs = some (SType.TObserver, dO, Lin.Available) →
      iez ds dO → countObserversAt G dO = 1 →
      HT iez discPoint G (.shape src obs) (.base T) ds
  | T_Descend {G init step T d} :
      HT iez discPoint G init T d → HT iez discPoint G step (.trans T T) d →
      HT iez discPoint G (.descend init step) T discPoint

variable {iez : ℤ → ℤ → Prop} {discPoint : ℤ}

/-- ORACLE: ai-ml/Language.v : shape_requires_unique_observer -/
theorem shape_requires_unique_observer {G src obs T ds}
    (h : HT iez discPoint G (.shape src obs) T ds) : ∃ dO, countObserversAt G dO = 1 := by
  cases h with
  | T_Shape _ _ _ hc => exact ⟨_, hc⟩

/-- ORACLE: ai-ml/Language.v : descent_reaches_fixed_point -/
theorem descent_reaches_fixed_point {G init step T}
    (h : HT iez discPoint G (.descend init step) T discPoint) : ∃ d', HT iez discPoint G init T d' := by
  cases h with
  | T_Descend hi _ => exact ⟨_, hi⟩

/-- ORACLE: ai-ml/Language.v : descent_output_depth -/
theorem descent_output_depth {G init step T d}
    (h : HT iez discPoint G (.descend init step) T d) : d = discPoint := by
  cases h with
  | T_Descend _ _ => rfl

open TDLean.Spectral.EigenSystem in
/-- The tower limit has empty kernel (`TowerConstruction.limit_is_fixed_point`).
  ORACLE: ai-ml/Language.v : descent_is_tower_limit -/
theorem descent_is_tower_limit (F0 : FormalSystem) : ∀ p, ¬ (tower_limit F0).kernel p :=
  TDLean.Spectral.TowerConstruction.limit_is_fixed_point F0

open TDLean.Spectral.EigenSystem in
/-- Strengthened: `tower_step F` has empty kernel for every `F`, fixed point or not
  (`EigenSystem.tower_kernel_succ` at depth 0).
  ORACLE: ai-ml/Language.v : descent_idempotent -/
theorem descent_idempotent (F : FormalSystem) (_hF : ∀ p, ¬ F.kernel p) :
    ∀ p, ¬ (tower_step F).kernel p :=
  tower_kernel_succ F 0

end LanguageV

/-! ## `LanguageFunctor.v` -/

namespace LanguageFunctorV

open TDLean.AIML.Language
open TDLean.AIML.Language.Sub

/-- ORACLE: ai-ml/LanguageFunctor.v : all_constructs_distinct -/
theorem all_constructs_distinct :
    [Effect, Cause, Reflect, Axiom, Lift, Observer, Unlocated].Nodup := by decide

/-- Coq `Collapse_Stratum` (identity). -/
def collapseStratum : Sub → Option Sub := some

/-- ORACLE: ai-ml/LanguageFunctor.v : kernel_Stratum_empty stratum_kernel_size -/
theorem stratum_kernel (c : Sub) :
    ¬ inKernel collapseStratum c ∧ kernelSize collapseStratum = 0 :=
  ⟨fun h => (by cases h), rfl⟩

/-- From `Language.kernels`: Rust's kernel is exactly `{Cause}`.
  ORACLE: ai-ml/LanguageFunctor.v : rust_one_exception -/
theorem rust_one_exception :
    (∃ c, inKernel collapseRust c) ∧
      ∀ c₁ c₂, inKernel collapseRust c₁ → inKernel collapseRust c₂ → c₁ = c₂ :=
  ⟨⟨Cause, rfl⟩, fun c₁ c₂ h₁ h₂ =>
    ((kernels.1 c₁).1 h₁).trans ((kernels.1 c₂).1 h₂).symm⟩

/-- From `Language.kernels`.
  ORACLE: ai-ml/LanguageFunctor.v : python_strictly_weaker_than_rust -/
theorem python_strictly_weaker_than_rust :
    (∀ c, inKernel collapseRust c → inKernel collapsePy c) ∧
      ∃ c, inKernel collapsePy c ∧ ¬ inKernel collapseRust c :=
  ⟨fun c h => (kernels.2.1 c).2 (Or.inl ((kernels.1 c).1 h)),
    ⟨Lift, rfl, fun h => by cases h⟩⟩

/-- The table entry; the second Coq conjunct `Coq_Admit = Coq_Admit` is reflexivity, and the
  "unsoundness" in the name is a comment, not a statement.
  ORACLE: ai-ml/LanguageFunctor.v : coq_lift_exists_but_unsound -/
theorem coq_lift_admit : collapseCoq Lift = some CoqC.Admit := rfl

/-- Coq `PythonExtension`. -/
inductive PyExt | causeType | observer | lift
  deriving DecidableEq

/-- Coq `Collapse_Python_Plus`. -/
def collapsePyPlus : Sub → Option (PyC ⊕ PyExt)
  | Effect => some (.inl .Def) | Cause => some (.inr .causeType)
  | Reflect => some (.inl .Def) | Axiom => some (.inl .Raise) | Lift => some (.inr .lift)
  | Observer => some (.inr .observer) | Unlocated => some (.inl .Import)

/-- ORACLE: ai-ml/LanguageFunctor.v : python_plus_empty_kernel python_plus_reduces_kernel -/
theorem python_plus :
    (∀ c, ¬ inKernel collapsePyPlus c) ∧ kernelSize collapsePyPlus < kernelSize collapsePy := by
  refine ⟨fun c h => ?_, by decide⟩
  cases c <;> cases h

/-- Factorisation through the identity functor is definitional (the file says so).
  ORACLE: ai-ml/LanguageFunctor.v : every_functor_factorizes -/
theorem every_functor_factorizes {L : Type} (F : Sub → Option L) (c : Sub) :
    F c = (match collapseStratum c with | none => none | some s => F s) := rfl

end LanguageFunctorV

/-! ## `Transformer.v` -/

namespace TransformerV

open TDLean.AIML.Transformer

/-- A uniform family of `≥ 2` weights has no unique minimiser (`uniform_no_unique_min`).
  ORACLE: ai-ml/Transformer.v : T2_T3_uniform_breaks_chain -/
theorem uniform_breaks_chain {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℝ) (hu : IsUniform w) :
    ¬ ∃! i : Fin n, ∀ j : Fin n, w i ≤ w j :=
  uniform_no_unique_min hn w hu

end TransformerV

/-! ## `SAT3English.v` -/

namespace SAT3EnglishV

open TDLean.AIML.SAT3 TDLean.AIML.SAT3English

/-- The master theorem, conjunct by conjunct from the ported rows (the discourse graph is a node
  set and `add_sentence` is `++ encode s`; `DIMENSION_SIZE = 100`).
  ORACLE: ai-ml/SAT3English.v : english_3sat_master -/
theorem english_3sat_master :
    (∀ (w : ℕ) (v : Verb), Satisfiable (encode (.decl (.proper w) (.intrans v)))) ∧
    (∀ e r : ℕ, e < 100 → r < 100 → entityVar e ≠ relationVar r) ∧
    (∀ (g : NodeSet) (s : Sentence) (a : Assignment),
      Satisfies a g → Satisfies a (encode s) → Satisfies a (g ++ encode s)) ∧
    (∀ e₁ e₂ : ℕ, entityVar e₁ = entityVar e₂ → e₁ = e₂) ∧
    (∀ (v : Verb) (obj subj : ℕ),
      unit (.pos (roleVar (subj * 3 + 0) v.id)) ∈ encodeVP 3 (.trans v (.proper obj)) subj ∧
      unit (.pos (roleVar (subj * 3 + 1) v.id)) ∈
        encodeVP 3 (.passive v (some (.proper obj))) subj) ∧
    (∀ (n : Noun) (e : ℕ) (vp : NodeSet),
      ¬ Satisfiable (encodeQuantifier .every n vp [e] ++ encodeQuantifier .no n [] [e])) ∧
    (∀ (g : NodeSet) (s : Sentence) (a : Assignment), Satisfies a (g ++ encode s) → Satisfies a g) :=
  ⟨fun w v => (atomic_satisfiable w 0 0 v).1,
    fun e r he hr => (dimensions e r 0 0 0 0).1 he hr,
    fun g s a h₁ h₂ => (add_sentence_satisfies g s a).2 ⟨h₁, h₂⟩,
    fun e₁ e₂ h => by simpa [entityVar] using h,
    passive_role_swap, quantifier_consistency,
    fun g s a h => ((add_sentence_satisfies g s a).1 h).1⟩

end SAT3EnglishV

/-! ## `MemoryTriple.v` -/

namespace MemoryV

open TDLean.Spectral.EigenSystem in
/-- `MemFormalSystem`, `mem_tower`, `mem_tower_limit` are verbatim copies of `FormalSystem`,
  `tower`, `tower_limit`; the limit kernel is `False` by definition
  (`TowerConstruction.limit_is_fixed_point`). The `memory_lefschetz_number ≠ 0` hypothesis of
  `memory_fixed_point_exists` is unused.
  ORACLE: ai-ml/MemoryTriple.v : mem_limit_is_fixed_point memory_fixed_point_exists override_then_converge -/
theorem mem_limit_is_fixed_point (F0 : FormalSystem) : ∀ p, ¬ (tower_limit F0).kernel p :=
  TDLean.Spectral.TowerConstruction.limit_is_fixed_point F0

end MemoryV

end TDLean.AIML.CoqCover1
