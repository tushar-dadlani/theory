/-
  TDLean.ARC.Fredholm -- the "ARC-AGI Fredholm predicate system": a task queue with an
  axiomatised classifier, two inconsistent axioms, and a termination axiom that is provable.

  ORACLE: arc-agi/fredholm_arc.v

  WHAT THE ROCQ FILE DOES. Grids are functions `ℕ × ℕ → ℕ`; predicates and rules are syntax
  whose semantics (`eval_pred`, `eval_rule`, `rule_from`) are `Axiom`s; a `SystemState` holds
  predicate lists, four counters called a "Fredholm state" (`index = ker − coker`, no operator
  anywhere), open goals and two task lists; `apply_transition` moves one task. The banner says
  "FULLY PROVED — zero admits", over 21 axioms. Of those:
  * interface hypotheses, consistent (here structure fields, `Engine` and `Classifier`, with
    models `basicEngine`, `classifier_exists`): `eval_pred`, `eval_and/or/not`, `eval_rule`,
    `rule_from`, `rule_from_monotone`, `classify_task`, `classify_*_sound` (4),
    `compose_noncommutative` (`composeNoncomm_holds`);
  * provable: `predicate_eqb`/`predicate_eqb_iff` (`Predicate` has decidable equality,
    `predicateEqb_iff`), `task_eqb`/`task_eqb_iff` (classically, `taskEqb_iff`), and the
    "key axiom" `process_own_remaining`, which is equivalent to `process_terminates`
    (`process_terminates`: proved, as the comment above the axiom sketches);
  * **inconsistent**: `synthesize_sound` (a state may list as open goal a task with two
    examples sharing an input but not an output; no rule covers it:
    `synthesize_sound_inconsistent`), and `predicate_minimality` (a fixed-point state with no
    solved task and one predicate: `predicate_minimality_inconsistent`). Rocq's
    `lift_is_lossless` part 2, `simultaneous_discovery` and `godel_sequence_lossless` part 2
    rest on `synthesize_sound`.
  What survives: coverage is monotone and preserved by lifting (`lift_preserves_coverage`,
  `godel_sequence_covers`), each transition shrinks the queue, the counter "index" moves by
  at most 1 per step, and the solved/remaining partition is preserved.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.AbsoluteValue.Basic

namespace TDLean.ARC.Fredholm

/-- ORACLE: arc-agi/fredholm_arc.v : Cell -/
abbrev Cell := ℕ × ℕ

/-- ORACLE: arc-agi/fredholm_arc.v : Grid, Color -/
abbrev Grid := Cell → ℕ

/-- ORACLE: arc-agi/fredholm_arc.v : Axis -/
inductive Axis | H | V | D1 | D2
  deriving DecidableEq

/-- ORACLE: arc-agi/fredholm_arc.v : Direction -/
inductive Direction | N | S | E | W
  deriving DecidableEq

/-- ORACLE: arc-agi/fredholm_arc.v : Predicate -/
inductive Predicate
  | isColor (c : ℕ) | isSingleton | isMarker | equalsNeighbor | onBorder
  | minNeighbors (k : ℕ) | inRowMajority | inColMajority | symmetricTo (a : Axis)
  | bfsDistToColor (c k : ℕ) | componentSize (k : ℕ)
  | pAnd (p q : Predicate) | pOr (p q : Predicate) | pNot (p : Predicate)
  deriving DecidableEq

/-- ORACLE: arc-agi/fredholm_arc.v : predicate_eqb -/
def predicateEqb (P Q : Predicate) : Bool := decide (P = Q)

/-- The axiom `predicate_eqb_iff` is a theorem: `Predicate` is a first-order inductive type.
  ORACLE: arc-agi/fredholm_arc.v : predicate_eqb_iff -/
theorem predicateEqb_iff (P Q : Predicate) : predicateEqb P Q = true ↔ P = Q :=
  decide_eq_true_iff

/-- ORACLE: arc-agi/fredholm_arc.v : Extract -/
inductive Extract
  | constant (c : ℕ) | globalMajority | globalRarest | rowMajority | colMajority
  | neighborColor (d : Direction) | ifPredE (p : Predicate) (a b : Extract)
  | composeExtract (a b : Extract)

/-- ORACLE: arc-agi/fredholm_arc.v : Rule -/
inductive Rule
  | forEachCell (p : Predicate) (e : Extract)
  | compose (r s : Rule)
  | region (p : Predicate) (r : Rule)
  | fixedPoint (r : Rule) (n : ℕ)

/-- The semantic axioms of the file as an explicit, unasserted interface.
  ORACLE: arc-agi/fredholm_arc.v : eval_pred, eval_and, eval_or, eval_not, eval_rule,
  rule_from, rule_from_monotone -/
structure Engine where
  evalPred : Predicate → Grid → Cell → Bool
  eval_and : ∀ P Q g c, evalPred (.pAnd P Q) g c = (evalPred P g c && evalPred Q g c)
  eval_or : ∀ P Q g c, evalPred (.pOr P Q) g c = (evalPred P g c || evalPred Q g c)
  eval_not : ∀ P g c, evalPred (.pNot P) g c = !evalPred P g c
  evalRule : Rule → Grid → Grid
  ruleFrom : List Predicate → Rule → Prop
  ruleFrom_mono : ∀ A A' R, (∀ P ∈ A, P ∈ A') → ruleFrom A R → ruleFrom A' R

/-- ORACLE: arc-agi/fredholm_arc.v : commutes, and_commutes -/
theorem and_commutes (E : Engine) (P Q : Predicate) (g : Grid) (c : Cell) :
    E.evalPred (.pAnd P Q) g c = E.evalPred (.pAnd Q P) g c := by
  rw [E.eval_and, E.eval_and, Bool.and_comm]

/-- The leftmost rule constructor, used for a model.
  ORACLE: arc-agi/fredholm_arc.v -- auxiliary to this port -/
def Rule.leftTag : Rule → ℕ
  | .forEachCell _ _ => 0
  | .compose r _ => r.leftTag
  | .region _ _ => 1
  | .fixedPoint _ _ => 2

/-- Boolean evaluation with atoms false.
  ORACLE: arc-agi/fredholm_arc.v -- auxiliary to this port -/
def basicEval : Predicate → Bool
  | .pAnd p q => basicEval p && basicEval q
  | .pOr p q => basicEval p || basicEval q
  | .pNot p => !basicEval p
  | _ => false

/-- A model of the semantic axioms.
  ORACLE: arc-agi/fredholm_arc.v -- auxiliary to this port -/
def basicEngine : Engine where
  evalPred P _ _ := basicEval P
  eval_and _ _ _ _ := rfl
  eval_or _ _ _ _ := rfl
  eval_not _ _ _ := rfl
  evalRule R _ _ := R.leftTag
  ruleFrom _ _ := True
  ruleFrom_mono _ _ _ _ h := h

/-- ORACLE: arc-agi/fredholm_arc.v : compose_noncommutative -/
def ComposeNoncommHyp (E : Engine) : Prop :=
  ∃ R₁ R₂ g, E.evalRule (.compose R₁ R₂) g ≠ E.evalRule (.compose R₂ R₁) g

/-- `compose_noncommutative` is consistent with the other semantic axioms.
  ORACLE: arc-agi/fredholm_arc.v : compose_noncommutative -/
theorem composeNoncomm_holds : ComposeNoncommHyp basicEngine :=
  ⟨.forEachCell .isMarker (.constant 0), .region .isMarker (.forEachCell .isMarker (.constant 0)),
    fun _ => 0, fun h => absurd (congrFun h (0, 0)) (by decide)⟩

/-! ## Tasks and coverage -/

/-- ORACLE: arc-agi/fredholm_arc.v : Task, Example -/
abbrev Task := List (Grid × Grid) × Grid

/-- ORACLE: arc-agi/fredholm_arc.v : solves_task, solves_example -/
def SolvesTask (E : Engine) (R : Rule) (t : Task) : Prop := ∀ ex ∈ t.1, E.evalRule R ex.1 = ex.2

/-- ORACLE: arc-agi/fredholm_arc.v : covers -/
def Covers (E : Engine) (A : List Predicate) (t : Task) : Prop :=
  ∃ R, E.ruleFrom A R ∧ SolvesTask E R t

/-- ORACLE: arc-agi/fredholm_arc.v : covers_monotone -/
theorem covers_mono (E : Engine) {A A' : List Predicate} {t : Task} (h : ∀ P ∈ A, P ∈ A')
    (hc : Covers E A t) : Covers E A' t := by
  obtain ⟨R, hR, hs⟩ := hc
  exact ⟨R, E.ruleFrom_mono A A' R h hR, hs⟩

open Classical in
/-- ORACLE: arc-agi/fredholm_arc.v : task_eqb -/
noncomputable def taskEqb (t₁ t₂ : Task) : Bool := decide (t₁ = t₂)

/-- The axiom `task_eqb_iff` holds classically (tasks contain functions `ℕ × ℕ → ℕ`, so no
  computable `task_eqb` exists). ORACLE: arc-agi/fredholm_arc.v : task_eqb_iff -/
theorem taskEqb_iff (t₁ t₂ : Task) : taskEqb t₁ t₂ = true ↔ t₁ = t₂ := by
  simp [taskEqb]

/-- ORACLE: arc-agi/fredholm_arc.v : remove_task -/
noncomputable def removeTask (t : Task) (ts : List Task) : List Task :=
  ts.filter (fun t' => !taskEqb t t')

/-- ORACLE: arc-agi/fredholm_arc.v : remove_task_length -/
theorem removeTask_length {t : Task} {ts : List Task} (h : t ∈ ts) :
    (removeTask t ts).length < ts.length := by
  unfold removeTask
  apply List.length_filter_lt_length_iff_exists.2
  exact ⟨t, h, by simp [taskEqb]⟩

/-- ORACLE: arc-agi/fredholm_arc.v : remove_task_not_in, remove_task_subset -/
theorem mem_removeTask {t t' : Task} {ts : List Task} :
    t' ∈ removeTask t ts ↔ t' ∈ ts ∧ t' ≠ t := by
  unfold removeTask taskEqb
  rw [List.mem_filter]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  exact and_congr_right fun _ => ⟨fun h e => h e.symm, fun h e => h e.symm⟩

/-! ## States and transitions -/

/-- ORACLE: arc-agi/fredholm_arc.v : OpenGoalType -/
inductive OpenGoalType | primitive | compositional (r : Rule)

/-- ORACLE: arc-agi/fredholm_arc.v : OpenGoal -/
structure OpenGoal where
  type : OpenGoalType
  task : Task

/-- ORACLE: arc-agi/fredholm_arc.v : is_primitive_og -/
def OpenGoal.isPrimitive (og : OpenGoal) : Bool :=
  match og.type with
  | .primitive => true
  | _ => false

/-- ORACLE: arc-agi/fredholm_arc.v : FredholmState -/
structure FState where
  kerComm : ℕ
  kerNC : ℕ
  kerPrim : ℕ
  coker : ℕ

/-- `ker − coker` of four counters; no operator is involved.
  ORACLE: arc-agi/fredholm_arc.v : fredholm_index, ker_total -/
def FState.index (s : FState) : ℤ := (s.kerComm + s.kerNC + s.kerPrim : ℕ) - (s.coker : ℤ)

/-- ORACLE: arc-agi/fredholm_arc.v : SystemState -/
structure SystemState where
  Acomm : List Predicate
  Anc : List Predicate
  fred : FState
  openGoals : List OpenGoal
  solved : List Task
  remaining : List Task

/-- ORACLE: arc-agi/fredholm_arc.v : sys_A -/
def SystemState.A (S : SystemState) : List Predicate := S.Acomm ++ S.Anc

/-- ORACLE: arc-agi/fredholm_arc.v : godel_sentences -/
def SystemState.godelSentences (S : SystemState) : List OpenGoal :=
  S.openGoals.filter OpenGoal.isPrimitive

/-- ORACLE: arc-agi/fredholm_arc.v : TransitionCase -/
inductive TransitionCase
  | comm (R : Rule) | nc (R : Rule) | newComm (P : Predicate) | og (o : OpenGoal)

/-- ORACLE: arc-agi/fredholm_arc.v : apply_transition -/
noncomputable def applyTransition (S : SystemState) (t : Task) : TransitionCase → SystemState
  | .comm _ => ⟨S.Acomm, S.Anc, S.fred, S.openGoals, t :: S.solved, removeTask t S.remaining⟩
  | .nc _ => ⟨S.Acomm, S.Anc, ⟨S.fred.kerComm, S.fred.kerNC - 1, S.fred.kerPrim, S.fred.coker - 1⟩,
      S.openGoals, t :: S.solved, removeTask t S.remaining⟩
  | .newComm P => ⟨P :: S.Acomm, S.Anc,
      ⟨S.fred.kerComm - 1, S.fred.kerNC, S.fred.kerPrim, S.fred.coker - 1⟩,
      S.openGoals, t :: S.solved, removeTask t S.remaining⟩
  | .og o => ⟨S.Acomm, S.Anc, ⟨S.fred.kerComm, S.fred.kerNC, S.fred.kerPrim + 1, S.fred.coker⟩,
      o :: S.openGoals, S.solved, removeTask t S.remaining⟩

/-- ORACLE: arc-agi/fredholm_arc.v : apply_transition_remaining -/
theorem applyTransition_remaining (S : SystemState) (t : Task) (tc : TransitionCase) :
    (applyTransition S t tc).remaining = removeTask t S.remaining := by
  cases tc <;> rfl

/-- ORACLE: arc-agi/fredholm_arc.v : transition_decreases_remaining, apply_transition_shrinks -/
theorem transition_decreases_remaining (S : SystemState) (t : Task) (tc : TransitionCase)
    (h : t ∈ S.remaining) : (applyTransition S t tc).remaining.length < S.remaining.length := by
  rw [applyTransition_remaining]; exact removeTask_length h

/-- ORACLE: arc-agi/fredholm_arc.v : index_changes_by_one -/
theorem index_changes_by_one (S : SystemState) (t : Task) (tc : TransitionCase) :
    |(applyTransition S t tc).fred.index - S.fred.index| ≤ 1 := by
  cases tc <;> simp only [applyTransition, FState.index] <;> rw [abs_le] <;> constructor <;> omega

/-- ORACLE: arc-agi/fredholm_arc.v : inv_task_partition, inv_partition_preserved -/
theorem partition_preserved (S : SystemState) (t : Task) (tc : TransitionCase)
    (h : ∀ t', ¬ (t' ∈ S.solved ∧ t' ∈ S.remaining)) :
    ∀ t', ¬ (t' ∈ (applyTransition S t tc).solved ∧ t' ∈ (applyTransition S t tc).remaining) := by
  intro t' ⟨hs, hr⟩
  rw [applyTransition_remaining, mem_removeTask] at hr
  cases tc <;> simp only [applyTransition, List.mem_cons] at hs <;>
    first
    | exact h t' ⟨hs, hr.1⟩
    | (rcases hs with rfl | hs; exact hr.2 rfl; exact h t' ⟨hs, hr.1⟩)

/-! ## Processing the queue: the "key axiom" is a theorem -/

/-- ORACLE: arc-agi/fredholm_arc.v : process_tasks -/
noncomputable def processTasks (cl : SystemState → Task → TransitionCase) :
    List Task → SystemState → SystemState
  | [], S => S
  | t :: rest, S => processTasks cl rest (applyTransition S t (cl S t))

open Classical in
/-- ORACLE: arc-agi/fredholm_arc.v -- auxiliary to this port -/
theorem processTasks_remaining (cl : SystemState → Task → TransitionCase) :
    ∀ (ts : List Task) (S : SystemState),
      (processTasks cl ts S).remaining = S.remaining.filter (fun t' => decide (t' ∉ ts))
  | [], S => by simp [processTasks]
  | t :: rest, S => by
      rw [processTasks, processTasks_remaining cl rest, applyTransition_remaining, removeTask,
        List.filter_filter]
      congr 1; funext t'
      simp [taskEqb, eq_comm, Bool.and_comm]

/-- The Rocq `Axiom process_own_remaining` (stated as `In t R' → In t R ∧ ¬ In t R`) is
  equivalent to this, and it is provable, for every classifier.
  ORACLE: arc-agi/fredholm_arc.v : process_own_remaining, process_terminates, process_all_empty -/
theorem process_terminates (cl : SystemState → Task → TransitionCase) (S : SystemState) :
    (processTasks cl S.remaining S).remaining = [] := by
  classical
  rw [processTasks_remaining, List.filter_eq_nil_iff]
  intro t ht; simp [ht]

/-- ORACLE: arc-agi/fredholm_arc.v : process_own_remaining -/
theorem process_own_remaining (cl : SystemState → Task → TransitionCase) (S : SystemState)
    (t : Task) (h : t ∈ (processTasks cl S.remaining S).remaining) :
    t ∈ S.remaining ∧ t ∉ S.remaining := by
  rw [process_terminates] at h; simp at h

/-! ## The classifier: consistent -/

/-- The classifier axioms as an explicit interface.
  ORACLE: arc-agi/fredholm_arc.v : classify_task, classify_comm_sound, classify_nc_sound,
  classify_newc_sound, classify_og_sound -/
structure Classifier (E : Engine) where
  classify : SystemState → Task → TransitionCase
  comm_sound : ∀ S t R, classify S t = .comm R → E.ruleFrom S.A R ∧ SolvesTask E R t
  nc_sound : ∀ S t R, classify S t = .nc R → SolvesTask E R t
  newc_sound : ∀ S t P, classify S t = .newComm P → Covers E (P :: S.A) t ∧ ¬ Covers E S.A t
  og_sound : ∀ S t o, classify S t = .og o → ¬ Covers E S.A t ∧ o.task = t

open Classical in
/-- The classifier axioms are satisfiable for every engine.
  ORACLE: arc-agi/fredholm_arc.v : classify_task -/
theorem classifier_exists (E : Engine) : Nonempty (Classifier E) := by
  refine ⟨⟨fun S t => if h : Covers E S.A t then .comm (Classical.choose h) else .og ⟨.primitive, t⟩,
    ?_, ?_, ?_, ?_⟩⟩
  · intro S t R hc
    dsimp only at hc
    split at hc
    · next h => cases hc; exact Classical.choose_spec h
    · cases hc
  · intro S t R hc
    dsimp only at hc
    split at hc <;> cases hc
  · intro S t P hc
    dsimp only at hc
    split at hc <;> cases hc
  · intro S t o hc
    dsimp only at hc
    split at hc
    · cases hc
    · next h => cases hc; exact ⟨h, rfl⟩

/-! ## Two inconsistent axioms -/

/-- A task no rule solves: one input, two outputs.
  ORACLE: arc-agi/fredholm_arc.v -- auxiliary to this port -/
def badTask : Task := ([(fun _ => 0, fun _ => 0), (fun _ => 0, fun _ => 1)], fun _ => 0)

/-- ORACLE: arc-agi/fredholm_arc.v -- auxiliary to this port -/
theorem badTask_uncovered (E : Engine) (A : List Predicate) : ¬ Covers E A badTask := by
  rintro ⟨R, _, hs⟩
  have h1 := hs _ (List.mem_cons_self ..)
  have h2 := hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have := congrFun (h1.symm.trans h2) (0, 0)
  simp at this

/-- **Inconsistent.** `synthesize_sound` quantifies over every state, including one whose open
  goals list an unsolvable task.
  ORACLE: arc-agi/fredholm_arc.v : synthesize_sound, synthesize_pred, lift_is_lossless -/
theorem synthesize_sound_inconsistent (E : Engine) (synth : OpenGoal → Predicate) :
    ¬ ∀ (og : OpenGoal) (S : SystemState), og ∈ S.godelSentences →
      Covers E (synth og :: S.A) og.task := by
  intro h
  let og : OpenGoal := ⟨.primitive, badTask⟩
  exact badTask_uncovered E _
    (h og ⟨[], [], ⟨0, 0, 0, 0⟩, [og], [], []⟩ (by simp [SystemState.godelSentences, og,
      OpenGoal.isPrimitive]))

/-- ORACLE: arc-agi/fredholm_arc.v : is_fixed_point, at_fixed_point -/
def IsFixedPoint (cl : SystemState → Task → TransitionCase) (S : SystemState) : Prop :=
  S.remaining = [] ∨ ∀ t ∈ S.remaining, ∃ o, cl S t = .og o

/-- ORACLE: arc-agi/fredholm_arc.v : remove_pred -/
def removePred (P : Predicate) (A : List Predicate) : List Predicate :=
  A.filter (fun p => !predicateEqb p P)

/-- **Inconsistent.** `predicate_minimality` fails at the state with one predicate and no tasks.
  ORACLE: arc-agi/fredholm_arc.v : predicate_minimality -/
theorem predicate_minimality_inconsistent (E : Engine) (cl : SystemState → Task → TransitionCase) :
    ¬ ∀ S : SystemState, IsFixedPoint cl S → (∀ t ∈ S.solved, Covers E S.A t) →
      ∀ P ∈ S.Acomm, ∃ t ∈ S.solved, ¬ Covers E (removePred P S.Acomm ++ S.Anc) t := by
  intro h
  obtain ⟨t, ht, _⟩ := h ⟨[.isMarker], [], ⟨0, 0, 0, 0⟩, [], [], []⟩ (Or.inl rfl)
    (fun _ h => by simp at h) .isMarker (List.mem_singleton_self _)
  simp at ht

/-! ## What survives of the lifting -/

/-- ORACLE: arc-agi/fredholm_arc.v : lift_system -/
def liftSystem (synth : OpenGoal → Predicate) (S : SystemState) : SystemState :=
  ⟨S.Acomm ++ S.godelSentences.map synth, S.Anc, ⟨0, 0, 0, 0⟩, [], [], S.solved ++ S.remaining⟩

/-- Part 1 of `lift_is_lossless`, which needs no synthesis axiom.
  ORACLE: arc-agi/fredholm_arc.v : lift_is_lossless, one_lift_covers -/
theorem lift_preserves_coverage (E : Engine) (synth : OpenGoal → Predicate) (S : SystemState)
    (t : Task) (h : Covers E S.A t) : Covers E (liftSystem synth S).A t := by
  apply covers_mono E _ h
  intro P hP
  simp only [SystemState.A, liftSystem, List.mem_append] at hP ⊢
  rcases hP with hP | hP
  exacts [.inl (.inl hP), .inr hP]

/-- ORACLE: arc-agi/fredholm_arc.v : iterate_lift -/
def iterateLift (synth : OpenGoal → Predicate) : SystemState → ℕ → SystemState
  | S, 0 => S
  | S, n + 1 => iterateLift synth (liftSystem synth S) n

/-- ORACLE: arc-agi/fredholm_arc.v : godel_sequence_covers -/
theorem godel_sequence_covers (E : Engine) (synth : OpenGoal → Predicate) :
    ∀ (n : ℕ) (S : SystemState) (t : Task), Covers E S.A t → Covers E (iterateLift synth S n).A t
  | 0, _, _, h => h
  | n + 1, S, t, h => godel_sequence_covers E synth n _ t (lift_preserves_coverage E synth S t h)

end TDLean.ARC.Fredholm
