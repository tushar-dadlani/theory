/-
  TDLean.ARC.ConstructiveReword -- constructive counterparts (step 2 of
  `docs/constructive/README.md`) of the ARC results whose *statement* is classical:
  * `ARC.Fredholm`: `taskEqb_iff`, `removeTask_length`, `mem_removeTask`,
    `transition_decreases_remaining`, `index_changes_by_one`, `partition_preserved`,
    `process_terminates`, `process_own_remaining` (all stated through the classical
    `taskEqb := decide (t₁ = t₂)` on tasks, which contain functions `ℕ × ℕ → ℕ`), and
    `classifier_exists` (a classifier must decide `Covers`, an `∃` over rules);
  * `ARC.CoqCover4.FR`: `taskEqb_refl`, `invComm_always`, `processTasks_sub` (same `taskEqb`);
  * `ARC.Grammar`: `nonterminal_count`, `axis_counts` (`Fintype.card` / `Finset.univ` over a
    derived `Fintype`).

  Method for the task-queue rows (dec-hyp): the whole queue machinery is rebuilt over an
  assumed `[DecidableEq Fredholm.Task]` (`taskEqbD`, `removeTaskD`, `applyTransitionD`,
  `processTasksD`), and every statement is reproved without choice. At the classical instance
  these are the original definitions (`removeTask_eq_D`, …, by `rfl`). The hypothesis is not
  free: a Boolean equality test on tasks decides whether a function `ℕ → Bool` is
  identically `false`, i.e. it implies WLPO (`taskEqb_implies_wlpo`).

  `classifier_exists` is replaced by `classifier_of_finder` (principle-hyp: a rule finder
  that returns a covering rule or certifies that none exists). The grammar counts use
  explicit duplicate-free lists (explicit-data).
-/
import TDLean.ARC.Fredholm
import TDLean.ARC.CoqCover4
import TDLean.ARC.Grammar
import TDLean.Core.ConstructiveRewordEnum

set_option linter.unusedDecidableInType false

namespace TDLean.ARC.ConstructiveReword

open TDLean.ARC.Fredholm

/-! ## The task queue over a decidable equality on tasks -/

section Queue

variable [DecidableEq Fredholm.Task]

/-- `taskEqb` from an assumed decidable equality on tasks. -/
def taskEqbD (t₁ t₂ : Fredholm.Task) : Bool := decide (t₁ = t₂)

/-- Counterpart of `Fredholm.taskEqb_iff` (dec-hyp). -/
theorem taskEqbD_iff (t₁ t₂ : Fredholm.Task) : taskEqbD t₁ t₂ = true ↔ t₁ = t₂ :=
  decide_eq_true_iff

/-- Counterpart of `CoqCover4.FR.taskEqb_refl` (dec-hyp). -/
theorem taskEqbD_refl (t : Fredholm.Task) : taskEqbD t t = true := (taskEqbD_iff t t).2 rfl

/-- `removeTask` over `taskEqbD`. -/
def removeTaskD (t : Fredholm.Task) (ts : List Fredholm.Task) : List Fredholm.Task :=
  ts.filter (fun t' => !taskEqbD t t')

/-- Counterpart of `Fredholm.removeTask_length` (dec-hyp). -/
theorem removeTaskD_length {t : Fredholm.Task} {ts : List Fredholm.Task} (h : t ∈ ts) :
    (removeTaskD t ts).length < ts.length := by
  unfold removeTaskD
  apply List.length_filter_lt_length_iff_exists.2
  refine ⟨t, h, fun hc => ?_⟩
  rw [taskEqbD_refl] at hc
  exact Bool.noConfusion hc

/-- Counterpart of `Fredholm.mem_removeTask` (dec-hyp). -/
theorem mem_removeTaskD {t t' : Fredholm.Task} {ts : List Fredholm.Task} :
    t' ∈ removeTaskD t ts ↔ t' ∈ ts ∧ t' ≠ t := by
  unfold removeTaskD
  rw [List.mem_filter]
  refine and_congr_right fun _ => ?_
  unfold taskEqbD
  cases hd : decide (t = t') with
  | false => exact iff_of_true rfl fun e => of_decide_eq_false hd e.symm
  | true =>
    exact iff_of_false (fun e => absurd e (by decide)) fun hne => hne (of_decide_eq_true hd).symm

/-- `applyTransition` over `removeTaskD`. -/
def applyTransitionD (S : SystemState) (t : Fredholm.Task) : TransitionCase → SystemState
  | .comm _ => ⟨S.Acomm, S.Anc, S.fred, S.openGoals, t :: S.solved, removeTaskD t S.remaining⟩
  | .nc _ => ⟨S.Acomm, S.Anc, ⟨S.fred.kerComm, S.fred.kerNC - 1, S.fred.kerPrim, S.fred.coker - 1⟩,
      S.openGoals, t :: S.solved, removeTaskD t S.remaining⟩
  | .newComm P => ⟨P :: S.Acomm, S.Anc,
      ⟨S.fred.kerComm - 1, S.fred.kerNC, S.fred.kerPrim, S.fred.coker - 1⟩,
      S.openGoals, t :: S.solved, removeTaskD t S.remaining⟩
  | .og o => ⟨S.Acomm, S.Anc, ⟨S.fred.kerComm, S.fred.kerNC, S.fred.kerPrim + 1, S.fred.coker⟩,
      o :: S.openGoals, S.solved, removeTaskD t S.remaining⟩

theorem applyTransitionD_remaining (S : SystemState) (t : Fredholm.Task) (tc : TransitionCase) :
    (applyTransitionD S t tc).remaining = removeTaskD t S.remaining := by
  cases tc <;> rfl

/-- Counterpart of `Fredholm.transition_decreases_remaining` (dec-hyp). -/
theorem transition_decreases_remainingD (S : SystemState) (t : Fredholm.Task) (tc : TransitionCase)
    (h : t ∈ S.remaining) : (applyTransitionD S t tc).remaining.length < S.remaining.length := by
  rw [applyTransitionD_remaining]; exact removeTaskD_length h

/-- Counterpart of `Fredholm.index_changes_by_one` (dec-hyp; and `|x| ≤ 1` written as
  `-1 ≤ x ∧ x ≤ 1`, since mathlib's `|·|` on `ℤ` already uses choice in the statement). -/
theorem index_changes_by_oneD (S : SystemState) (t : Fredholm.Task) (tc : TransitionCase) :
    -1 ≤ (applyTransitionD S t tc).fred.index - S.fred.index ∧
      (applyTransitionD S t tc).fred.index - S.fred.index ≤ 1 := by
  cases tc <;> simp only [applyTransitionD, FState.index] <;> constructor <;> omega

/-- Counterpart of `Fredholm.partition_preserved` (dec-hyp). -/
theorem partition_preservedD (S : SystemState) (t : Fredholm.Task) (tc : TransitionCase)
    (h : ∀ t', ¬ (t' ∈ S.solved ∧ t' ∈ S.remaining)) :
    ∀ t', ¬ (t' ∈ (applyTransitionD S t tc).solved ∧
      t' ∈ (applyTransitionD S t tc).remaining) := by
  intro t' ⟨hs, hr⟩
  rw [applyTransitionD_remaining, mem_removeTaskD] at hr
  cases tc <;> simp only [applyTransitionD, List.mem_cons] at hs <;>
    first
    | exact h t' ⟨hs, hr.1⟩
    | (rcases hs with rfl | hs; exact hr.2 rfl; exact h t' ⟨hs, hr.1⟩)

/-- `processTasks` over `applyTransitionD`. -/
def processTasksD (cl : SystemState → Fredholm.Task → TransitionCase) :
    List Fredholm.Task → SystemState → SystemState
  | [], S => S
  | t :: rest, S => processTasksD cl rest (applyTransitionD S t (cl S t))

/-- What is left after processing `ts`: the old queue minus `ts` (dec-hyp). -/
theorem mem_processTasksD (cl : SystemState → Fredholm.Task → TransitionCase) :
    ∀ (ts : List Fredholm.Task) (S : SystemState) (t' : Fredholm.Task),
      t' ∈ (processTasksD cl ts S).remaining ↔ t' ∈ S.remaining ∧ t' ∉ ts
  | [], S, t' => ⟨fun h => ⟨h, List.not_mem_nil⟩, fun h => h.1⟩
  | t :: rest, S, t' => by
    rw [processTasksD, mem_processTasksD cl rest, applyTransitionD_remaining, mem_removeTaskD]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun hm => (List.mem_cons.1 hm).elim h2 h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun e => h2 (List.mem_cons.2 (Or.inl e))⟩,
        fun hm => h2 (List.mem_cons.2 (Or.inr hm))⟩

/-- Counterpart of `Fredholm.process_terminates` (dec-hyp). -/
theorem process_terminatesD (cl : SystemState → Fredholm.Task → TransitionCase) (S : SystemState) :
    (processTasksD cl S.remaining S).remaining = [] := by
  cases h : (processTasksD cl S.remaining S).remaining with
  | nil => rfl
  | cons a l =>
    have ha : a ∈ (processTasksD cl S.remaining S).remaining := by
      rw [h]; exact List.mem_cons.2 (Or.inl rfl)
    have := (mem_processTasksD cl S.remaining S a).1 ha
    exact absurd this.1 this.2

/-- Counterpart of `Fredholm.process_own_remaining` (dec-hyp). -/
theorem process_own_remainingD (cl : SystemState → Fredholm.Task → TransitionCase) (S : SystemState)
    (t : Fredholm.Task) (h : t ∈ (processTasksD cl S.remaining S).remaining) :
    t ∈ S.remaining ∧ t ∉ S.remaining :=
  (mem_processTasksD cl S.remaining S t).1 h

/-- Counterpart of `CoqCover4.FR.processTasks_sub` (dec-hyp). -/
theorem processTasks_subD (cl : SystemState → Fredholm.Task → TransitionCase) :
    ∀ (ts : List Fredholm.Task) (S : SystemState),
      (∀ t', t' ∈ (processTasksD cl ts S).remaining → t' ∈ S.remaining) ∧
      (processTasksD cl ts S).remaining.length ≤ S.remaining.length
  | ts, S => ⟨fun t' h => ((mem_processTasksD cl ts S t').1 h).1, len ts S⟩
where
  len : ∀ (ts : List Fredholm.Task) (S : SystemState),
      (processTasksD cl ts S).remaining.length ≤ S.remaining.length
    | [], _ => Nat.le_refl _
    | t :: rest, S => by
      rw [processTasksD]
      refine Nat.le_trans (len rest _) ?_
      rw [applyTransitionD_remaining]
      exact List.length_filter_le _ _

open TDLean.ARC.CoqCover4.FR (InvComm) in
/-- Counterpart of `CoqCover4.FR.invComm_always` (dec-hyp). -/
theorem invComm_alwaysD (E : Engine) (S : SystemState) (t : Fredholm.Task) (tc : TransitionCase) :
    InvComm E S ∧ InvComm E (applyTransitionD S t tc) :=
  ⟨fun P1 P2 _ _ g c => and_commutes E P1 P2 g c, fun P1 P2 _ _ g c => and_commutes E P1 P2 g c⟩

end Queue

/-! ## Agreement with the originals at the classical instance (these use choice) -/

open Classical in
/-- `taskEqb` is `taskEqbD` at the classical decidable equality. -/
theorem taskEqb_eq_D : taskEqb = taskEqbD := rfl

open Classical in
theorem removeTask_eq_D : removeTask = removeTaskD := rfl

open Classical in
theorem applyTransition_eq_D : applyTransition = applyTransitionD := rfl

open Classical in
theorem processTasks_eq_D (cl : SystemState → Fredholm.Task → TransitionCase) :
    ∀ ts S, processTasks cl ts S = processTasksD cl ts S
  | [], _ => rfl
  | t :: rest, S => by
    rw [processTasks, processTasksD, applyTransition_eq_D]
    exact processTasks_eq_D cl rest _

open Classical in
/-- The counterpart implies the original (`process_terminates`), with choice. -/
theorem process_terminates_of_D (cl : SystemState → Fredholm.Task → TransitionCase)
    (S : SystemState) : (processTasks cl S.remaining S).remaining = [] := by
  rw [processTasks_eq_D]; exact process_terminatesD cl S

open Classical in
/-- The counterpart implies the original (`index_changes_by_one`), with choice. -/
theorem index_changes_by_one_of_D (S : SystemState) (t : Fredholm.Task) (tc : TransitionCase) :
    |(applyTransition S t tc).fred.index - S.fred.index| ≤ 1 := by
  rw [applyTransition_eq_D]
  obtain ⟨h1, h2⟩ := index_changes_by_oneD S t tc
  exact abs_le'.2 ⟨h2, by omega⟩

/-! ## The hypothesis `DecidableEq Task` implies WLPO -/

/-- The weak limited principle of omniscience. -/
def WLPO : Prop := ∀ f : ℕ → Bool, (∀ n, f n = false) ∨ ¬ ∀ n, f n = false

/-- **The hypothesis is necessary** (and not free): a Boolean equality test on tasks satisfying
  `taskEqb_iff` gives WLPO, by comparing the grid `c ↦ (if f c.1 then 1 else 0)` with `0`. -/
theorem taskEqb_implies_wlpo (teq : Fredholm.Task → Fredholm.Task → Bool)
    (h : ∀ t₁ t₂, teq t₁ t₂ = true ↔ t₁ = t₂) : WLPO := by
  intro f
  let a : Fredholm.Task := ([], fun c => cond (f c.1) 1 0)
  let b : Fredholm.Task := ([], fun _ => 0)
  have hall : (∀ n, f n = false) ↔ a = b := by
    constructor
    · intro hf
      refine Prod.ext rfl (funext fun c => ?_)
      change cond (f c.1) 1 0 = 0
      rw [hf c.1]; rfl
    · intro e n
      have := congrFun (congrArg Prod.snd e) (n, 0)
      change cond (f n) 1 0 = 0 at this
      cases hf : f n with
      | false => rfl
      | true => rw [hf] at this; exact Nat.noConfusion this
  cases ht : teq a b with
  | true => exact Or.inl (hall.2 ((h a b).1 ht))
  | false => exact Or.inr fun hf => Bool.noConfusion (ht.symm.trans ((h a b).2 (hall.1 hf)))

/-! ## `classifier_exists` -/

/-- The classifier built from a rule finder: a covering rule, or `og` when there is none. -/
def classifyOf (find : List Predicate → Fredholm.Task → Option Rule) (S : SystemState)
    (t : Fredholm.Task) : TransitionCase :=
  match find S.A t with
  | some R => .comm R
  | none => .og ⟨.primitive, t⟩

/-- Counterpart of `Fredholm.classifier_exists` (principle-hyp: a rule finder that returns a
  covering rule or certifies that no rule covers). -/
theorem classifier_of_finder (E : Engine) (find : List Predicate → Fredholm.Task → Option Rule)
    (hsound : ∀ A t R, find A t = some R → E.ruleFrom A R ∧ SolvesTask E R t)
    (hnone : ∀ A t, find A t = none → ¬ Covers E A t) : Nonempty (Classifier E) := by
  refine ⟨⟨classifyOf find, ?_, ?_, ?_, ?_⟩⟩
  · intro S t R hc
    unfold classifyOf at hc
    cases h : find S.A t with
    | none => rw [h] at hc; cases hc
    | some R' => rw [h] at hc; cases hc; exact hsound _ _ _ h
  · intro S t R hc
    unfold classifyOf at hc
    cases h : find S.A t <;> rw [h] at hc <;> cases hc
  · intro S t P hc
    unfold classifyOf at hc
    cases h : find S.A t <;> rw [h] at hc <;> cases hc
  · intro S t o hc
    unfold classifyOf at hc
    cases h : find S.A t with
    | none => rw [h] at hc; cases hc; exact ⟨hnone _ _ h, rfl⟩
    | some R' => rw [h] at hc; cases hc

/-! ## `Grammar.nonterminal_count`, `Grammar.axis_counts` -/

section Grammar

open TDLean.ARC.Grammar

/-- Counterpart of `Grammar.nonterminal_count` (explicit-data). -/
theorem nonterminal_count_list :
    ∃ l : List NonTerminal, l.Nodup ∧ (∀ n, n ∈ l) ∧ l.length = 7 :=
  ⟨NonTerminal.enumList, by decide, fun n => by cases n <;> decide, rfl⟩

/-- The counterpart implies the original (with choice, through `Fintype.card`). -/
theorem nonterminal_count_of_list : Fintype.card NonTerminal = 7 :=
  TDLean.Core.ConstructiveRewordEnum.card_of_list nonterminal_count_list

/-- Counterpart of `Grammar.axis_counts` (explicit-data). -/
theorem axis_counts_lists :
    (∃ l : List NonTerminal, l.Nodup ∧ (∀ n, n ∈ l ↔ ntAxis n = 0) ∧ l.length = 2) ∧
    (∃ l : List NonTerminal, l.Nodup ∧ (∀ n, n ∈ l ↔ ntAxis n = 1) ∧ l.length = 2) ∧
    (∃ l : List NonTerminal, l.Nodup ∧ (∀ n, n ∈ l ↔ ntAxis n = 2) ∧ l.length = 3) :=
  ⟨⟨[.grid, .row], by decide, fun n => by cases n <;> decide, rfl⟩,
    ⟨[.start, .task], by decide, fun n => by cases n <;> decide, rfl⟩,
    ⟨[.component, .object, .transform], by decide, fun n => by cases n <;> decide, rfl⟩⟩

/-- The counterpart implies the original (with choice, through `Finset`). -/
theorem axis_counts_of_lists :
    (Finset.univ.filter (fun n => ntAxis n = 0)).card = 2 ∧
      (Finset.univ.filter (fun n => ntAxis n = 1)).card = 2 ∧
      (Finset.univ.filter (fun n => ntAxis n = 2)).card = 3 :=
  ⟨TDLean.Core.ConstructiveRewordEnum.filter_card_of_list _ axis_counts_lists.1,
    TDLean.Core.ConstructiveRewordEnum.filter_card_of_list _ axis_counts_lists.2.1,
    TDLean.Core.ConstructiveRewordEnum.filter_card_of_list _ axis_counts_lists.2.2⟩

end Grammar

end TDLean.ARC.ConstructiveReword
