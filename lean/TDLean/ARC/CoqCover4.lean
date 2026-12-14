/-
  TDLean.ARC.CoqCover4 -- the unnamed results of the `arc-agi/` side files `fredholm_arc.v`,
  `aimo3_symbol_geometry.v`, `aimo3_roundtrip.v`, `ARC_AGI_GHS.v`, `arc_6period.v`,
  `ArcSphereProjection.v`, `OrderTrick.v` (phase 2 of the Coq -> Lean migration).

  Honest summary.
  * `fredholm_arc.v`: the invariant/termination bookkeeping is restated over
    `TDLean.ARC.Fredholm`. Three of its theorems rest on the axiom `synthesize_sound`, which
    `Fredholm.synthesize_sound_inconsistent` refutes; here the three statements themselves
    are refuted, for every engine and every synthesis map (`godel_step_covers_sentences_false`,
    `godel_sequence_lossless_false`, `simultaneous_discovery_false`): a state whose only open
    goal is a task with one input and two outputs satisfies every hypothesis, and no
    predicate set covers that task. The termination theorems `process_tasks_terminates` and
    `process_all_terminates` are `∃ S', f S = S'` (vacuous).
  * `aimo3_*`: two-element boolean algebra and parity of `Nat.even`/`Nat.odd`, ported with
    Rocq's recursive `even`.
  * `ARC_AGI_GHS.v`: four of five results are `True`, `∃ R, True`, or a comparison of the
    literals `38/100 < 1`; the fifth is that two constructors differ.
  * `ArcSphereProjection.v`: the master theorem is the literal count table plus the sign
    table `{0, ±1}` of `TDLean.ARC.Sphere`.
-/
import TDLean.ARC.Fredholm
import TDLean.ARC.Period6
import TDLean.ARC.Sphere
import TDLean.ARC.Landscape
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.ARC.CoqCover4

/-! ## `fredholm_arc.v` -/
namespace FR

open TDLean.ARC.Fredholm

/-- ORACLE: arc-agi/fredholm_arc.v : task_eqb_refl -/
theorem taskEqb_refl (t : Task) : taskEqb t t = true := (taskEqb_iff t t).2 rfl

/-- ORACLE: arc-agi/fredholm_arc.v : filter_length_le incl_app_l synth_in_map -/
theorem list_facts {A B : Type} (f : A → Bool) (l l' : List A) (g : A → B) :
    (l.filter f).length ≤ l.length ∧ (∀ x ∈ l, x ∈ l ++ l') ∧ (∀ x ∈ l, g x ∈ l.map g) :=
  ⟨List.length_filter_le _ _, fun _ h => List.mem_append_left _ h,
    fun _ h => List.mem_map_of_mem h⟩

/-- Rocq's `inv_commutativity` (INV1). -/
def InvComm (E : Engine) (S : SystemState) : Prop :=
  ∀ P1 P2, P1 ∈ S.Acomm → P2 ∈ S.Acomm →
    ∀ g c, E.evalPred (.pAnd P1 P2) g c = E.evalPred (.pAnd P2 P1) g c

/-- ORACLE: arc-agi/fredholm_arc.v : inv_comm_trivial inv_comm_preserved -/
theorem invComm_always (E : Engine) (S : SystemState) (t : Task) (tc : TransitionCase) :
    InvComm E S ∧ InvComm E (applyTransition S t tc) :=
  ⟨fun P1 P2 _ _ g c => and_commutes E P1 P2 g c, fun P1 P2 _ _ g c => and_commutes E P1 P2 g c⟩

/-- ORACLE: arc-agi/fredholm_arc.v : process_tasks_remaining_sub process_tasks_length_le -/
theorem processTasks_sub (cl : SystemState → Task → TransitionCase) (ts : List Task)
    (S : SystemState) :
    (∀ t', t' ∈ (processTasks cl ts S).remaining → t' ∈ S.remaining) ∧
    (processTasks cl ts S).remaining.length ≤ S.remaining.length := by
  classical
  rw [processTasks_remaining]
  exact ⟨fun t' h => (List.mem_filter.1 h).1, List.length_filter_le _ _⟩

/-- Rocq's `inv_ker_counts_goals` (INV2), `fredholm_floor`, `inv_solved_covered` (INV4). -/
def InvKer (S : SystemState) : Prop := S.fred.kerPrim = (S.openGoals.filter OpenGoal.isPrimitive).length
def floor (S : SystemState) : ℕ := S.godelSentences.length
def InvSolved (E : Engine) (S : SystemState) : Prop := ∀ t ∈ S.solved, Covers E S.A t

/-- ORACLE: arc-agi/fredholm_arc.v : floor_equals_ker completeness -/
theorem floor_completeness (E : Engine) (S : SystemState) :
    (InvKer S → floor S = S.fred.kerPrim) ∧ (InvSolved E S → ∀ t ∈ S.solved, Covers E S.A t) :=
  ⟨fun h => h.symm, fun h => h⟩

/-- Rocq's `EndoSpace t := {R | solves_task R t}` and `expresses`. -/
def EndoSpace (E : Engine) (t : Task) : Type := { R : Rule // SolvesTask E R t }
def Expresses (E : Engine) (A : List Predicate) (t : Task) (e : EndoSpace E t) : Prop :=
  E.ruleFrom A e.1

/-- ORACLE: arc-agi/fredholm_arc.v : covers_iff_expresses -/
theorem covers_iff_expresses (E : Engine) (A : List Predicate) (t : Task) :
    Covers E A t ↔ ∃ e : EndoSpace E t, Expresses E A t e :=
  ⟨fun ⟨R, hR, hs⟩ => ⟨⟨R, hs⟩, hR⟩, fun ⟨⟨R, hs⟩, hR⟩ => ⟨R, hR, hs⟩⟩

/-- The one-open-goal state on the unsolvable task. -/
def badState : SystemState := ⟨[], [], ⟨0, 0, 1, 0⟩, [⟨.primitive, badTask⟩], [], []⟩

theorem bad_mem : (⟨.primitive, badTask⟩ : OpenGoal) ∈ badState.godelSentences := by
  simp [SystemState.godelSentences, badState, OpenGoal.isPrimitive]

/-- **False** (Rocq proves it from the inconsistent axiom `synthesize_sound`).
  ORACLE: arc-agi/fredholm_arc.v : godel_step_covers_sentences -/
theorem godel_step_covers_sentences_false (E : Engine) (synth : OpenGoal → Predicate) :
    ¬ ∀ (S : SystemState) (og : OpenGoal), og ∈ S.godelSentences →
      Covers E (liftSystem synth S).A og.task :=
  fun h => badTask_uncovered E _ (h badState _ bad_mem)

/-- **False**: part 2 fails at `n = 1` (part 1 is `Fredholm.godel_sequence_covers`).
  ORACLE: arc-agi/fredholm_arc.v : godel_sequence_lossless -/
theorem godel_sequence_lossless_false (E : Engine) (synth : OpenGoal → Predicate) :
    ¬ ∀ (S : SystemState) (n : ℕ),
      (∀ t, Covers E S.A t → Covers E (iterateLift synth S n).A t) ∧
      (1 ≤ n → ∀ og ∈ S.godelSentences, Covers E (iterateLift synth S n).A og.task) :=
  fun h => badTask_uncovered E _ ((h badState 1).2 (le_refl 1) _ bad_mem)

/-- **False**: `badState` is a fixed point (no remaining tasks) satisfying INV2, and part (2)
  fails there; part (1) is `floor_completeness`.
  ORACLE: arc-agi/fredholm_arc.v : simultaneous_discovery -/
theorem simultaneous_discovery_false (E : Engine) (synth : OpenGoal → Predicate)
    (cl : SystemState → Task → TransitionCase) :
    ¬ ∀ S : SystemState, IsFixedPoint cl S → InvKer S →
      floor S = S.fred.kerPrim ∧
      (∀ og ∈ S.godelSentences, Covers E (liftSystem synth S).A og.task) ∧ True :=
  fun h => badTask_uncovered E _ ((h badState (Or.inl rfl) rfl).2.1 _ bad_mem)

end FR

/-! ## `aimo3_symbol_geometry.v`, `aimo3_roundtrip.v` -/
namespace AI

inductive Sym | S0 | S1
  deriving DecidableEq

def symOr : Sym → Sym → Sym
  | .S0, .S0 => .S0
  | _, _ => .S1

def symAnd : Sym → Sym → Sym
  | .S1, .S1 => .S1
  | _, _ => .S0

/-- ORACLE: arc-agi/aimo3_symbol_geometry.v : and_identity or_identity -/
theorem sym_identities : (∀ a, symAnd .S1 a = a) ∧ (∀ a, symOr .S0 a = a) :=
  ⟨fun a => by cases a <;> rfl, fun a => by cases a <;> rfl⟩

/-- Rocq's recursive `Nat.even`; `Nat.odd n := negb (Nat.even n)`. -/
def evenb : ℕ → Bool
  | 0 => true
  | 1 => false
  | n + 2 => evenb n

def oddb (n : ℕ) : Bool := !evenb n

theorem evenb_eq : ∀ n, evenb n = (n % 2 == 0)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [evenb, evenb_eq n, Nat.add_mod_right]

/-- ORACLE: arc-agi/aimo3_symbol_geometry.v : halfstep_xor_integer even_iff_mod0 odd_bool_mod same_halfstep_mod -/
theorem parity_facts (n p a : ℕ) :
    oddb n = !evenb n ∧ (evenb n = true ↔ n % 2 = 0) ∧
    (if oddb n then n % 2 = 1 else n % 2 = 0) ∧
    ((oddb p == oddb a) = true ↔ p % 2 = a % 2) := by
  refine ⟨rfl, by rw [evenb_eq]; exact beq_iff_eq, ?_, ?_⟩
  · unfold oddb; rw [evenb_eq]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide
  · unfold oddb; rw [evenb_eq, evenb_eq]
    rcases Nat.mod_two_eq_zero_or_one p with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one a with h' | h' <;> rw [h, h'] <;> decide

/-- ORACLE: arc-agi/aimo3_roundtrip.v : parity_sub_helper even_sub_parity -/
theorem sub_parity (x y : ℕ) (h : y ≤ x) :
    (y % 2 + x % 2) % 2 = (x - y) % 2 ∧ (evenb (x - y) = true ↔ y % 2 = x % 2) := by
  refine ⟨by omega, ?_⟩
  rw [evenb_eq]
  simp only [beq_iff_eq]
  constructor
  · intro h1; omega
  · intro h1; omega

end AI

/-! ## `ARC_AGI_GHS.v` -/
namespace GHS

inductive ARCZone | cause | effect | observer
  deriving DecidableEq

def patternMatchZone : ARCZone := .effect
def invariantLocateZone : ARCZone := .observer

/-- Two distinct constructors.
  ORACLE: arc-agi/ARC_AGI_GHS.v : arc_zones_orthogonal -/
theorem arc_zones_orthogonal : patternMatchZone ≠ invariantLocateZone := by decide

end GHS

/-! ## `arc_6period.v` -/
namespace P6

open TDLean.ARC.Period6

/-- ORACLE: arc-agi/arc_6period.v : filter_map_In all_entries_spec make_entry_color make_entry_role -/
theorem entry_facts {A B : Type} (f : A → Option B) (l : List A) (b : B) (cc : Color → ℕ)
    (c : Color) (e : ColorEntry) :
    (b ∈ l.filterMap f ↔ ∃ a, a ∈ l ∧ f a = some b) ∧
    (e ∈ allEntries cc ↔ ∃ c, c ∈ allColors ∧ makeEntry cc c = some e) ∧
    (makeEntry cc c = some e → e.color = c) ∧
    (makeEntry cc c = some e → assignRole c (cc c) = some e.role) := by
  refine ⟨List.mem_filterMap, List.mem_filterMap, fun h => ?_, fun h => ?_⟩ <;>
  · simp only [makeEntry, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    first | rfl | exact hr

end P6

/-! ## `ArcSphereProjection.v` -/
namespace SP

open TDLean.ARC.Sphere

/-- ORACLE: arc-agi/ArcSphereProjection.v : sphere_or_plane -/
theorem sphere_or_plane (c : Cell) : c.color = 0 ∨ c.color ≠ 0 :=
  if h : c.color = 0 then Or.inl h else Or.inr h

/-- The master theorem: the literal table (846 pairs, 124 solved, each row solved ≤ count)
  and the sign table of `phase_op`.
  ORACLE: arc-agi/ArcSphereProjection.v : ARC_IS_SPHERE_PROJECTION -/
theorem arc_is_sphere_projection :
    [238, 176, 139, 79, 59, 52, 45, 37, 16, 5].sum = 846 ∧
    (List.zipWith (fun a b => decide (a ≤ b)) [23, 16, 15, 28, 7, 3, 10, 9, 12, 1]
      [238, 176, 139, 79, 59, 52, 45, 37, 16, 5]).all id = true ∧
    phaseOp .N .N = .I ∧ (∀ p, antipodal (antipodal p) = p) ∧ (∀ p, phaseOp .F p = .F) ∧
    (∀ c : Cell, c.color ≠ 0 → phaseOp (cellPhase c) (cellPhase c) = .I) ∧
    (∀ p, phaseOp p p = .I ∨ phaseOp p p = .F) := by
  refine ⟨by decide, by decide, rfl, antipodal_facts.1, by decide, fun c => (self_compose c).1,
    by decide⟩

end SP

/-! ## `OrderTrick.v` -/
namespace OT

open TDLean.ARC.Landscape

/-- ORACLE: arc-agi/OrderTrick.v : absorbed_stays_domain -/
theorem absorbed_stays_domain (F : FormalSystem) (p q : ℕ) (h : (absorb F p).domain q) :
    F.domain q ∨ q = p := h

/-- ORACLE: arc-agi/OrderTrick.v : depth_nonzero_has_prereq -/
theorem depth_nonzero_has_prereq (n t : ℕ) (F : FormalSystem) (h : TaskDepth (n + 1) t F) :
    ∃ p, F.kernel p ∧ p ≠ t ∧ TaskDepth n t (absorb F p) := by
  cases h with
  | step _ _ p _ hp hne hd => exact ⟨p, hp, hne, hd⟩

end OT

end TDLean.ARC.CoqCover4
