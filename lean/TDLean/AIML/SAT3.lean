/-
  TDLean.AIML.SAT3 -- 3-CNF formulas evaluated over Bool assignments, and the "3SAT Computer"
  of `ai-ml/SAT3Computer.v`, whose axiom set is inconsistent twice over.

  ORACLE: ai-ml/SAT3Computer.v

  WHAT THE ROCQ FILE DOES. It defines literals, 3-clauses, `eval_clause`, `satisfies` and
  `Invariant ns := {a | satisfies a ns}` (all honest, ported below), then postulates a
  "3SAT Computer" through 4 `Parameter`s (`DataDomain`, `store_map`, `TargetSubstrate`,
  `derive_map`) and 11 `Axiom`s. `locate` is `constructive_indefinite_description` (the
  axiom of choice), and every complexity claim is a literal: `exists steps, steps = 1`,
  `total_complexity n d := d + 1` with `Axiom d_bounded : forall d : nat, d <= 7`. No
  machine model and no running time occurs anywhere, so "NP-complete problems in O(1)"
  (`NP_complete_in_constant_time`) states nothing about time.

  FINDINGS.
  * `SAT3Computer.v:277 Axiom d_bounded : forall d : nat, d <= 7` is false (`d = 8`), so
    the file's axiom set proves `False` (`d_bounded_false`); `complexity_is_constant` rests
    on it.
  * `SAT3Computer.v:166 Axiom locate_deterministic` (a unique invariant for every
    satisfiable node set) is false already at `ns = []`
    (`locate_deterministic_false`).
  * The two `Admitted` feedback lemmas (`:524 feedback_converges`, `:537
    d_zero_permanent`) are false (`feedback_converges_false`,
    `d_zero_permanent_false`); true versions: convergence in `dist + 1` steps
    (`feedback_converges_succ`) and permanence after one step (`d_zero_permanent_step`).
  * ABSENT IN COQ: satisfiability of a 3-CNF only depends on its variables below
    `bound ns`, so it is decidable by a finite search (`satisfiable_iff_fin`,
    `instDecidableSatisfiable`); no algorithm that reads a bounded prefix of the clause
    list decides it (`no_bounded_prefix_decides`); and the honest form of the file's
    complexity claim, "3-SAT is decidable by a polynomial-time Turing machine" under a
    binary encoding, is stated as `SAT3PolyTimeConjecture : Prop` -- never asserted (by
    Cook--Levin it is equivalent to P = NP; that equivalence is not formalised here).
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bits
import Mathlib.Computability.TuringMachine.Computable
import TDLean.Core.ListDecideFun

namespace TDLean.AIML.SAT3

/-! ## 3-CNF formulas and their evaluation -/

/-- A literal: variable `n` or its negation (`SAT3Computer.v:76`). -/
inductive Literal where
  | pos (n : ℕ)
  | neg (n : ℕ)
  deriving DecidableEq, Repr

/-- A clause of exactly three literals (`SAT3Computer.v:81`). -/
structure Clause3 where
  lit1 : Literal
  lit2 : Literal
  lit3 : Literal
  deriving DecidableEq, Repr

/-- A 3-CNF formula ("node set"). -/
abbrev NodeSet := List Clause3

/-- Boolean assignments of the variables. -/
abbrev Assignment := ℕ → Bool

/-- Value of a literal. -/
def evalLit (a : Assignment) : Literal → Bool
  | .pos n => a n
  | .neg n => !a n

/-- Value of a clause (`orb l1 (orb l2 l3)`). -/
def evalClause (a : Assignment) (c : Clause3) : Bool :=
  evalLit a c.lit1 || (evalLit a c.lit2 || evalLit a c.lit3)

/-- `a` satisfies every clause of `ns`. -/
def Satisfies (a : Assignment) (ns : NodeSet) : Prop := ∀ c ∈ ns, evalClause a c = true

/-- Some assignment satisfies `ns`. -/
def Satisfiable (ns : NodeSet) : Prop := ∃ a, Satisfies a ns

/-- The "invariant" of `ns`: a satisfying assignment (`SAT3Computer.v:112`). -/
def Invariant (ns : NodeSet) : Type := {a : Assignment // Satisfies a ns}

/-- Boolean evaluation of a whole formula. -/
def evalCNF (a : Assignment) (ns : NodeSet) : Bool := ns.all (evalClause a)

theorem satisfies_iff_evalCNF (a : Assignment) (ns : NodeSet) :
    Satisfies a ns ↔ evalCNF a ns = true := by
  simp [Satisfies, evalCNF, List.all_eq_true]

/-- The unit clause `l ∨ l ∨ l`. -/
def unit (l : Literal) : Clause3 := ⟨l, l, l⟩

theorem satisfies_nil (a : Assignment) : Satisfies a [] := by simp [Satisfies]

theorem satisfiable_nil : Satisfiable [] := ⟨fun _ => true, satisfies_nil _⟩

/-- `x` and `¬x` as unit clauses cannot both hold. -/
theorem not_satisfiable_of_units {ns : NodeSet} (x : ℕ) (hp : unit (.pos x) ∈ ns)
    (hn : unit (.neg x) ∈ ns) : ¬ Satisfiable ns := by
  rintro ⟨a, h⟩
  have h1 := h _ hp
  have h2 := h _ hn
  cases hx : a x <;> simp [evalClause, evalLit, unit, hx] at h1 h2

/-! ## Satisfiability is decidable (absent in Coq) -/

/-- Variable of a literal. -/
def Literal.var : Literal → ℕ
  | .pos n => n
  | .neg n => n

/-- Largest variable of a clause. -/
def Clause3.maxVar (c : Clause3) : ℕ := max c.lit1.var (max c.lit2.var c.lit3.var)

/-- One more than the largest variable occurring in `ns`. -/
def bound : NodeSet → ℕ
  | [] => 0
  | c :: cs => max (c.maxVar + 1) (bound cs)

theorem evalLit_congr {a b : Assignment} (l : Literal) (h : a l.var = b l.var) :
    evalLit a l = evalLit b l := by
  cases l <;> simp_all [evalLit, Literal.var]

theorem evalClause_congr {a b : Assignment} (c : Clause3)
    (h : ∀ n, n < c.maxVar + 1 → a n = b n) : evalClause a c = evalClause b c := by
  unfold evalClause Clause3.maxVar at *
  rw [evalLit_congr c.lit1 (h _ (by omega)), evalLit_congr c.lit2 (h _ (by omega)),
    evalLit_congr c.lit3 (h _ (by omega))]

theorem maxVar_lt_bound {c : Clause3} {ns : NodeSet} (hc : c ∈ ns) : c.maxVar + 1 ≤ bound ns := by
  induction ns with
  | nil => exact absurd hc List.not_mem_nil
  | cons d ds ih =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact Nat.le_max_left _ _
    · have := ih hc; simp only [bound]; omega

/-- Extend an assignment of the first `N` variables by `false`. -/
def extend {N : ℕ} (v : Fin N → Bool) : Assignment := fun n => if h : n < N then v ⟨n, h⟩ else false

/-- **Satisfiability only depends on the variables below `bound ns`.** -/
theorem satisfiable_iff_fin (ns : NodeSet) :
    Satisfiable ns ↔ ∃ v : Fin (bound ns) → Bool, evalCNF (extend v) ns = true := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun i => a i, (satisfies_iff_evalCNF _ _).1 fun c hc => ?_⟩
    rw [evalClause_congr (b := a) c fun n hn => by
      have := maxVar_lt_bound hc
      show extend (fun i : Fin (bound ns) => a i) n = a n
      unfold extend; rw [dif_pos (show n < bound ns by omega)]]
    exact ha c hc
  · rintro ⟨v, hv⟩
    exact ⟨extend v, (satisfies_iff_evalCNF _ _).2 hv⟩

/-- **3-SAT is decidable** (by search over `2 ^ bound ns` assignments). -/
instance instDecidableSatisfiable : DecidablePred Satisfiable := fun ns =>
  -- the assignments `Fin (bound ns) → Bool` are enumerated by `TDLean.Core.ListDecideFun`
  -- (mathlib's `Pi.instFintype` uses choice)
  @decidable_of_iff _ _ (satisfiable_iff_fin ns).symm (TDLean.Core.ListDecide.decExists _)

/-- **No bounded prefix decides satisfiability**: for every `k` there is a formula whose
  first `k` clauses are satisfiable while the formula is not. So a procedure that inspects
  a constant number of clauses (the file's "O(1) LOCATE") cannot decide 3-SAT.
  ORACLE: ai-ml/SAT3Computer.v : NP_complete_in_constant_time, complexity_is_constant,
  complexity_independent_of_n -/
theorem no_bounded_prefix_decides (k : ℕ) :
    ∃ ns : NodeSet, Satisfiable (ns.take k) ∧ ¬ Satisfiable ns := by
  refine ⟨List.replicate k (unit (.pos 0)) ++ [unit (.pos 0), unit (.neg 0)], ?_, ?_⟩
  · refine ⟨fun _ => true, fun c hc => ?_⟩
    simp only [List.take_left', List.length_replicate, List.mem_replicate] at hc
    rw [hc.2]; rfl
  · exact not_satisfiable_of_units 0 (by simp) (by simp)

/-! ## The honest complexity statement (absent in Coq) -/

/-- Self-delimiting binary code of a natural number: each bit `b` becomes `[true, b]`,
  and `[false]` ends the number. -/
def encodeNat (n : ℕ) : List Bool := (n.bits.flatMap fun b => [true, b]) ++ [false]

/-- Code of a literal: a sign bit, then the variable. -/
def encodeLit : Literal → List Bool
  | .pos n => true :: encodeNat n
  | .neg n => false :: encodeNat n

/-- Code of a clause. -/
def encodeClause (c : Clause3) : List Bool :=
  encodeLit c.lit1 ++ encodeLit c.lit2 ++ encodeLit c.lit3

/-- Code of a 3-CNF formula (input length is linear in the total size of the formula). -/
def encodeCNF (ns : NodeSet) : List Bool := ns.flatMap encodeClause

/-- The 3-SAT decision function. -/
def satDecide (ns : NodeSet) : Bool := decide (Satisfiable ns)

/-- **3-SAT ∈ P (an open problem, never asserted).** Some Turing machine (Mathlib's TM2
  model) decides satisfiability of 3-CNF formulas, given in the binary code `encodeCNF`,
  within a polynomial number of steps. This is the honest content of the file's
  "complexity O(1)" / "NP-complete in constant time" claims; by Cook--Levin it is
  equivalent to P = NP.
  ORACLE: ai-ml/SAT3Computer.v : NP_complete_in_constant_time, d_bounded,
  complexity_is_constant -/
def SAT3PolyTimeConjecture : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime encodeCNF (fun b : Bool => [b]) satDecide)

/-! ## The axioms of `SAT3Computer.v` -/

/-- **`d_bounded` is false**: it asserts `∀ d : ℕ, d ≤ 7`.
  ORACLE: ai-ml/SAT3Computer.v : d_bounded, complexity_is_constant -/
theorem d_bounded_false : ¬ ∀ d : ℕ, d ≤ 7 := fun h => absurd (h 8) (by decide)

/-- **`locate_deterministic` is false**: the empty node set has more than one invariant.
  ORACLE: ai-ml/SAT3Computer.v : locate_deterministic -/
theorem locate_deterministic_false :
    ¬ ∀ ns : NodeSet, Satisfiable ns → ∃! _ : Invariant ns, True := by
  intro h
  obtain ⟨I, -, hI⟩ := h [] satisfiable_nil
  have h1 := hI ⟨fun _ => true, satisfies_nil _⟩ trivial
  have h2 := hI ⟨fun _ => false, satisfies_nil _⟩ trivial
  have := congrArg (fun J : Invariant [] => J.1 0) (h1.trans h2.symm)
  simp at this

/-- `locate` of the file: a satisfying assignment picked by choice. -/
noncomputable def locate (ns : NodeSet) (H : Satisfiable ns) : Invariant ns :=
  ⟨H.choose, H.choose_spec⟩

/-- The remaining `SAT3Computer.v` axioms that have content hold outright:
  `invariant_exists`, and the literal "step counts" of `locate_one_step`,
  `derive_one_transformation`, `von_neumann_is_d_positive`. `store_preserves_structure` is
  `congrArg`; `derive_correct` is `⟨_, rfl⟩`.
  ORACLE: ai-ml/SAT3Computer.v : invariant_exists, locate_one_step,
  derive_one_transformation, von_neumann_is_d_positive, store_preserves_structure,
  derive_correct, sat3_deterministic -/
theorem trivial_axioms_hold :
    (∀ ns : NodeSet, Satisfiable ns → ∃ _ : Invariant ns, True) ∧
    (∃ steps : ℕ, steps = 1) ∧ (∃ s : ℕ, s > 1) ∧
    (∀ {D N : Type} (f : D → N) (d₁ d₂ : D), d₁ = d₂ → f d₁ = f d₂) :=
  ⟨fun _ ⟨a, ha⟩ => ⟨⟨a, ha⟩, trivial⟩, ⟨1, rfl⟩, ⟨2, by decide⟩, fun f _ _ h => congrArg f h⟩

/-! ## The feedback loop (`SAT3Computer.v`, Section 9) -/

/-- State of the feedback system (`SAT3Computer.v:491`). -/
structure FeedbackState where
  currentNs : NodeSet
  currentDist : ℕ
  isConverged : Bool

/-- One feedback step (`SAT3Computer.v:498`). -/
def feedbackStep (s : FeedbackState) : FeedbackState :=
  ⟨s.currentNs, if s.currentDist = 0 then 0 else s.currentDist - 1, s.currentDist == 0⟩

/-- ORACLE: ai-ml/SAT3Computer.v : feedback_monotone -/
theorem feedback_monotone (s : FeedbackState) :
    (feedbackStep s).currentDist ≤ s.currentDist := by
  show (if s.currentDist = 0 then 0 else s.currentDist - 1) ≤ s.currentDist
  split <;> omega

theorem feedbackStep_dist (s : FeedbackState) :
    (feedbackStep s).currentDist = s.currentDist - 1 := by
  show (if s.currentDist = 0 then 0 else s.currentDist - 1) = s.currentDist - 1
  split <;> omega

theorem feedbackStep_iter_dist (n : ℕ) (s : FeedbackState) :
    (feedbackStep^[n] s).currentDist = s.currentDist - n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, feedbackStep_dist]; omega

/-- **`feedback_converges` (Admitted) is false**: at distance `0` with the flag unset,
  `n ≤ 0` leaves only the starting state.
  ORACLE: ai-ml/SAT3Computer.v : feedback_converges -/
theorem feedback_converges_false :
    ¬ ∀ s : FeedbackState, ∃ n, n ≤ s.currentDist ∧ (feedbackStep^[n] s).isConverged = true := by
  intro h
  obtain ⟨n, hn, hc⟩ := h ⟨[], 0, false⟩
  obtain rfl : n = 0 := by simpa using hn
  simp at hc

/-- **True version**: the flag is set after `dist + 1` steps.
  ORACLE: ai-ml/SAT3Computer.v : feedback_converges -/
theorem feedback_converges_succ (s : FeedbackState) :
    ∃ n, n ≤ s.currentDist + 1 ∧ (feedbackStep^[n] s).isConverged = true := by
  refine ⟨s.currentDist + 1, Nat.le_refl _, ?_⟩
  rw [Function.iterate_succ_apply']
  show ((feedbackStep^[s.currentDist] s).currentDist == 0) = true
  rw [feedbackStep_iter_dist, Nat.sub_self]; rfl

/-- **`d_zero_permanent` (Admitted) is false**: the flag is a free field, so
  `⟨ns, 5, true⟩` is "converged" but its successor is not.
  ORACLE: ai-ml/SAT3Computer.v : d_zero_permanent -/
theorem d_zero_permanent_false :
    ¬ ∀ s : FeedbackState, s.isConverged = true → (feedbackStep s).isConverged = true := by
  intro h
  have := h ⟨[], 5, true⟩ rfl
  simp [feedbackStep] at this

/-- **True version**: once a *step* sets the flag, every later step keeps it.
  ORACLE: ai-ml/SAT3Computer.v : d_zero_permanent -/
theorem d_zero_permanent_step (s : FeedbackState) (h : (feedbackStep s).isConverged = true) :
    (feedbackStep (feedbackStep s)).isConverged = true := by
  simp only [feedbackStep, beq_iff_eq] at h ⊢
  simp [h]

end TDLean.AIML.SAT3
