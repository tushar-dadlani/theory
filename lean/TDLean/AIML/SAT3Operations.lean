/-
  TDLean.AIML.SAT3Operations -- the READ / TRANSFORM / COMPOSE operations on 3-CNF formulas
  of `ai-ml/SAT3Operations.v`: the genuine clause-set algebra is confirmed, three axioms are
  inconsistent, and all six `Admitted` lemmas are false.

  ORACLE: ai-ml/SAT3Operations.v

  WHAT THE ROCQ FILE DOES. It reuses the 3-CNF types of `SAT3Computer.v` (here: `SAT3`),
  postulates `Axiom locate_invariant : forall ns, Satisfiable ns -> Invariant ns` (a choice
  function) with properties, defines clause operations (add, remove, substitute, resolve,
  intersect, union, a "Merkle root"), and an "English interface" over 5 `Parameter`s.
  13 Axiom/Parameter, 6 Admitted.

  FINDINGS.
  * `:94 Axiom locate_is_minimum` is inconsistent with *any* choice function
    `locate_invariant` (`locate_is_minimum_inconsistent`): `x0 ∨ x1 ∨ x1` has two satisfying
    assignments that are true on disjoint sets of variables.
  * `:168 Axiom detect_cause_zone_linear` says unsatisfiable ↔ some clause is false under
    every assignment; no 3-clause is (`hasEmptyClause_never`) while `x0 ∧ ¬x0` is
    unsatisfiable (`detect_cause_zone_linear_false`).
  * `:193 Axiom merkle_root_injective` is false: the hash forgets polarity
    (`merkle_root_injective_false`).
  * All six `Admitted` are false: `boundary_exists` (at `[]`), `forced_literal_in_invariant`
    (for any choice function), `resolution_sound` and `resolution_reduces` (the file's
    `resolvent` drops a literal / keeps the pivot), `union_satisfiable` (`union_ns` matches
    clauses up to polarity), `cause_zone_detection_correct` (`¬x0` is flagged).
    True versions: every clause of a satisfiable set is "at the boundary"
    (`at_boundary_of_mem`), a forced literal makes the set satisfiable
    (`forced_literal_satisfiable`), resolution on clauses as literal lists
    (`resolution_sound_general`), union from the left operand (`union_satisfiable_left`).
  * `:495 Axiom cook_reduction` is provable with the identity reduction (`cook_reduction`):
    it says nothing about NP. `store_english` only builds all-positive clauses, so every
    "English" node set is satisfiable (`store_english_satisfiable`) and the unsatisfiable
    branch of `english_interface_correct` is vacuous.
-/
import TDLean.AIML.SAT3

namespace TDLean.AIML.SAT3Operations

open TDLean.AIML.SAT3

/-- A choice function `ns ↦ Invariant ns`, the type of `Axiom locate_invariant`. -/
abbrev Locator := ∀ ns : NodeSet, Satisfiable ns → Invariant ns

/-- `locate_invariant` is definable (by choice): the axiom itself is harmless.
  ORACLE: ai-ml/SAT3Operations.v : locate_invariant, locate_idempotent -/
noncomputable def locateInvariant : Locator := fun _ H => ⟨H.choose, H.choose_spec⟩

/-! ## Inconsistent axioms -/

/-- **`locate_is_minimum` is inconsistent with every choice function.**
  ORACLE: ai-ml/SAT3Operations.v : locate_is_minimum, locate_invariant -/
theorem locate_is_minimum_inconsistent (loc : Locator) :
    ¬ ∀ ns (H : Satisfiable ns) (a : Assignment), Satisfies a ns →
        ∀ n, (loc ns H).1 n = true → a n = true := by
  intro h
  let ns : NodeSet := [⟨.pos 0, .pos 1, .pos 1⟩]
  have H : Satisfiable ns := ⟨fun _ => true, by simp [ns, Satisfies, evalClause, evalLit]⟩
  have hI := (loc ns H).2 _ (List.mem_singleton_self _)
  simp only [evalClause, evalLit, Bool.or_self, Bool.or_eq_true] at hI
  rcases hI with h0 | h1
  · have := h ns H (fun n => n == 1) (by simp [ns, Satisfies, evalClause, evalLit]) 0 h0
    simp at this
  · have := h ns H (fun n => n == 0) (by simp [ns, Satisfies, evalClause, evalLit]) 1 h1
    simp at this

/-- A clause false under every assignment (`SAT3Operations.v:149`). -/
def HasEmptyClause (ns : NodeSet) : Prop := ∃ c ∈ ns, ∀ a : Assignment, evalClause a c = false

/-- No 3-clause is unsatisfiable: make its first literal true. -/
theorem hasEmptyClause_never (ns : NodeSet) : ¬ HasEmptyClause ns := by
  rintro ⟨c, -, hc⟩
  rcases c with ⟨l, l2, l3⟩
  cases l with
  | pos n => simpa [evalClause, evalLit] using hc (fun _ => true)
  | neg n => simpa [evalClause, evalLit] using hc (fun _ => false)

/-- `x0 ∧ ¬x0` (as unit 3-clauses) is unsatisfiable. -/
theorem unsat_pos_neg : ¬ Satisfiable [unit (.pos 0), unit (.neg 0)] :=
  not_satisfiable_of_units 0 (by simp) (by simp)

/-- **`detect_cause_zone_linear` is false** (it would make every node set satisfiable).
  ORACLE: ai-ml/SAT3Operations.v : detect_cause_zone_linear -/
theorem detect_cause_zone_linear_false :
    ¬ ∀ ns : NodeSet, ∃ steps : ℕ, steps = ns.length ∧ (¬ Satisfiable ns ↔ HasEmptyClause ns) := by
  intro h
  obtain ⟨-, -, hiff⟩ := h [unit (.pos 0), unit (.neg 0)]
  exact hasEmptyClause_never _ (hiff.1 unsat_pos_neg)

/-- The file's clause hash (`SAT3Operations.v:183`). -/
def clauseHash (c : Clause3) : ℕ := c.lit1.var + c.lit2.var * 31 + c.lit3.var * 961

/-- The file's "Merkle root" (`SAT3Operations.v:186`). -/
def merkleRoot : NodeSet → ℕ
  | [] => 0
  | c :: cs => clauseHash c + merkleRoot cs * 1000003

/-- **`merkle_root_injective` is false**: `x0` and `¬x0` hash alike.
  ORACLE: ai-ml/SAT3Operations.v : merkle_root_injective -/
theorem merkle_root_injective_false :
    ¬ ∀ ns₁ ns₂ : NodeSet, merkleRoot ns₁ = merkleRoot ns₂ → ns₁ = ns₂ := by
  intro h
  have := h [unit (.pos 0)] [unit (.neg 0)] rfl
  simp [unit] at this

/-! ## READ -/

/-- `c` is at the boundary of `ns` (`SAT3Operations.v:126`). -/
def AtBoundary (ns : NodeSet) (c : Clause3) : Prop :=
  ∀ a₁ a₂ : Assignment, Satisfies a₁ ns → Satisfies a₂ ns → evalClause a₁ c = evalClause a₂ c

/-- **`boundary_exists` (Admitted) is false** at the empty node set.
  ORACLE: ai-ml/SAT3Operations.v : boundary_exists -/
theorem boundary_exists_false :
    ¬ ∀ ns : NodeSet, Satisfiable ns → ∃ c ∈ ns, AtBoundary ns c := by
  intro h
  obtain ⟨c, hc, -⟩ := h [] satisfiable_nil
  simp at hc

/-- **True version**: every clause of `ns` is at its boundary (all satisfying assignments make
  it true), so for satisfiable `ns` a boundary clause exists iff `ns ≠ []`.
  ORACLE: ai-ml/SAT3Operations.v : boundary_exists -/
theorem at_boundary_of_mem {ns : NodeSet} {c : Clause3} (hc : c ∈ ns) : AtBoundary ns c :=
  fun _ _ h₁ h₂ => (h₁ c hc).trans (h₂ c hc).symm

/-- ORACLE: ai-ml/SAT3Operations.v : unsatisfiable_is_cause_zone -/
theorem unsatisfiable_is_cause_zone (ns : NodeSet) (h : ¬ Satisfiable ns) :
    ¬ ∃ _ : Invariant ns, True :=
  fun ⟨I, _⟩ => h ⟨I.1, I.2⟩

/-! ## TRANSFORM -/

/-- ORACLE: ai-ml/SAT3Operations.v : add_clause_monotone -/
theorem add_clause_monotone (ns : NodeSet) (c : Clause3) (a : Assignment)
    (h : Satisfies a (c :: ns)) : Satisfies a ns :=
  fun d hd => h d (List.mem_cons_of_mem _ hd)

/-- ORACLE: ai-ml/SAT3Operations.v : add_clause_preserves_invariant -/
theorem add_clause_preserves_invariant (loc : Locator) (ns : NodeSet) (c : Clause3)
    (H : Satisfiable ns) (hc : evalClause (loc ns H).1 c = true) : Satisfiable (c :: ns) := by
  refine ⟨(loc ns H).1, fun d hd => ?_⟩
  rcases List.mem_cons.1 hd with rfl | hd
  · exact hc
  · exact (loc ns H).2 d hd

/-- The file's `remove_clause`: drop the first clause with the same three variables
  (polarity ignored). -/
def removeClause : NodeSet → Clause3 → NodeSet
  | [], _ => []
  | c' :: cs, c =>
    if c.lit1.var = c'.lit1.var ∧ c.lit2.var = c'.lit2.var ∧ c.lit3.var = c'.lit3.var then cs
    else c' :: removeClause cs c

theorem removeClause_subset (ns : NodeSet) (c : Clause3) : ∀ d ∈ removeClause ns c, d ∈ ns := by
  induction ns with
  | nil => simp [removeClause]
  | cons c' cs ih =>
    intro d hd
    unfold removeClause at hd
    split at hd
    · exact List.mem_cons_of_mem _ hd
    · rcases List.mem_cons.1 hd with rfl | hd
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih d hd)

/-- ORACLE: ai-ml/SAT3Operations.v : remove_clause_monotone -/
theorem remove_clause_monotone (ns : NodeSet) (c : Clause3) (a : Assignment)
    (h : Satisfies a ns) : Satisfies a (removeClause ns c) :=
  fun d hd => h d (removeClause_subset ns c d hd)

/-- ORACLE: ai-ml/SAT3Operations.v : add_remove_identity -/
theorem add_remove_identity (ns : NodeSet) (c : Clause3) : removeClause (c :: ns) c = ns := by
  simp [removeClause]

/-- Rename variable `n` to `m` in a literal. -/
def substLit (n m : ℕ) : Literal → Literal
  | .pos k => if k = n then .pos m else .pos k
  | .neg k => if k = n then .neg m else .neg k

/-- Rename variable `n` to `m` in a formula. -/
def substitute (n m : ℕ) (ns : NodeSet) : NodeSet :=
  ns.map fun c => ⟨substLit n m c.lit1, substLit n m c.lit2, substLit n m c.lit3⟩

theorem evalLit_substLit (n m : ℕ) (a : Assignment) (l : Literal) :
    evalLit a (substLit n m l) = evalLit (fun k => if k = n then a m else a k) l := by
  cases l with
  | pos k => by_cases hk : k = n <;> simp [substLit, evalLit, hk]
  | neg k => by_cases hk : k = n <;> simp [substLit, evalLit, hk]

/-- **Substitution is a homomorphism**: `a ⊨ ns[n := m]` iff `a[n ↦ a m] ⊨ ns`.
  ORACLE: ai-ml/SAT3Operations.v : substitute_homomorphism, subst_literal_eval,
  subst_clause_eval -/
theorem substitute_homomorphism (ns : NodeSet) (n m : ℕ) (a : Assignment) :
    Satisfies a (substitute n m ns) ↔ Satisfies (fun k => if k = n then a m else a k) ns := by
  simp [Satisfies, substitute, evalClause, evalLit_substLit]

/-- A literal occurring in every clause (`SAT3Operations.v:334`). -/
def ForcedLiteral (ns : NodeSet) (l : Literal) : Prop :=
  ∀ c ∈ ns, c.lit1 = l ∨ c.lit2 = l ∨ c.lit3 = l

/-- **`forced_literal_in_invariant` (Admitted) is false for every choice function**: at
  `ns = []` every literal is forced, including the one false under the chosen assignment.
  ORACLE: ai-ml/SAT3Operations.v : forced_literal_in_invariant -/
theorem forced_literal_in_invariant_false (loc : Locator) :
    ¬ ∀ ns (l : Literal) (H : Satisfiable ns), ForcedLiteral ns l →
        evalLit (loc ns H).1 l = true := by
  intro h
  have := h [] (if (loc [] satisfiable_nil).1 0 then .neg 0 else .pos 0) satisfiable_nil
    (by simp [ForcedLiteral])
  cases h0 : (loc [] satisfiable_nil).1 0 <;> simp_all [evalLit]

/-- **True version**: a forced literal makes the formula satisfiable.
  ORACLE: ai-ml/SAT3Operations.v : forced_literal_in_invariant -/
theorem forced_literal_satisfiable (ns : NodeSet) (l : Literal) (h : ForcedLiteral ns l) :
    Satisfiable ns := by
  let a : Assignment := match l with
    | .pos _ => fun _ => true
    | .neg _ => fun _ => false
  have hl : evalLit a l = true := by cases l <;> rfl
  refine ⟨a, fun c hc => ?_⟩
  rcases h c hc with e | e | e <;> simp [evalClause, e, hl]

/-! ## Resolution -/

def matchesPos : Literal → Bool
  | .pos _ => true
  | .neg _ => false

def matchesNeg : Literal → Bool
  | .neg _ => true
  | .pos _ => false

def firstNonN (c : Clause3) (n : ℕ) : Literal :=
  if c.lit1.var ≠ n then c.lit1 else if c.lit2.var ≠ n then c.lit2 else c.lit3

def secondNonN (c : Clause3) (n : ℕ) : Literal :=
  if c.lit1.var ≠ n ∧ c.lit2.var ≠ n then c.lit2
  else if c.lit2.var ≠ n ∧ c.lit3.var ≠ n then c.lit3 else c.lit1

/-- The file's `resolvent` (`SAT3Operations.v:377`). -/
def resolvent (c₁ c₂ : Clause3) (n : ℕ) : Option Clause3 :=
  let hasPos := (c₁.lit1.var == n && matchesPos c₁.lit1) || (c₁.lit2.var == n && matchesPos c₁.lit2)
    || (c₁.lit3.var == n && matchesPos c₁.lit3)
  let hasNeg := (c₂.lit1.var == n && matchesNeg c₂.lit1) || (c₂.lit2.var == n && matchesNeg c₂.lit2)
    || (c₂.lit3.var == n && matchesNeg c₂.lit3)
  if hasPos && hasNeg then some ⟨firstNonN c₁ n, firstNonN c₂ n, secondNonN c₁ n⟩ else none

/-- **`resolution_sound` (Admitted) is false**: the resolvent of `x0 ∨ x1 ∨ x2` and
  `¬x0 ∨ x3 ∨ x4` is `x1 ∨ x3 ∨ x2` (it drops `x4`); `x0 = x4 = true`, others false,
  satisfies both parents but not the resolvent.
  ORACLE: ai-ml/SAT3Operations.v : resolution_sound -/
theorem resolution_sound_false :
    ¬ ∀ (c₁ c₂ : Clause3) (n : ℕ) (r : Clause3), resolvent c₁ c₂ n = some r →
        ∀ a : Assignment, evalClause a c₁ = true → evalClause a c₂ = true →
          evalClause a r = true := by
  intro h
  have := h ⟨.pos 0, .pos 1, .pos 2⟩ ⟨.neg 0, .pos 3, .pos 4⟩ 0 ⟨.pos 1, .pos 3, .pos 2⟩ (by decide)
    (fun k => k == 0 || k == 4) (by decide) (by decide)
  exact absurd this (by decide)

/-- **`resolution_reduces` (Admitted) is false**: resolving `x0 ∨ x0 ∨ x0` with
  `¬x0 ∨ ¬x0 ∨ ¬x0` on `x0` keeps `x0`.
  ORACLE: ai-ml/SAT3Operations.v : resolution_reduces -/
theorem resolution_reduces_false :
    ¬ ∀ (c₁ c₂ : Clause3) (n : ℕ) (r : Clause3), resolvent c₁ c₂ n = some r →
        r.lit1.var ≠ n ∧ r.lit2.var ≠ n ∧ r.lit3.var ≠ n := by
  intro h
  exact (h (unit (.pos 0)) (unit (.neg 0)) 0 ⟨.pos 0, .neg 0, .pos 0⟩ (by decide)).1 rfl

/-- **True resolution rule** (clauses as literal lists): from `l ∨ C₁` and `¬l ∨ C₂` infer
  `C₁ ∨ C₂`.
  ORACLE: ai-ml/SAT3Operations.v : resolution_sound -/
theorem resolution_sound_general (a : Assignment) (n : ℕ) (C₁ C₂ : List Literal)
    (h₁ : ((.pos n :: C₁).any (evalLit a)) = true) (h₂ : ((.neg n :: C₂).any (evalLit a)) = true) :
    (C₁ ++ C₂).any (evalLit a) = true := by
  simp only [List.any_cons, List.any_append, Bool.or_eq_true, evalLit] at *
  cases hn : a n <;> simp_all

/-! ## COMPOSE -/

/-- ORACLE: ai-ml/SAT3Operations.v : intersect_satisfiable, intersect_invariant -/
theorem satisfies_append (a : Assignment) (ns₁ ns₂ : NodeSet) :
    Satisfies a (ns₁ ++ ns₂) ↔ Satisfies a ns₁ ∧ Satisfies a ns₂ := by
  simp only [Satisfies, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

/-- ORACLE: ai-ml/SAT3Operations.v : intersect_commutative, intersect_associative -/
theorem intersect_comm_assoc (a : Assignment) (ns₁ ns₂ ns₃ : NodeSet) :
    (Satisfies a (ns₁ ++ ns₂) ↔ Satisfies a (ns₂ ++ ns₁)) ∧
    (Satisfies a ((ns₁ ++ ns₂) ++ ns₃) ↔ Satisfies a (ns₁ ++ (ns₂ ++ ns₃))) := by
  simp only [satisfies_append]
  exact ⟨And.comm, and_assoc⟩

/-- The file's clause equality test: same three variables, polarity ignored. -/
def clauseEqb (x y : Clause3) : Bool :=
  x.lit1.var == y.lit1.var && x.lit2.var == y.lit2.var && x.lit3.var == y.lit3.var

/-- The file's `union_ns`: clauses of `ns₁` matching (up to polarity) a clause of `ns₂`. -/
def unionNs (ns₁ ns₂ : NodeSet) : NodeSet := ns₁.filter fun c => ns₂.any (clauseEqb c)

/-- **`union_satisfiable` (Admitted) is false**: `ns₂ = [x0]` is satisfiable but
  `union_ns [x0, ¬x0] [x0] = [x0, ¬x0]`.
  ORACLE: ai-ml/SAT3Operations.v : union_satisfiable -/
theorem union_satisfiable_false :
    ¬ ∀ ns₁ ns₂ : NodeSet, Satisfiable ns₁ ∨ Satisfiable ns₂ → Satisfiable (unionNs ns₁ ns₂) := by
  intro h
  have := h [unit (.pos 0), unit (.neg 0)] [unit (.pos 0)]
    (.inr ⟨fun _ => true, by simp [Satisfies, unit, evalClause, evalLit]⟩)
  exact unsat_pos_neg (by simpa [unionNs, clauseEqb, unit, Literal.var] using this)

/-- **True version**: `union_ns ns₁ ns₂ ⊆ ns₁`, so it is satisfiable when `ns₁` is.
  ORACLE: ai-ml/SAT3Operations.v : union_satisfiable -/
theorem union_satisfiable_left (ns₁ ns₂ : NodeSet) (h : Satisfiable ns₁) :
    Satisfiable (unionNs ns₁ ns₂) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun c hc => ha c (List.mem_filter.1 hc).1⟩

/-- `Reduction ns_A ns_B` (`SAT3Operations.v:490`). -/
def Reduction (nsA nsB : NodeSet) : Type :=
  {φ : Assignment → Assignment // ∀ a, Satisfies a nsB → Satisfies (φ a) nsA}

/-- **`cook_reduction` is provable** with the identity map: as stated it carries no
  information about NP.
  ORACLE: ai-ml/SAT3Operations.v : cook_reduction -/
theorem cook_reduction (ns : NodeSet) :
    ∃ (ns3 : NodeSet) (_ : Reduction ns ns3), Satisfiable ns ↔ Satisfiable ns3 :=
  ⟨ns, ⟨id, fun _ h => h⟩, Iff.rfl⟩

/-- Feedback state of `SAT3Operations.v:503`. -/
structure FS where
  nodeset : NodeSet
  dist : ℕ
  step : ℕ

def fsStep (s : FS) : FS := ⟨s.nodeset, s.dist - 1, s.step + 1⟩

theorem fsStep_iter_dist (n : ℕ) (s : FS) : (fsStep^[n] s).dist = s.dist - n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; simp [fsStep]; omega

/-- ORACLE: ai-ml/SAT3Operations.v : feedback_converges, feedback_monotone, fs_dist_step,
  fs_dist_iter -/
theorem feedback_converges (s : FS) : ∃ n, n ≤ s.dist ∧ (fsStep^[n] s).dist = 0 :=
  ⟨s.dist, le_rfl, by rw [fsStep_iter_dist]; omega⟩

/-! ## The English interface -/

/-- `triple_to_clause`: an all-positive clause. -/
def tripleToClause (t : ℕ × ℕ × ℕ) : Clause3 := ⟨.pos t.1, .pos t.2.1, .pos t.2.2⟩

/-- **Every "English" node set is satisfiable**, whatever `english_to_triples` is: the
  clauses are all positive. So `store_complete` is consistent but the "Cause zone" branch of
  `english_interface_correct` never fires.
  ORACLE: ai-ml/SAT3Operations.v : store_english, store_complete, english_interface_correct -/
theorem store_english_satisfiable {S : Type} (englishToTriples : S → List (ℕ × ℕ × ℕ)) (s : S) :
    Satisfiable ((englishToTriples s).map tripleToClause) :=
  ⟨fun _ => true, fun c hc => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hc
    rfl⟩

/-- The file's `detect_cause_zone_english` (`SAT3Operations.v:679`). -/
def detectCauseZone (ns : NodeSet) : Bool :=
  if ns.length = 0 then false else !(ns.any (evalClause fun _ => true))

/-- **`cause_zone_detection_correct` (Admitted) is false**: `¬x0` is flagged yet satisfiable.
  ORACLE: ai-ml/SAT3Operations.v : cause_zone_detection_correct -/
theorem cause_zone_detection_correct_false :
    ¬ ∀ ns : NodeSet, detectCauseZone ns = true → ¬ Satisfiable ns := by
  intro h
  exact h [unit (.neg 0)] (by decide)
    ⟨fun _ => false, by simp [Satisfies, unit, evalClause, evalLit]⟩

end TDLean.AIML.SAT3Operations
