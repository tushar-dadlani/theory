/-
  TDLean.Complexity.ThreeSAT -- the `ThreeSAT_*` clause model of `complexity-sat/`, its false
  "P = NP_construct" claim, and what is true instead.

  ORACLE: complexity-sat/ThreeSAT_InverseConstruction.v, complexity-sat/ThreeSAT_Polynomial.v,
          complexity-sat/ThreeSAT_Instances.v, complexity-sat/ThreeSAT_complete.v,
          complexity-sat/PvsNP_Sieve.v, complexity-sat/FanoBinary3SAT.v

  The three `ThreeSAT_*.v` files share one model, transliterated verbatim below: a literal is a
  variable index and a polarity, a clause is exactly three literals, an assignment is a
  `list bool`, and a literal on an index outside the list evaluates to `false`
  (`eval_lit`, `sat_clause`, `sat_formula`, `formula_score`).

  **The "P = NP_construct" claim is false.** `ThreeSAT_InverseConstruction.v` sets every variable
  to the polarity of its first occurrence (`construct_asgn`) and claims, through the Admitted
  `construct_satisfies_first_lit` (`:273`), that the result satisfies every formula whose
  variables are in range (`inverse_construction_theorem`, item 3 of `PvsNP_3SAT_construct_closed`).
  That would make every such formula satisfiable. The two-clause formula `x₀ ∧ ¬x₀`
  (`ThreeSAT_Instances.v : inst6_formula`) refutes it: the Admitted lemma, the theorem, and the
  file's proposed repair ("add conflict-free"), since `inst6` is conflict-free. With the
  Instances file's own `inst6_UNSAT` the Rocq context of `ThreeSAT_InverseConstruction.v` proves
  `False`. The construction is also incomplete on satisfiable input (`construct_incomplete`).
  True instead: the pure-literal rule (`construct_pure`).

  Also here: `ThreeSAT_Polynomial.v : formula_with_distinct_vars_is_sat` (Admitted) is false
  (the eight sign patterns on three variables), its `clause_satisfiable` rejects satisfiable
  clauses; `score_permutation_same` (Admitted) is false and true for `List.Perm`;
  `ThreeSAT_complete.v`'s Admitted XOR lemmas are false and true at equal length (the repaired
  versions in `PvsNP_Sieve.v`); the finite facts of `FanoBinary3SAT.v`.

  Nothing here is about P vs NP: these are facts about one procedure and a handful of formulas.
-/
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import TDLean.Core.ListDecideFun

namespace TDLean.Complexity.ThreeSAT

/-! ## The model (shared by the three `ThreeSAT_*.v` files) -/

/-- ORACLE: ThreeSAT_InverseConstruction.v : Literal
  (= ThreeSAT_Instances.v, ThreeSAT_Polynomial.v). -/
structure Literal where
  var : ℕ
  pol : Bool
  deriving DecidableEq, Repr

/-- ORACLE: ThreeSAT_InverseConstruction.v : Clause -- exactly three literals. -/
structure Clause where
  l1 : Literal
  l2 : Literal
  l3 : Literal
  deriving DecidableEq, Repr

/-- ORACLE: ThreeSAT_InverseConstruction.v : Assignment. -/
abbrev Assignment := List Bool

/-- ORACLE: ThreeSAT_InverseConstruction.v : eval_lit -- out-of-range literals are `false`. -/
def evalLit (a : Assignment) (l : Literal) : Bool :=
  match a[l.var]? with
  | none => false
  | some v => v == l.pol

/-- ORACLE: ThreeSAT_InverseConstruction.v : sat_clause. -/
def satClause (a : Assignment) (c : Clause) : Bool :=
  evalLit a c.l1 || evalLit a c.l2 || evalLit a c.l3

/-- ORACLE: ThreeSAT_InverseConstruction.v : sat_formula. -/
def satFormula (a : Assignment) (f : List Clause) : Bool := f.all (satClause a)

/-- ORACLE: ThreeSAT_InverseConstruction.v : formula_score -- number of satisfied clauses. -/
def formulaScore (a : Assignment) (f : List Clause) : ℕ := (f.filter (satClause a)).length

/-- ORACLE: ThreeSAT_InverseConstruction.v : lit_conflict. -/
def litConflict (l₁ l₂ : Literal) : Bool := l₁.var == l₂.var && l₁.pol == !l₂.pol

/-- ORACLE: ThreeSAT_InverseConstruction.v : clause_conflict_free -- no `x, ¬x` inside a clause. -/
def clauseConflictFree (c : Clause) : Bool :=
  !litConflict c.l1 c.l2 && !litConflict c.l1 c.l3 && !litConflict c.l2 c.l3

/-- ORACLE: ThreeSAT_InverseConstruction.v : formula_conflict_free. -/
def formulaConflictFree (f : List Clause) : Bool := f.all clauseConflictFree

/-- ORACLE: ThreeSAT_InverseConstruction.v : extract_polarity -- polarity of the first occurrence
  of variable `i`, default `true`. -/
def extractPolarity (i : ℕ) : List Clause → Bool
  | [] => true
  | c :: rest =>
    if i = c.l1.var then c.l1.pol
    else if i = c.l2.var then c.l2.pol
    else if i = c.l3.var then c.l3.pol
    else extractPolarity i rest

/-- ORACLE: ThreeSAT_InverseConstruction.v : construct_asgn. -/
def constructAsgn (n : ℕ) (f : List Clause) : Assignment :=
  (List.range n).map fun i => extractPolarity i f

def pos (v : ℕ) : Literal := ⟨v, true⟩
def neg (v : ℕ) : Literal := ⟨v, false⟩

/-! ## `inst6` and the refutation of "P = NP_construct" -/

/-- ORACLE: ThreeSAT_Instances.v : inst6_formula -- `x₀ ∧ ¬x₀`, as two 3-clauses. -/
def inst6 : List Clause := [⟨pos 0, pos 0, pos 0⟩, ⟨neg 0, neg 0, neg 0⟩]

/-- ORACLE: ThreeSAT_Instances.v : inst6_UNSAT -- **strengthened**: Rocq assumes
  `length asgn ≥ 1`; it is unsatisfiable under every assignment, the empty one included. -/
theorem inst6_UNSAT (a : Assignment) : satFormula a inst6 = false := by
  match a with
  | [] => rfl
  | b :: _ => cases b <;> rfl

/-- `inst6` is conflict-free: the hypothesis the Rocq repair comments propose does not help. -/
theorem inst6_conflictFree : formulaConflictFree inst6 = true := by decide

/-- ORACLE: ThreeSAT_InverseConstruction.v : construct_satisfies_first_lit -- Admitted there,
  and **false**: at `n = 1`, `f = inst6`, `c = ¬x₀ ∨ ¬x₀ ∨ ¬x₀`, the first occurrence of `x₀`
  is positive, so `construct_asgn` sets `x₀ = true` and the literal `¬x₀` is false. -/
theorem construct_satisfies_first_lit_false :
    ¬ ∀ (n : ℕ) (c : Clause) (f : List Clause), c.l1.var < n → c ∈ f →
      evalLit (constructAsgn n f) c.l1 = true :=
  fun h => absurd (h 1 ⟨neg 0, neg 0, neg 0⟩ inst6 (by decide) (by decide)) (by decide)

/-- ORACLE: ThreeSAT_InverseConstruction.v : inverse_construction_theorem,
  PvsNP_3SAT_construct_closed -- **false**: "every formula with its first-literal variables in
  range is satisfiable", refuted by `inst6` at `n = 1`. With `inst6_UNSAT` this derives
  `False` from the Rocq file's context. -/
theorem inverse_construction_false :
    ¬ ∀ (f : List Clause) (n : ℕ), (∀ c ∈ f, c.l1.var < n) →
      ∃ a : Assignment, a.length = n ∧ satFormula a f = true := by
  intro h
  obtain ⟨a, -, ha⟩ := h inst6 1 (by decide)
  rw [inst6_UNSAT] at ha
  exact Bool.false_ne_true ha

/-- The proposed repair, "conflict-free formulas are satisfiable", is false as well. -/
theorem conflictFree_sat_false :
    ¬ ∀ f : List Clause, formulaConflictFree f = true → ∃ a, satFormula a f = true :=
  fun h => by
    obtain ⟨a, ha⟩ := h inst6 inst6_conflictFree
    rw [inst6_UNSAT] at ha
    exact Bool.false_ne_true ha

/-- A satisfiable formula on which `construct_asgn` fails: `(¬x₀ ∨ ¬x₀ ∨ x₀) ∧ x₀`, satisfied by
  `x₀ = 1`, while the first occurrence of `x₀` is negative. -/
def incompleteWitness : List Clause := [⟨neg 0, neg 0, pos 0⟩, ⟨pos 0, pos 0, pos 0⟩]

/-- `construct_asgn` is not complete even on satisfiable input: `incompleteWitness` is satisfied
  by `x₀ = 1`, and `construct_asgn` sets `x₀ = 0`. (Brute force: at `n = 2`, construction fails
  on 2,104 of the satisfiable formulas with at most 3 clauses.) -/
theorem construct_incomplete :
    satFormula [true] incompleteWitness = true ∧
      satFormula (constructAsgn 1 incompleteWitness) incompleteWitness = false := by decide

/-! ## The true version: the pure-literal rule -/

/-- The three literals of a clause. -/
def lits (c : Clause) : List Literal := [c.l1, c.l2, c.l3]

/-- Every variable occurs in `f` with a single polarity. -/
def Pure (f : List Clause) : Prop :=
  ∀ c ∈ f, ∀ c' ∈ f, ∀ l ∈ lits c, ∀ l' ∈ lits c', l.var = l'.var → l.pol = l'.pol

theorem extractPolarity_eq (i : ℕ) (p : Bool) :
    ∀ f : List Clause, (∀ c ∈ f, ∀ l ∈ lits c, l.var = i → l.pol = p) →
      (∃ c ∈ f, ∃ l ∈ lits c, l.var = i) → extractPolarity i f = p
  | [], _, ⟨_, hc, _⟩ => absurd hc (List.not_mem_nil)
  | c :: rest, h, hocc => by
    have hc : ∀ l ∈ lits c, l.var = i → l.pol = p := h c List.mem_cons_self
    simp only [extractPolarity]
    by_cases h1 : i = c.l1.var
    · rw [if_pos h1]; exact hc _ (by simp [lits]) h1.symm
    rw [if_neg h1]
    by_cases h2 : i = c.l2.var
    · rw [if_pos h2]; exact hc _ (by simp [lits]) h2.symm
    rw [if_neg h2]
    by_cases h3 : i = c.l3.var
    · rw [if_pos h3]; exact hc _ (by simp [lits]) h3.symm
    rw [if_neg h3]
    refine extractPolarity_eq i p rest (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) ?_
    obtain ⟨c', hc', l, hl, hv⟩ := hocc
    rcases List.mem_cons.1 hc' with rfl | hr
    · simp only [lits, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact absurd hv.symm h1
      · exact absurd hv.symm h2
      · exact absurd hv.symm h3
    · exact ⟨c', hr, l, hl, hv⟩

theorem constructAsgn_getElem? {n i : ℕ} (f : List Clause) (hi : i < n) :
    (constructAsgn n f)[i]? = some (extractPolarity i f) := by
  simp [constructAsgn, List.getElem?_range hi]

/-- **The pure-literal rule** (the true core of `inverse_construction_theorem`): if every variable
  occurs in `f` with one polarity and every first literal is in range, `construct_asgn`
  satisfies `f`. Verified by brute force on all formulas of up to 3 clauses over 2 and 3
  variables before being proved. -/
theorem construct_pure {n : ℕ} {f : List Clause} (hp : Pure f) (hn : ∀ c ∈ f, c.l1.var < n) :
    satFormula (constructAsgn n f) f = true := by
  rw [satFormula, List.all_eq_true]
  intro c hc
  have hl1 : c.l1 ∈ lits c := List.mem_cons_self
  have hx : extractPolarity c.l1.var f = c.l1.pol :=
    extractPolarity_eq _ _ f (fun c' hc' l hl hv => hp c' hc' c hc l hl c.l1 hl1 hv)
      ⟨c, hc, c.l1, hl1, rfl⟩
  have he : evalLit (constructAsgn n f) c.l1 = true := by
    rw [evalLit, constructAsgn_getElem? f (hn c hc), hx]; exact beq_iff_eq.2 rfl
  rw [satClause, he]; rfl

/-! ## `score_permutation_same` -/

/-- ORACLE: ThreeSAT_InverseConstruction.v : score_permutation_same -- Admitted there, and
  **false**: `[A, A, B]` and `[A, B, B]` have the same members and length but scores `2` and `1`
  under `x₀ = 1`. -/
theorem score_permutation_same_false :
    ¬ ∀ (a : Assignment) (f₁ f₂ : List Clause), (∀ c, c ∈ f₁ ↔ c ∈ f₂) →
      f₁.length = f₂.length → formulaScore a f₁ = formulaScore a f₂ := by
  intro h
  let A : Clause := ⟨pos 0, pos 0, pos 0⟩
  let B : Clause := ⟨neg 0, neg 0, neg 0⟩
  have := h [true] [A, A, B] [A, B, B] (fun c => by simp) rfl
  exact absurd this (by decide)

/-- The true version: the score is invariant under permutation (multiset equality). -/
theorem score_perm (a : Assignment) {f₁ f₂ : List Clause} (h : f₁.Perm f₂) :
    formulaScore a f₁ = formulaScore a f₂ :=
  (h.filter _).length_eq

/-! ## `ThreeSAT_Polynomial.v` -/

/-- The eight clauses on `x₀, x₁, x₂` with every sign pattern. -/
def allSigns3 : List Clause :=
  [true, false].flatMap fun p => [true, false].flatMap fun q => [true, false].map fun r =>
    ⟨⟨0, p⟩, ⟨1, q⟩, ⟨2, r⟩⟩

/-- `allSigns3` is unsatisfiable under every assignment. -/
theorem allSigns3_unsat (a : Assignment) : satFormula a allSigns3 = false := by
  match a with
  | [] => rfl
  | [x] => cases x <;> rfl
  | [x, y] => cases x <;> cases y <;> rfl
  | x :: y :: z :: _ => cases x <;> cases y <;> cases z <;> rfl

/-- ORACLE: ThreeSAT_Polynomial.v : formula_with_distinct_vars_is_sat -- Admitted there, and
  **false**: every clause of `allSigns3` has three distinct variables `< 3`, yet no assignment
  satisfies it. (The Rocq repair comment gives a wrong reason.) -/
theorem formula_with_distinct_vars_is_sat_false :
    ¬ ∀ (f : List Clause) (n : ℕ),
      (∀ c ∈ f, c.l1.var ≠ c.l2.var ∧ c.l2.var ≠ c.l3.var ∧ c.l1.var ≠ c.l3.var) →
      (∀ c ∈ f, c.l1.var < n ∧ c.l2.var < n ∧ c.l3.var < n) →
      ∃ a : Assignment, a.length = n ∧ satFormula a f = true := by
  intro h
  obtain ⟨a, -, ha⟩ := h allSigns3 3 (by decide) (by decide)
  rw [allSigns3_unsat] at ha
  exact Bool.false_ne_true ha

/-- ORACLE: ThreeSAT_Polynomial.v : clause_satisfiable, verbatim. -/
def clauseSatisfiable (c : Clause) (_n : ℕ) : Bool :=
  !((c.l1.var == c.l2.var && c.l1.pol == !c.l2.pol && c.l2.var == c.l3.var &&
      c.l2.pol == !c.l3.pol) || false)

/-- ORACLE: ThreeSAT_Polynomial.v : clause_satisfiable -- **wrong**: it rejects `x₀ ∨ ¬x₀ ∨ x₀`,
  a tautology. -/
theorem clauseSatisfiable_wrong :
    clauseSatisfiable ⟨pos 0, neg 0, pos 0⟩ 1 = false ∧
      satClause [true] ⟨pos 0, neg 0, pos 0⟩ = true := by decide

/-- The true statement: every clause is satisfiable (set its first variable to its polarity). -/
theorem clause_sat (c : Clause) : ∃ a : Assignment, satClause a c = true := by
  refine ⟨List.replicate (c.l1.var + 1) c.l1.pol, ?_⟩
  have : evalLit (List.replicate (c.l1.var + 1) c.l1.pol) c.l1 = true := by
    rw [evalLit, List.getElem?_replicate, if_pos (Nat.lt_succ_self _)]; exact beq_iff_eq.2 rfl
  rw [satClause, this]; rfl

/-! ## `ThreeSAT_complete.v` / `PvsNP_Sieve.v`: the XOR residual -/

/-- ORACLE: ThreeSAT_complete.v : xor_bits (= PvsNP_Sieve.v : xor_bits), verbatim. -/
def xorBits : List Bool → List Bool → List Bool
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x ^^ y) :: xorBits xs ys

/-- ORACLE: ThreeSAT_complete.v : xor_self_inverse -- Admitted there, and **false**:
  `a = [], b = [true]` gives `[false]`. -/
theorem xor_self_inverse_false : ¬ ∀ a b : List Bool, xorBits (xorBits a b) b = a :=
  fun h => absurd (h [] [true]) (by decide)

/-- ORACLE: ThreeSAT_complete.v : residual_recovers_output -- Admitted there, and **false**:
  `inp = [true], outp = []`. -/
theorem residual_recovers_output_false :
    ¬ ∀ inp outp : List Bool, xorBits (xorBits inp outp) inp = outp :=
  fun h => absurd (h [true] []) (by decide)

/-- ORACLE: PvsNP_Sieve.v : xor_self_inverse -- the repaired version, at equal length. -/
theorem xor_self_inverse : ∀ a b : List Bool, a.length = b.length → xorBits (xorBits a b) b = a
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [xorBits, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rw [xor_self_inverse xs ys (by simpa using h)]

/-! ## `FanoBinary3SAT.v` -/

/-- ORACLE: FanoBinary3SAT.v : BINARY_FANO_3SAT -- the finite core: a 3-clause on three distinct
  variables is falsified by exactly one of the 8 assignments, so it has 7 models. -/
theorem clause_card_seven (p : Fin 3 → Bool) :
    (Finset.univ.filter fun R : Fin 3 → Bool =>
      (R 0 == p 0 || R 1 == p 1 || R 2 == p 2) = true).card = 7 := by
  revert p; decide

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2); the
-- colourings `Fin 8 → Bool` are enumerated by `ListDecideFun` instead of `Pi.instFintype`
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

set_option maxRecDepth 100000 in
/-- **Absent in Rocq**: the Fano plane as NAE-3SAT. Points are the nonzero vectors of `GF(2)³`
  (`1, …, 7`), lines the triples `{a, b, a xor b}` (as in `FanoBinary3SAT.v : is_fano_line`).
  No 2-colouring of the points leaves every line non-monochromatic: PG(2,2) has no property B. -/
theorem fano_not_two_colourable (R : Fin 8 → Bool) :
    ∃ a b : Fin 8, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ R a = R b ∧ R b = R (a ^^^ b) := by
  revert R; decide +kernel

end

/-! ## `ThreeSAT_complete.v`: the composition axiom is inconsistent -/

/-- ORACLE: ThreeSAT_complete.v : Hash. -/
inductive Hash
  | leafHash : List Bool → Hash
  | nodeHash : Hash → Hash → Hash

/-- ORACLE: ThreeSAT_complete.v : MerkleNode. -/
inductive MerkleNode
  | leaf : Hash → MerkleNode
  | branch : Hash → MerkleNode → MerkleNode → MerkleNode

/-- ORACLE: ThreeSAT_complete.v : root_hash. -/
def rootHash : MerkleNode → Hash
  | .leaf h => h
  | .branch h _ _ => h

/-- ORACLE: ThreeSAT_complete.v : combine. -/
def combine (l r : MerkleNode) : MerkleNode := .branch (.nodeHash (rootHash l) (rootHash r)) l r

/-- ORACLE: ThreeSAT_complete.v : DAGMorphism -- three generators, not closed under composition. -/
inductive DAGMorphism : MerkleNode → MerkleNode → Type
  | idMorph (m : MerkleNode) : DAGMorphism m m
  | combMorph (l r : MerkleNode) : DAGMorphism l (combine l r)
  | dagMorph (l r : MerkleNode) : DAGMorphism (combine l r) l

theorem morph_shape {A B : MerkleNode} (f : DAGMorphism A B) :
    A = B ∨ (∃ x, B = combine A x) ∨ (∃ x, A = combine B x) := by
  cases f with
  | idMorph => exact Or.inl rfl
  | combMorph l r => exact Or.inr (Or.inl ⟨r, rfl⟩)
  | dagMorph l r => exact Or.inr (Or.inr ⟨r, rfl⟩)

/-- ORACLE: ThreeSAT_complete.v : compose_morph -- an `Axiom` there (banner: "No external axioms"),
  and **inconsistent**: composing `CombMorph l l` with `CombMorph (combine l l) l` would inhabit
  `DAGMorphism l (combine (combine l l) l)`, which is empty for a leaf `l`. -/
theorem compose_morph_inconsistent :
    (∀ {A B C : MerkleNode}, DAGMorphism A B → DAGMorphism B C → DAGMorphism A C) → False := by
  intro comp
  let l : MerkleNode := .leaf (.leafHash [])
  have f := comp (DAGMorphism.combMorph l l) (DAGMorphism.combMorph (combine l l) l)
  rcases morph_shape f with h | ⟨x, h⟩ | ⟨x, h⟩
  · exact MerkleNode.noConfusion h
  · simp only [combine, l, MerkleNode.branch.injEq] at h
    exact MerkleNode.noConfusion h.2.1
  · exact MerkleNode.noConfusion h

end TDLean.Complexity.ThreeSAT
