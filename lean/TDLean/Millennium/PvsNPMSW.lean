import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Basic

/-!
# The MSW "O(n·m) 3-SAT" algorithm is incomplete: a kernel-checked counterexample

`docs/pnp_rh_msw_theorem.md` (§4, §5.7, §10) claims that `MSW-SOLVE` decides 3-SAT in
`O(n·m)` time: on every satisfiable instance it returns a satisfying assignment. That would give
`P = NP`. Here it is refuted on a satisfiable 3-CNF with 3 variables and 3 clauses:

  `F = (x₁ ∨ x₂ ∨ x₃) ∧ (x₁ ∨ x₂ ∨ ¬x₃) ∧ (¬x₁ ∨ x₂ ∨ x₃)`, satisfied by `x₂ = 1` (`F_sat`),

on which `MSW-SOLVE` returns `UNSAT` (`msw_incomplete`).

The algorithm (§3.4, §10), with assignments `R ∈ GF(2)ⁿ`:

    R* ← 0ⁿ
    for each Cᵢ:  R* ← min(OR-R(R*, ρ*(Cᵢ)), Gᵢ)
    return R* ⊨ F ? R* : UNSAT

* `ρ*(C)`: the lex-minimal `R` with `R ⊨ C`;
* `OR-R(R₁, R₂) = R₁` if `R₁, R₂` share a true variable, `R₁ ⊕ R₂` otherwise;
* `min(R, G)`: a smallest `R' ⊆ R` (true variables) with `R' ⊨ G`, where `Gᵢ` is `Cᵢ` (§10) or
  `C₁ ∧ … ∧ Cᵢ` (§3.4).

The document leaves the lex convention, the tie-break in `min`, and the case "no `R' ⊆ R`
satisfies `G`" unspecified. **The refutation covers every choice**:

* `ρ*` is any function that is lex-minimal for either bit order (`IsRho`, `msb`);
* `min` is *any* function `mn : (R : assignment) → (i : step) → assignment` with `mn R i ⊆ R`
  (`MinLike`); this covers both readings of `Gᵢ`, every tie-break, every fallback.

Why it fails (`run_le_union`): the true variables of `R*` only ever come from the residues
`ρ*(Cᵢ)`, because `OR-R` and `min` never create a true variable. On `F` the residues are
`{x₃}, ∅, ∅` (or `{x₁}, ∅, ∅` with the other bit order), so `x₂` is never set, and no
assignment supported in `{x₃}` (resp. `{x₁}`) satisfies `F`.

The document's escape hypothesis, certificate non-redundancy (Def 8.1), is asserted for all
of 3-SAT (§8.3); in any case it holds here under its plain reading, since a set of clauses that
forces all literals of a clause `C` false is inconsistent with any certificate satisfying `C`.
This says nothing about `P` vs `NP`; it refutes one claimed algorithm.
-/

namespace TDLean.Millennium.PvsNP.MSW

variable {n : ℕ}

/-- An assignment `R ∈ GF(2)ⁿ`. -/
abbrev Asg (n : ℕ) := Fin n → Bool

/-- A literal: a variable and its sign (`true` = positive). -/
abbrev Lit (n : ℕ) := Fin n × Bool

abbrev Clause (n : ℕ) := List (Lit n)
abbrev CNF (n : ℕ) := List (Clause n)

def litTrue (R : Asg n) (l : Lit n) : Bool := R l.1 == l.2
def clauseTrue (R : Asg n) (C : Clause n) : Bool := C.any (litTrue R)
def cnfTrue (R : Asg n) (F : CNF n) : Bool := F.all (clauseTrue R)

/-- Support inclusion `R ⊆ R'` (true variables). -/
def Sub (R R' : Asg n) : Prop := ∀ i, R i = true → R' i = true

/-- The binary number read off `R`, most significant bit first (`msb = true`) or last.
Comparing these numbers is the lexicographic order on `GF(2)ⁿ`. -/
def key (msb : Bool) (R : Asg n) : ℕ :=
  ((if msb then List.ofFn R else (List.ofFn R).reverse).foldl
    (fun acc b => 2 * acc + if b then 1 else 0) 0)

/-- `R` is a lex-minimal satisfying assignment of `C`. -/
def IsRho (msb : Bool) (C : Clause n) (R : Asg n) : Prop :=
  clauseTrue R C = true ∧ ∀ R', clauseTrue R' C = true → key msb R ≤ key msb R'

/-- `OR-R`. -/
def orR (R₁ R₂ : Asg n) : Asg n :=
  if (List.finRange n).any (fun i => R₁ i && R₂ i) then R₁ else fun i => xor (R₁ i) (R₂ i)

/-- Any minimisation step that only turns true variables false. -/
def MinLike (mn : Asg n → ℕ → Asg n) : Prop := ∀ R i, Sub (mn R i) R

/-- The chain `R*ᵢ = mn(OR-R(R*ᵢ₋₁, ρ*(Cᵢ)), i)`, from `R` at step `i`. -/
def run (rho : Clause n → Asg n) (mn : Asg n → ℕ → Asg n) : CNF n → Asg n → ℕ → Asg n
  | [], R, _ => R
  | C :: F, R, i => run rho mn F (mn (orR R (rho C)) i) (i + 1)

/-- `MSW-SOLVE`: `some R*` if `R* ⊨ F`, else `none` (= `UNSAT`). -/
def mswSolve (rho : Clause n → Asg n) (mn : Asg n → ℕ → Asg n) (F : CNF n) : Option (Asg n) :=
  let R := run rho mn F (fun _ => false) 0
  if cnfTrue R F then some R else none

/-! ## The invariant: true variables only come from the residues -/

theorem orR_sub (R₁ R₂ : Asg n) (i : Fin n) (h : orR R₁ R₂ i = true) :
    R₁ i = true ∨ R₂ i = true := by
  unfold orR at h
  split_ifs at h
  · exact Or.inl h
  · cases h1 : R₁ i <;> cases h2 : R₂ i <;> simp_all

/-- **`run_le_union`**: every true variable of the output is true in the start or in some
residue `ρ*(C)`, `C ∈ F`. -/
theorem run_le_union (rho : Clause n → Asg n) (mn : Asg n → ℕ → Asg n) (hmn : MinLike mn) :
    ∀ (F : CNF n) (R : Asg n) (k : ℕ) (i : Fin n), run rho mn F R k i = true →
      R i = true ∨ ∃ C ∈ F, rho C i = true
  | [], R, _, i, h => Or.inl h
  | C :: F, R, k, i, h => by
    rcases run_le_union rho mn hmn F _ (k + 1) i h with h1 | ⟨C', hC', h2⟩
    · rcases orR_sub R (rho C) i (hmn _ _ i h1) with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨C, List.mem_cons_self .., h3⟩
    · exact Or.inr ⟨C', List.mem_cons_of_mem _ hC', h2⟩

/-! ## The counterexample -/

/-- `F = (x₁ ∨ x₂ ∨ x₃) ∧ (x₁ ∨ x₂ ∨ ¬x₃) ∧ (¬x₁ ∨ x₂ ∨ x₃)` (variables `0, 1, 2`). -/
def C₁ : Clause 3 := [(0, true), (1, true), (2, true)]
def C₂ : Clause 3 := [(0, true), (1, true), (2, false)]
def C₃ : Clause 3 := [(0, false), (1, true), (2, true)]
def F : CNF 3 := [C₁, C₂, C₃]

/-- `F` is satisfiable: `x₂ = 1`, the rest `0`. -/
theorem F_sat : cnfTrue (fun i : Fin 3 => decide (i = 1)) F = true := by decide

/-- A genuine 3-CNF: three distinct variables per clause. -/
theorem F_three_distinct : ∀ C ∈ F, (C.map Prod.fst).Nodup ∧ C.length = 3 := by decide

/-- `ρ*` on `F` is forced, for either bit order: `{x₃}` resp. `{x₁}` for `C₁`, and `∅` for
`C₂, C₃` (satisfied by `0ⁿ`). Checked over all `2³` assignments. -/
theorem rho_C₁ (msb : Bool) (R : Asg 3) (h : IsRho msb C₁ R) :
    R = fun i => decide (i = if msb then 2 else 0) := by
  obtain ⟨h1, h2⟩ := h
  revert h1 h2; revert R; cases msb <;> decide

theorem rho_zero (msb : Bool) (C : Clause 3) (hC : C = C₂ ∨ C = C₃) (R : Asg 3)
    (h : IsRho msb C R) : R = fun _ => false := by
  obtain ⟨h1, h2⟩ := h
  have h0 := h2 (fun _ => false) (by rcases hC with rfl | rfl <;> decide)
  clear h1 h2 hC
  revert h0; revert R; cases msb <;> decide

/-- No assignment whose true variables lie in `{x₃}` (or `{x₁}`) satisfies `F`. -/
theorem F_unsat_on (msb : Bool) : ∀ R : Asg 3,
    (∀ i, R i = true → i = if msb then 2 else 0) → cnfTrue R F = false := by
  cases msb <;> decide

/-- **`MSW-SOLVE` is incomplete**: on the satisfiable 3-CNF `F` it returns `UNSAT`, for either
lex convention, every lex-minimal residue function, and every minimisation step that only turns
true variables false (any tie-break, either reading of `min`, any fallback). -/
theorem msw_incomplete (msb : Bool) (rho : Clause 3 → Asg 3)
    (hrho : ∀ C ∈ F, IsRho msb C (rho C)) (mn : Asg 3 → ℕ → Asg 3) (hmn : MinLike mn) :
    mswSolve rho mn F = none := by
  have hsupp : ∀ i, run rho mn F (fun _ => false) 0 i = true → i = if msb then 2 else 0 := by
    intro i h
    rcases run_le_union rho mn hmn F _ 0 i h with h0 | ⟨C, hC, h1⟩
    · exact absurd h0 (by simp)
    · simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · rw [rho_C₁ msb _ (hrho _ (by simp [F]))] at h1; simpa using h1
      · rw [rho_zero msb _ (Or.inl rfl) _ (hrho _ (by simp [F]))] at h1; simp at h1
      · rw [rho_zero msb _ (Or.inr rfl) _ (hrho _ (by simp [F]))] at h1; simp at h1
  unfold mswSolve
  simp only [F_unsat_on msb _ hsupp]
  rfl

/-- The hypotheses are satisfiable, so `msw_incomplete` is not vacuous: an explicit lex-minimal
`ρ*` (most significant bit first) and the identity minimiser. -/
def rhoMsb : Clause 3 → Asg 3 := fun C =>
  if C = C₁ then (fun i => decide (i = 2)) else fun _ => false

theorem rhoMsb_isRho : ∀ C ∈ F, IsRho true C (rhoMsb C) := by
  intro C hC
  simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem msw_incomplete_instance : mswSolve rhoMsb (fun R _ => R) F = none :=
  msw_incomplete true rhoMsb rhoMsb_isRho _ (fun _ _ _ h => h)

end TDLean.Millennium.PvsNP.MSW
