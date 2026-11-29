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

Choice-free (`[propext, Quot.sound]`, the Constructive tier): the finite checks are case splits on
three Booleans (`asg3`), not `decide` over `Fintype` function spaces.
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

/-! Finite checks without `Fintype`: an assignment on three variables is determined by three
Booleans (`asg3`), and every check below is a case split on them, so the tier stays choice-free. -/

/-- The assignment `(a, b, c)`. -/
def ofB (a b c : Bool) : Asg 3 := fun i => if i.val = 0 then a else if i.val = 1 then b else c

theorem asg3 (R : Asg 3) : R = ofB (R 0) (R 1) (R 2) := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | k + 3, h => exact absurd h (by omega)

/-- The variable singled out by `ρ*(C₁)`: `x₃` (most significant bit first) or `x₁`. -/
def tgt (msb : Bool) : Fin 3 := if msb then 2 else 0

/-- "Every true variable of `R` is `v`", for `R` given by three Booleans. -/
theorem only_of (a b c : Bool) (v : Fin 3) (h0 : a = true → v = 0) (h1 : b = true → v = 1)
    (h2 : c = true → v = 2) : ∀ i, ofB a b c i = true → i = v := by
  intro ⟨i, hi⟩ h
  match i, hi with
  | 0, _ => exact (h0 h).symm
  | 1, _ => exact (h1 h).symm
  | 2, _ => exact (h2 h).symm
  | k + 3, h' => exact absurd h' (by omega)

/-- `ρ*` on `F` is forced, for either bit order: its true variables lie in `{x₃}` resp. `{x₁}`
for `C₁` (it is lex-below that unit vector), and there are none for `C₂, C₃` (`0ⁿ` satisfies them).
Checked over all `2³` assignments. -/
theorem rho_C₁ (msb : Bool) (R : Asg 3) (h : IsRho msb C₁ R) :
    ∀ i, R i = true → i = tgt msb := by
  obtain ⟨h1, h2⟩ := h
  have hk := h2 (ofB (!msb) false msb) (by cases msb <;> decide)
  rw [asg3 R] at h1 hk ⊢
  revert h1 hk
  cases R 0 <;> cases R 1 <;> cases R 2 <;> cases msb <;> intro h1 hk <;>
    first
    | exact absurd h1 (by decide)
    | exact absurd hk (by decide)
    | exact only_of _ _ _ _ (by decide) (by decide) (by decide)

theorem rho_zero (msb : Bool) (C : Clause 3) (hC : C = C₂ ∨ C = C₃) (R : Asg 3)
    (h : IsRho msb C R) : ∀ i, R i = false := by
  have hk := h.2 (ofB false false false) (by rcases hC with rfl | rfl <;> decide)
  rw [asg3 R] at hk ⊢
  revert hk
  cases R 0 <;> cases R 1 <;> cases R 2 <;> cases msb <;> intro hk <;>
    first
    | exact absurd hk (by decide)
    | (intro ⟨i, hi⟩; match i, hi with
       | 0, _ => rfl
       | 1, _ => rfl
       | 2, _ => rfl
       | k + 3, h' => exact absurd h' (by omega))

/-- No assignment whose true variables lie in `{x₃}` (or `{x₁}`) satisfies `F`. -/
theorem F_unsat_on (msb : Bool) (R : Asg 3) (h : ∀ i, R i = true → i = tgt msb) :
    cnfTrue R F = false := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [asg3 R]
  revert h0 h1 h2
  cases R 0 <;> cases R 1 <;> cases R 2 <;> cases msb <;> intro h0 h1 h2 <;>
    first
    | rfl
    | exact absurd (h0 rfl) (by decide)
    | exact absurd (h1 rfl) (by decide)
    | exact absurd (h2 rfl) (by decide)

/-- **`MSW-SOLVE` is incomplete**: on the satisfiable 3-CNF `F` it returns `UNSAT`, for either
lex convention, every lex-minimal residue function, and every minimisation step that only turns
true variables false (any tie-break, either reading of `min`, any fallback). -/
theorem msw_incomplete (msb : Bool) (rho : Clause 3 → Asg 3)
    (hrho : ∀ C ∈ F, IsRho msb C (rho C)) (mn : Asg 3 → ℕ → Asg 3) (hmn : MinLike mn) :
    mswSolve rho mn F = none := by
  have hsupp : ∀ i, run rho mn F (fun _ => false) 0 i = true → i = tgt msb := by
    intro i h
    rcases run_le_union rho mn hmn F _ 0 i h with h0 | ⟨C, hC, h1⟩
    · exact Bool.noConfusion h0
    · rcases List.mem_cons.mp hC with rfl | hC
      · exact rho_C₁ msb _ (hrho _ (List.mem_cons_self ..)) i h1
      rcases List.mem_cons.mp hC with rfl | hC
      · have := rho_zero msb C₂ (Or.inl rfl) _ (hrho _ (List.mem_cons_of_mem _
          (List.mem_cons_self ..))) i
        rw [this] at h1; exact Bool.noConfusion h1
      rcases List.mem_cons.mp hC with rfl | hC
      · have := rho_zero msb C₃ (Or.inr rfl) _ (hrho _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) i
        rw [this] at h1; exact Bool.noConfusion h1
      · exact absurd hC (List.not_mem_nil)
  change (if cnfTrue (run rho mn F (fun _ => false) 0) F then _ else none) = none
  rw [F_unsat_on msb _ hsupp]
  rfl

/-- The hypotheses are satisfiable, so `msw_incomplete` is not vacuous: an explicit lex-minimal
`ρ*` (most significant bit first) and the identity minimiser. -/
def rhoMsb : Clause 3 → Asg 3 := fun C =>
  if C = C₁ then ofB false false true else ofB false false false

theorem rhoMsb_isRho : ∀ C ∈ F, IsRho true C (rhoMsb C) := by
  intro C hC
  have key0 : ∀ R : Asg 3, key true (ofB false false false) ≤ key true R := fun _ => Nat.zero_le _
  rcases List.mem_cons.mp hC with rfl | hC
  · refine ⟨by decide, fun R hR => ?_⟩
    rw [asg3 R] at hR ⊢
    revert hR
    cases R 0 <;> cases R 1 <;> cases R 2 <;> intro hR <;>
      first | exact absurd hR (by decide) | decide
  rcases List.mem_cons.mp hC with rfl | hC
  · exact ⟨by decide, fun R _ => key0 R⟩
  rcases List.mem_cons.mp hC with rfl | hC
  · exact ⟨by decide, fun R _ => key0 R⟩
  · exact absurd hC (List.not_mem_nil)

theorem msw_incomplete_instance : mswSolve rhoMsb (fun R _ => R) F = none :=
  msw_incomplete true rhoMsb rhoMsb_isRho _ (fun _ _ _ h => h)

end TDLean.Millennium.PvsNP.MSW
