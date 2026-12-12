/-
  TDLean.AIML.ComputerIso -- the "4096-bit isomorphism computer" of `ai-ml/iso_computer.v`
  (claims: Turing completeness and P = NP). Its solver is a placeholder that always answers
  "UNSAT", three of its seven axioms are each inconsistent, and its `P_equals_NP` is a
  tautology about nothing.

  ORACLE: ai-ml/iso_computer.v

  WHAT THE ROCQ FILE DOES. Words are `Vector.t bool n`, XOR is GF(2) addition (ported, as
  `Fin n → Bool`). Every computational component is a placeholder: `mat_vec_mul M v := v`,
  `get_matrix := 0`, `solve_order1/3 := Some 0`, `solve_order2 v x := Some x`,
  `is_smooth := true`, `elementary_xor_iso := id`, and each bootstrap "isomorphism" is
  `if P v then v ⊕ 0 else v`. Rank is `Axiom matrix_rank` with four axioms; `np_encode` and
  `bootstrap_spans_gl` are axioms; two lemmas are `Admitted`.

  FINDINGS.
  * The solver never succeeds: `iso_solve v = None` for every `v` (`isoSolve_none`): level 1
    returns three zero words and level 2 keeps only nonzero pairwise XORs.
  * `:568 Axiom np_encode` is inconsistent: with `P := fun _ => true` it demands a `v` with
    `iso_solve v = Some _` (`np_encode_inconsistent`).
  * `:515 Axiom rank_difference_decreases` is inconsistent for every rank function
    (`rank_difference_decreases_inconsistent`): for `a, b, a ⊕ b` nonzero and distinct, the
    one of largest rank contradicts it.
  * `:660 Axiom bootstrap_spans_gl` is inconsistent for every list of predicates: all
    bootstrap maps are the identity, but the zero map is linear
    (`bootstrap_spans_gl_inconsistent`).
  * `:482 iso_computer_turing_complete` (Admitted) is false (`turing_complete_false`);
    `:597 total_complexity_polynomial` (Admitted, `= 8704`) is false, the value is 8192
    (`total_complexity_value`).
  * `:603 P_equals_NP` (Admitted) is provable without any axiom (`P_equals_NP_vacuous`):
    the "solver" is `P` itself and the "polynomial bound" a constant function; and every
    decision problem is `in_NP` as defined (`in_NP_all`). Nothing about running time is
    stated; the honest statement is `SAT3.SAT3PolyTimeConjecture` (never asserted).
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Iterate

namespace TDLean.AIML.ComputerIso

/-! ## GF(2) words -/

/-- An `n`-bit word. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- The zero word. -/
def zero (n : ℕ) : Word n := fun _ => false

/-- Componentwise XOR (`word_xor`). -/
def wxor {n : ℕ} (u v : Word n) : Word n := fun i => xor (u i) (v i)

/-- GF(2) addition laws and `word_xor u u = 0`.
  ORACLE: ai-ml/iso_computer.v : gf2_add_comm, gf2_add_assoc, gf2_add_self, gf2_add_zero,
  word_xor_self -/
theorem gf2_laws (a b c : Bool) {n : ℕ} (u : Word n) :
    xor a b = xor b a ∧ xor a (xor b c) = xor (xor a b) c ∧ xor a a = false ∧
    xor a false = a ∧ wxor u u = zero n := by
  refine ⟨Bool.xor_comm a b, (Bool.xor_assoc a b c).symm, Bool.xor_self a, Bool.xor_false a, ?_⟩
  funext i; simp [wxor, zero]

theorem wxor_self {n : ℕ} (u : Word n) : wxor u u = zero n := by funext i; simp [wxor, zero]

theorem wxor_zero {n : ℕ} (u : Word n) : wxor u (zero n) = u := by funext i; simp [wxor, zero]

/-! ## The placeholder solver -/

/-- The 4096-bit vector (`iso_vector`). -/
structure IsoVector where
  operator : Word 2048
  input : Word 1024
  output : Word 1024

/-- `level1_solve Order0 v []`: `s3 (s2 (s1 []))` with the placeholder solvers
  (`solve_order1 = solve_order3 = Some 0`, `solve_order2 v x = Some x`). -/
def level1Solve (n : ℕ) : List (Word n) :=
  let s1 : List (Word n) := [zero n]
  let x1 := match s1 with | h :: _ => h | [] => zero n
  let s2 := x1 :: s1
  zero n :: s2

/-- Zero test (`Vector.eqb _ Bool.eqb w zero_word`). -/
def isZeroW {n : ℕ} (w : Word n) : Bool := (List.finRange n).all fun i => !w i

theorem isZeroW_zero (n : ℕ) : isZeroW (zero n) = true := by simp [isZeroW, zero]

/-- `compute_residuals`: nonzero pairwise XORs. -/
def computeResiduals {n : ℕ} (sols : List (Word n)) : List (Word n) :=
  sols.flatMap fun x => sols.flatMap fun y => if isZeroW (wxor x y) then [] else [wxor x y]

/-- The solver body, for any word length (`is_smooth := true`). -/
def isoSolveGen (n : ℕ) : Option (Word n) :=
  match (computeResiduals (level1Solve n)).filter fun _ => true with
  | [] => none
  | x :: _ => some x

/-- `iso_solve` (`iso_computer.v:435`): the vector `v` is never read. -/
def isoSolve (_ : IsoVector) : Option (Word 1024) := isoSolveGen 1024

theorem isoSolveGen_none (n : ℕ) : isoSolveGen n = none := by
  simp only [isoSolveGen, level1Solve, computeResiduals, List.flatMap_cons, List.flatMap_nil,
    wxor_self, isZeroW_zero, ↓reduceIte, List.append_nil, List.filter_nil]

/-- **The solver always answers "UNSAT".** -/
theorem isoSolve_none (v : IsoVector) : isoSolve v = none := isoSolveGen_none 1024

/-- **`np_encode` is inconsistent**: a decision problem that is always true would need a
  successful solve.
  ORACLE: ai-ml/iso_computer.v : np_encode -/
theorem np_encode_inconsistent :
    ¬ ∀ (P : List Bool → Bool) (inst : List Bool), ∃ v : IsoVector,
        (P inst = true ↔ ∃ w, isoSolve v = some w) := by
  intro h
  obtain ⟨v, hv⟩ := h (fun _ => true) []
  obtain ⟨w, hw⟩ := hv.1 rfl
  rw [isoSolve_none] at hw
  exact absurd hw (by simp)

/-- A Turing machine configuration (`tm_config`). -/
structure TmConfig where
  state : ℕ
  tape : List Bool
  head : ℕ

/-- `encode_tm_step`: the zero vector. -/
def encodeTmStep (_ : TmConfig) : IsoVector := ⟨zero 2048, zero 1024, zero 1024⟩

/-- **`iso_computer_turing_complete` (Admitted) is false.**
  ORACLE: ai-ml/iso_computer.v : iso_computer_turing_complete -/
theorem turing_complete_false :
    ¬ ∀ cfg : TmConfig, ∃ v, v = encodeTmStep cfg ∧ ∃ r, isoSolve v = some r := by
  intro h
  obtain ⟨v, -, r, hr⟩ := h ⟨0, [], 0⟩
  rw [isoSolve_none] at hr
  exact absurd hr (by simp)

/-! ## Rank axioms -/

/-- **`rank_difference_decreases` is inconsistent, for every rank function** on 256-bit
  matrices.
  ORACLE: ai-ml/iso_computer.v : rank_difference_decreases, matrix_rank, rank_bounded,
  rank_zero_kernel, rank_xor_bound -/
theorem rank_difference_decreases_inconsistent (rank : Word 256 → ℕ) :
    ¬ ∀ A B, A ≠ B → rank (wxor A B) < rank A ∨ rank (wxor A B) < rank B := by
  intro h
  let a : Word 256 := fun i => decide (i = 0)
  let b : Word 256 := fun i => decide (i = 1)
  let c : Word 256 := fun i => decide (i = 0) || decide (i = 1)
  have hab : wxor a b = c := by
    funext i; by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp_all [wxor, a, b, c]
  have hbc : wxor b c = a := by
    funext i; by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp_all [wxor, a, b, c]
  have hac : wxor a c = b := by
    funext i; by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp_all [wxor, a, b, c]
  have nab : a ≠ b := fun e => by simpa [a, b] using congrFun e 0
  have nbc : b ≠ c := fun e => by simpa [b, c] using congrFun e 0
  have nac : a ≠ c := fun e => by simpa [a, c] using congrFun e 1
  have h1 := h a b nab; have h2 := h b c nbc; have h3 := h a c nac
  rw [hab] at h1; rw [hbc] at h2; rw [hac] at h3
  omega

/-! ## Bootstrap isomorphisms -/

/-- The file's bootstrap maps for a list of predicates: `if P v then v ⊕ 0 else v`. -/
def bootstrapIsos (preds : List (Word 16 → Bool)) : List (Word 16 → Word 16) :=
  preds.map fun P v => if P v then wxor v (zero 16) else v

theorem foldl_ids (ops : List (Word 16 → Word 16)) (hops : ∀ op ∈ ops, ∀ x, op x = x)
    (x : Word 16) :
    ops.foldl (fun acc op => op acc) x = x := by
  induction ops generalizing x with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldl_cons]
    rw [hops op List.mem_cons_self, ih (fun o ho => hops o (List.mem_cons_of_mem _ ho))]

/-- **`bootstrap_spans_gl` is inconsistent, whatever the 16 predicates are**: every
  bootstrap map is the identity, but the zero map is linear and not the identity.
  ORACLE: ai-ml/iso_computer.v : bootstrap_spans_gl, bootstrap_isos_count, bootstrap_count -/
theorem bootstrap_spans_gl_inconsistent (preds : List (Word 16 → Bool)) :
    ¬ ∀ f : Word 16 → Word 16, (∀ u v, f (wxor u v) = wxor (f u) (f v)) →
        ∃ ops : List (Word 16 → Word 16), (∀ op ∈ ops, op ∈ bootstrapIsos preds) ∧
          ∀ x, ops.foldl (fun acc op => op acc) x = f x := by
  intro h
  obtain ⟨ops, hops, hf⟩ := h (fun _ => zero 16) (fun _ _ => by funext i; simp [wxor, zero])
  have hid : ∀ op ∈ ops, ∀ x, op x = x := by
    intro op hop x
    obtain ⟨P, -, rfl⟩ := List.mem_map.1 (hops op hop)
    dsimp only
    split <;> simp [wxor_zero]
  have := hf (fun _ => true)
  rw [foldl_ids ops hid] at this
  simpa [zero] using congrFun this 0

/-! ## Complexity "theorems" -/

/-- `total_complexity := 8*K*K + 8*K*K + K*K*K` with `K = 16` is `8192`, not `8704`
  (`total_complexity_polynomial`, Admitted, is false); the other literal facts hold.
  ORACLE: ai-ml/iso_computer.v : total_complexity_polynomial, size_check,
  iso_solve_complexity_value, k_cubed_ceiling, order3_is_fixedpoint -/
theorem total_complexity_value :
    8 * 16 * 16 + 8 * 16 * 16 + 16 * 16 * 16 = 8192 ∧
    8 * 16 * 16 + 8 * 16 * 16 + 16 * 16 * 16 ≠ 8704 ∧
    2048 + 1024 + 1024 = 4096 ∧ 16 * 16 * 16 = 4096 := by decide

/-- `in_NP` of the file (`iso_computer.v:559`): no resource bound on the verifier. -/
def InNP (P : List Bool → Bool) : Prop :=
  ∃ verifier : List Bool → List Bool → Bool, ∀ i, P i = true ↔ ∃ w, verifier i w = true

/-- Every decision problem is `in_NP` in the file's sense. -/
theorem in_NP_all (P : List Bool → Bool) : InNP P :=
  ⟨fun i _ => P i, fun _ => ⟨fun h => ⟨[], h⟩, fun ⟨_, h⟩ => h⟩⟩

/-- **The file's `P_equals_NP` (Admitted) and `iso_computer_complete` hold vacuously, with no
  axiom**: take the solver `P` and a constant "bound". They say nothing about running time.
  ORACLE: ai-ml/iso_computer.v : P_equals_NP, iso_computer_complete -/
theorem P_equals_NP_vacuous (c : ℕ) (P : List Bool → Bool) (_ : InNP P) :
    ∃ solver : List Bool → Bool, (∀ i, solver i = P i) ∧
      ∃ polyBound : ℕ → ℕ, ∀ n, polyBound n = c :=
  ⟨P, fun _ => rfl, fun _ => c, fun _ => rfl⟩

end TDLean.AIML.ComputerIso
