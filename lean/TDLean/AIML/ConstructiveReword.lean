/-
  TDLean.AIML.ConstructiveReword -- constructive counterparts (step 2 of
  `docs/constructive/README.md`) of the AIML results whose *statement* is classical:
  `AIML.AgentsProofLimits` (9 results) and `AIML.ComputerCodeGen.godelSystem_nonempty`.

  The originals stay as they are. Each counterpart below avoids `Classical.choice`
  (guards in `TDLean/Audit/ConstructiveReword.lean`). Methods:
  * **dec-hyp**: the truth predicate is decidable (`[DecidablePred isTrue]`); then the oracle
    system `oracleDec` exists constructively and every oracle-based result goes through.
  * **double-neg**: `¬ ∀ s, isTrue s` for `∃ s, ¬ isTrue s`; `¬¬ InP s` for `InP s` (the
    latter with decidable equality on statements).
  * **principle-hyp**: a decision procedure for every `Prop` builds a `GodelSystem`
    (`godelSystem_of_dec`), and conversely a `GodelSystem` decides every `Prop` (`godelDecide`).
  The principle is shown necessary where it is: `InP s` implies excluded middle for `isTrue s`
  (`inP_implies_em`; equivalent with decidable equality, `inP_iff_em`); `P_equals_NP_holds` and
  `p_eq_np_is_collapse`, at the proof type `PLift P`, imply `P ∨ ¬ P`;
  `lemma2_trust_wall_false` implies excluded middle.
-/
import TDLean.AIML.AgentsProofLimits
import TDLean.AIML.ComputerCodeGen

set_option linter.unusedDecidableInType false

namespace TDLean.AIML.ConstructiveReword

open TDLean.AIML.AgentsProofLimits

section Agents

variable {Statement Proof : Type*} {isTrue : Statement → Prop}

/-- The truth oracle for a *decidable* truth predicate: no choice needed. -/
def oracleDec [DecidablePred isTrue] : AIProofSystem Statement Proof isTrue where
  dec s := decide (isTrue s)
  findProof _ := none
  verify _ _ := false
  cost _ := 0
  trusts_decide _ h := of_decide_eq_true h

theorem oracleDec_dec [DecidablePred isTrue] (s : Statement) :
    (oracleDec : AIProofSystem Statement Proof isTrue).dec s = true ↔ isTrue s :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- Counterpart of `godel_ceiling_inconsistent` (dec-hyp). -/
theorem godel_ceiling_inconsistent_dec [DecidablePred isTrue]
    (G : AIProofSystem Statement Proof isTrue → Statement) :
    ¬ ∀ A, Trusted A → A.dec (G A) = false ∧ isTrue (G A) := fun h => by
  obtain ⟨hd, ht⟩ := h oracleDec (trusted_always _)
  rw [(oracleDec_dec _).2 ht] at hd
  exact Bool.noConfusion hd

/-- Counterpart of `lemma1_godel_ceiling_false` (dec-hyp). -/
theorem lemma1_godel_ceiling_false_dec [DecidablePred isTrue] :
    ¬ ∀ A : AIProofSystem Statement Proof isTrue, Trusted A →
      ∃ s, isTrue s ∧ A.dec s = false := fun h => by
  obtain ⟨s, ht, hd⟩ := h oracleDec (trusted_always _)
  rw [(oracleDec_dec _).2 ht] at hd
  exact Bool.noConfusion hd

/-- Counterpart of `self_reference_collapse_iff` (double-neg): the right side
  `∃ s, ¬ isTrue s` becomes `¬ ∀ s, isTrue s`. Both directions are constructive. -/
theorem self_reference_collapse_iff_nn :
    (∀ A : AIProofSystem Statement Proof isTrue, Trusted A →
        ¬ ∀ s, (A.dec s = true ↔ Trusted A)) ↔ ¬ ∀ s, isTrue s := by
  constructor
  · intro h hall
    exact h ⟨fun _ => true, fun _ => none, fun _ _ => false, fun _ => 0, fun s _ => hall s⟩
      (fun s _ => hall s) fun _ => ⟨fun _ s' _ => hall s', fun _ => rfl⟩
  · intro hn A _ hA
    exact hn fun s => A.trusts_decide s ((hA s).2 (trusted_always A))

/-- The original right side implies the counterpart's (no choice). -/
theorem not_forall_of_exists_not (h : ∃ s, ¬ isTrue s) : ¬ ∀ s, isTrue s :=
  fun hall => let ⟨s, hs⟩ := h; hs (hall s)

/-- Counterpart of `lemma2_trust_wall_false` (dec-hyp): `prop A` decidable. -/
theorem lemma2_trust_wall_false_dec (A : AIProofSystem Statement Proof isTrue)
    {s₁ s₂ : Statement} (h₁ : A.dec s₁ = true) (h₂ : A.dec s₂ = false)
    (prop : AIProofSystem Statement Proof isTrue → Prop) [Decidable (prop A)] :
    ∃ s, (A.dec s = true ↔ prop A) :=
  if hp : prop A then ⟨s₁, iff_of_true h₁ hp⟩
  else ⟨s₂, iff_of_false (fun e => Bool.noConfusion (h₂.symm.trans e)) hp⟩

/-- **The hypothesis is necessary**: for one system, the conclusion of
  `lemma2_trust_wall_false` for all `prop` gives excluded middle. -/
theorem lemma2_trust_wall_false_implies_em (A : AIProofSystem Statement Proof isTrue)
    (h : ∀ prop : AIProofSystem Statement Proof isTrue → Prop, ∃ s, (A.dec s = true ↔ prop A))
    (P : Prop) : P ∨ ¬ P := by
  obtain ⟨s, hs⟩ := h fun _ => P
  cases hd : A.dec s with
  | true => exact Or.inl (hs.1 hd)
  | false => exact Or.inr fun hP => Bool.noConfusion (hd.symm.trans (hs.2 hP))

section Complexity

variable (size : Statement → ℕ)

theorem oracleDec_polyBounded [DecidablePred isTrue] :
    PolyBounded size (oracleDec : AIProofSystem Statement Proof isTrue) :=
  ⟨0, 0, fun _ => Nat.le_refl _⟩

/-- Counterpart of `in_P_all` (dec-hyp). -/
theorem in_P_all_dec [DecidablePred isTrue] (s : Statement) :
    InP (Proof := Proof) (isTrue := isTrue) size s :=
  ⟨oracleDec, oracleDec_polyBounded size, (oracleDec_dec s).symm⟩

/-- **The hypothesis is necessary**: `InP s` implies excluded middle for `isTrue s`. -/
theorem inP_implies_em (s : Statement) (h : InP (Proof := Proof) (isTrue := isTrue) size s) :
    isTrue s ∨ ¬ isTrue s := by
  obtain ⟨A, -, h⟩ := h
  cases hd : A.dec s with
  | true => exact Or.inl (h.2 hd)
  | false => exact Or.inr fun hs => Bool.noConfusion (hd.symm.trans (h.1 hs))

/-- With decidable equality on statements, `InP s` *is* excluded middle for `isTrue s`. -/
theorem inP_iff_em [DecidableEq Statement] (s : Statement) :
    InP (Proof := Proof) (isTrue := isTrue) size s ↔ (isTrue s ∨ ¬ isTrue s) := by
  refine ⟨inP_implies_em size s, fun hem => ?_⟩
  rcases hem with h | h
  · refine ⟨⟨fun s' => decide (s' = s), fun _ => none, fun _ _ => false, fun _ => 0,
      fun s' hs' => ?_⟩, ⟨0, 0, fun _ => Nat.le_refl _⟩, ⟨fun _ => decide_eq_true rfl,
        fun _ => h⟩⟩
    rw [of_decide_eq_true hs']; exact h
  · exact ⟨⟨fun _ => false, fun _ => none, fun _ _ => false, fun _ => 0,
      fun _ h => Bool.noConfusion h⟩, ⟨0, 0, fun _ => Nat.le_refl _⟩,
      iff_of_false h fun e => Bool.noConfusion e⟩

/-- Weak form of `in_P_all` (double-neg), given decidable equality on statements. -/
theorem in_P_all_nn [DecidableEq Statement] (s : Statement) :
    ¬ ¬ InP (Proof := Proof) (isTrue := isTrue) size s := fun h =>
  h ((inP_iff_em size s).2 (Or.inr fun hs => h ((inP_iff_em size s).2 (Or.inl hs))))

/-- Counterpart of `P_equals_NP_holds` (dec-hyp). -/
theorem P_equals_NP_holds_dec [DecidablePred isTrue] :
    ∀ s, InNP (Proof := Proof) (isTrue := isTrue) size s →
      InP (Proof := Proof) (isTrue := isTrue) size s :=
  fun s _ => in_P_all_dec size s

/-- The one-statement instance with proofs `PLift P`: its only statement is in NP. -/
theorem inNP_plift (P : Prop) :
    InNP (Statement := Unit) (Proof := PLift P) (isTrue := fun _ => P) (fun _ => 0) () :=
  ⟨⟨fun _ => false, fun _ => none, fun _ _ => true, fun _ => 0, fun _ h => Bool.noConfusion h⟩,
    ⟨0, 0, fun _ => Nat.le_refl _⟩, ⟨fun h => ⟨⟨h⟩, rfl⟩, fun ⟨p, _⟩ => p.down⟩⟩

/-- **The hypothesis is necessary**: `P_equals_NP_holds` at `Statement := Unit`,
  `Proof := PLift P`, `isTrue := fun _ => P` gives `P ∨ ¬ P`. -/
theorem P_equals_NP_implies_em (P : Prop)
    (h : ∀ s, InNP (Statement := Unit) (Proof := PLift P) (isTrue := fun _ => P) (fun _ => 0) s →
      InP (Statement := Unit) (Proof := PLift P) (isTrue := fun _ => P) (fun _ => 0) s) :
    P ∨ ¬ P :=
  inP_implies_em (Proof := PLift P) (isTrue := fun _ : Unit => P) (fun _ => 0) ()
    (h () (inNP_plift P))

/-- The right side of `p_eq_np_is_collapse` holds outright (no choice). -/
theorem collapse_side :
    ∀ s, InNP (Proof := Proof) (isTrue := isTrue) size s →
      ∃ A : AIProofSystem Statement Proof isTrue, Collapses A ∧ PolyBounded size A :=
  fun _ _ => ⟨⟨fun _ => false, fun _ => none, fun _ _ => false, fun _ => 0,
    fun _ h => Bool.noConfusion h⟩, fun _ => ⟨fun ⟨_, h⟩ => h, fun h => Bool.noConfusion h⟩,
    ⟨0, 0, fun _ => Nat.le_refl _⟩⟩

/-- Counterpart of `p_eq_np_is_collapse` (dec-hyp). -/
theorem p_eq_np_is_collapse_dec [DecidablePred isTrue] :
    (∀ s, InNP (Proof := Proof) (isTrue := isTrue) size s →
        InP (Proof := Proof) (isTrue := isTrue) size s) ↔
      ∀ s, InNP (Proof := Proof) (isTrue := isTrue) size s →
        ∃ A : AIProofSystem Statement Proof isTrue, Collapses A ∧ PolyBounded size A :=
  iff_of_true (P_equals_NP_holds_dec size) (collapse_side size)

/-- **The hypothesis is necessary**: `p_eq_np_is_collapse` at the `PLift P` instance gives
  `P ∨ ¬ P` (its right side is provable, so it asserts `P_equals_NP`). -/
theorem p_eq_np_is_collapse_implies_em (P : Prop)
    (h : (∀ s, InNP (Statement := Unit) (Proof := PLift P) (isTrue := fun _ => P) (fun _ => 0) s →
        InP (Statement := Unit) (Proof := PLift P) (isTrue := fun _ => P) (fun _ => 0) s) ↔
      ∀ s, InNP (Statement := Unit) (Proof := PLift P) (isTrue := fun _ => P) (fun _ => 0) s →
        ∃ A : AIProofSystem Unit (PLift P) (fun _ => P), Collapses A ∧
          PolyBounded (fun _ => 0) A) :
    P ∨ ¬ P :=
  P_equals_NP_implies_em P (h.2 (collapse_side _))

/-- Counterpart of `not_P_ne_NP` (dec-hyp). -/
theorem not_P_ne_NP_dec [DecidablePred isTrue] :
    ¬ ¬ ∀ s, InNP (Proof := Proof) (isTrue := isTrue) size s →
      InP (Proof := Proof) (isTrue := isTrue) size s :=
  fun h => h (P_equals_NP_holds_dec size)

/-- Counterpart of `trusted_computing_ceiling_iff` (dec-hyp). -/
theorem trusted_computing_ceiling_iff_dec [DecidablePred isTrue] :
    (¬ ∃ A : AIProofSystem Statement Proof isTrue,
        (∀ s, isTrue s → A.dec s = true) ∧ Trusted A ∧ PolyBounded size A ∧
          ∃ s, (A.dec s = true ↔ Trusted A)) ↔ ∀ s, ¬ isTrue s := by
  constructor
  · intro h s hs
    exact h ⟨oracleDec, fun s => (oracleDec_dec s).2, trusted_always _,
      oracleDec_polyBounded size, s, iff_of_true ((oracleDec_dec s).2 hs) (trusted_always _)⟩
  · rintro h ⟨A, -, -, -, s, hs⟩
    exact h s (A.trusts_decide s (hs.2 (trusted_always A)))

end Complexity

end Agents

/-! ## `ComputerCodeGen.GodelSystem`: the same thing as deciding every proposition -/

section Godel

open TDLean.AIML.ComputerCodeGen

/-- **A `GodelSystem` decides every proposition** (`propext` only): `P` holds iff
  `encode P = encode True`. -/
def godelDecide (G : GodelSystem) (P : Prop) : Decidable P :=
  if h : G.encode P = G.encode True then
    isTrue ((G.encode_truth P).1 (by rw [h]; exact (G.encode_truth True).2 trivial))
  else isFalse fun hP => h (by rw [eq_true hP])

/-- **The principle is necessary**: a `GodelSystem` gives excluded middle. -/
theorem godel_em (G : GodelSystem) (P : Prop) : P ∨ ¬ P :=
  match godelDecide G P with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

/-- Counterpart of `godelSystem_nonempty` (principle-hyp): a decision procedure for every
  proposition builds the model `encode P := if P then 1 else 0`, `truth n := n = 1`. -/
def godelSystem_of_dec (d : ∀ P : Prop, Decidable P) : GodelSystem where
  provable _ := False
  encode P := @ite _ P (d P) 1 0
  truth n := n = 1
  soundness _ h := h.elim
  encode_truth P := by
    cases d P with
    | isTrue h => exact iff_of_true rfl h
    | isFalse h => exact iff_of_false (fun e => Nat.noConfusion e) h

/-- Counterpart of `godelSystem_nonempty` (principle-hyp). -/
theorem godelSystem_nonempty_of_dec (d : ∀ P : Prop, Decidable P) : Nonempty GodelSystem :=
  ⟨godelSystem_of_dec d⟩

/-- **The principle is necessary**: `Nonempty GodelSystem` implies excluded middle. -/
theorem godelSystem_nonempty_implies_em (h : Nonempty GodelSystem) (P : Prop) : P ∨ ¬ P :=
  let ⟨G⟩ := h; godel_em G P

end Godel

end TDLean.AIML.ConstructiveReword
