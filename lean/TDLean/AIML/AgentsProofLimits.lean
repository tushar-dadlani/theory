/-
  TDLean.AIML.AgentsProofLimits -- "the limits of AI proof systems" (`ai-ml/AIProofLimits.v`):
  the Gödel axiom is inconsistent, the main theorem is false whenever some statement is
  true, and "P = NP" in the file's sense is a theorem.

  ORACLE: ai-ml/AIProofLimits.v

  WHAT THE ROCQ FILE DOES. `Statement`, `is_true`, `Proof`, `verifies`, `size`,
  `godel_sentence_AI`, `trust_decider` are `Parameter`s; an `AIProofSystem` is a record of
  arbitrary functions `decide`, `find_proof`, `verify`, `cost` together with the field
  `trusts_decide : decide s = true → is_true s`. Three `Axiom`s (`godel_ceiling`,
  `rice_theorem_for_trust`, `self_reference_collapse`), three `Admitted` lemmas
  (`lemma2_trust_wall`, `p_eq_np_is_collapse`, `lemma3_pvsnp_boundary`), classical logic.
  Nothing requires `decide` to be computable, so classically the truth predicate itself is a
  system (`oracle`): it decides exactly the true statements and costs `0`.

  FINDINGS.
  * `AIProofLimits.v:132 Axiom godel_ceiling` is **inconsistent** on its own, for every
    choice of the parameters (`godel_ceiling_inconsistent`): `oracle` is trusted and decides
    every true statement, but the axiom asks it to reject its (true) Gödel sentence.
    (The oracle needs informative excluded middle, i.e. Lean's `Classical.choice`; Rocq's
    `Classical_Prop` alone cannot define it, but the axiom is false in every set-theoretic
    model of the parameters.)
    `lemma1_godel_ceiling` is false (`lemma1_godel_ceiling_false`), and
    `trusted_computing_ceiling` (the main theorem) is false as soon as one statement is
    true; it holds exactly when no statement is true (`trusted_computing_ceiling_iff`).
  * Every system is trusted by construction (field `trusts_decide`), so `trusted`,
    `is_trustworthy` and `sound` are always true; `self_reference_collapse` is equivalent to
    "some statement is not true" (`self_reference_collapse_iff`), and the first disjunct of
    `rice_theorem_for_trust` is dead (`rice_theorem_for_trust_iff`).
  * `in_P s` is a property of one statement and `polynomial_bounded` only bounds the free
    field `cost`, so every statement is "in P" (`in_P_all`) and `P_equals_NP` is a theorem
    (`P_equals_NP_holds`); `p_eq_np_is_collapse` (Admitted) is proved, `lemma3_pvsnp_boundary`
    (Admitted) and `collapse_fails_at_boundary` hold vacuously.
  * `lemma2_trust_wall` (Admitted) is false for any trusted system whose `decide` takes both
    values (`lemma2_trust_wall_false`); with `Statement := Bool` such a system exists.
  * No Gödel, Rice or Cook–Levin content survives: the file's objects are not computable
    functions, which those theorems need.
-/
import Mathlib.Logic.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Common

namespace TDLean.AIML.AgentsProofLimits

variable {Statement Proof : Type*} {isTrue : Statement → Prop}

/-- An AI proof system (`AIProofSystem`): arbitrary decision, search, verification and cost
  functions, with the record field `trusts_decide`. -/
structure AIProofSystem (Statement Proof : Type*) (isTrue : Statement → Prop) where
  dec : Statement → Bool
  findProof : Statement → Option Proof
  verify : Proof → Statement → Bool
  cost : Statement → ℕ
  trusts_decide : ∀ s, dec s = true → isTrue s

/-- `trusted` (= `is_trustworthy` = `sound` in the file). -/
def Trusted (A : AIProofSystem Statement Proof isTrue) : Prop :=
  ∀ s, A.dec s = true → isTrue s

/-- Every system is trusted: it is a field of the record. -/
theorem trusted_always (A : AIProofSystem Statement Proof isTrue) : Trusted A :=
  A.trusts_decide

open Classical in
/-- The truth oracle as a proof system: decides exactly the true statements, cost `0`,
  never verifies anything. -/
noncomputable def oracle : AIProofSystem Statement Proof isTrue where
  dec s := decide (isTrue s)
  findProof _ := none
  verify _ _ := false
  cost _ := 0
  trusts_decide _ h := of_decide_eq_true h

theorem oracle_dec (s : Statement) :
    (oracle : AIProofSystem Statement Proof isTrue).dec s = true ↔ isTrue s := by
  classical
  simp [oracle]

/-- **`godel_ceiling` is inconsistent**, whatever the types, the truth predicate and the
  Gödel-sentence map: the oracle is trusted but accepts its true Gödel sentence.
  ORACLE: ai-ml/AIProofLimits.v : godel_ceiling, godel_sentence_AI -/
theorem godel_ceiling_inconsistent (G : AIProofSystem Statement Proof isTrue → Statement) :
    ¬ ∀ A, Trusted A → A.dec (G A) = false ∧ isTrue (G A) := fun h => by
  obtain ⟨hd, ht⟩ := h oracle (trusted_always _)
  rw [(oracle_dec _).2 ht] at hd
  exact Bool.noConfusion hd

/-- **`lemma1_godel_ceiling` is false**: the oracle rejects no true statement.
  ORACLE: ai-ml/AIProofLimits.v : lemma1_godel_ceiling -/
theorem lemma1_godel_ceiling_false :
    ¬ ∀ A : AIProofSystem Statement Proof isTrue, Trusted A →
      ∃ s, isTrue s ∧ A.dec s = false := fun h => by
  obtain ⟨s, ht, hd⟩ := h oracle (trusted_always _)
  rw [(oracle_dec _).2 ht] at hd
  exact Bool.noConfusion hd

/-- **`self_reference_collapse` says exactly "some statement is not true"** (every system is
  trustworthy, so the axiom asks every system to reject something).
  ORACLE: ai-ml/AIProofLimits.v : self_reference_collapse, is_trustworthy -/
theorem self_reference_collapse_iff :
    (∀ A : AIProofSystem Statement Proof isTrue, Trusted A →
        ¬ ∀ s, (A.dec s = true ↔ Trusted A)) ↔ ∃ s, ¬ isTrue s := by
  constructor
  · intro h
    by_contra hall
    push_neg at hall
    refine h ⟨fun _ => true, fun _ => none, fun _ _ => false, fun _ => 0, fun s _ => hall s⟩
      (fun s _ => hall s) fun s => ?_
    exact ⟨fun _ s' _ => hall s', fun _ => rfl⟩
  · rintro ⟨s, hs⟩ A _ hA
    exact hs (A.trusts_decide s ((hA s).2 (trusted_always A)))

/-- **`rice_theorem_for_trust` loses its first disjunct**: it says only that every decider
  rejects some Gödel sentence.
  ORACLE: ai-ml/AIProofLimits.v : rice_theorem_for_trust, trust_decider -/
theorem rice_theorem_for_trust_iff (G : AIProofSystem Statement Proof isTrue → Statement) :
    (∀ D : AIProofSystem Statement Proof isTrue, ∃ A,
        (D.dec (G A) = true ∧ ¬ Trusted A) ∨ (D.dec (G A) = false ∧ Trusted A)) ↔
      ∀ D : AIProofSystem Statement Proof isTrue, ∃ A, D.dec (G A) = false := by
  refine forall_congr' fun D => exists_congr fun A => ?_
  have hT := trusted_always A
  exact ⟨fun h => h.elim (fun h => absurd hT h.2) (fun h => h.1), fun h => Or.inr ⟨h, hT⟩⟩

/-- **`lemma2_trust_wall` (Admitted) is false** for every system whose decision takes both
  values: for any property `prop`, some statement's decision matches `prop A`.
  ORACLE: ai-ml/AIProofLimits.v : lemma2_trust_wall -/
theorem lemma2_trust_wall_false (A : AIProofSystem Statement Proof isTrue)
    {s₁ s₂ : Statement} (h₁ : A.dec s₁ = true) (h₂ : A.dec s₂ = false)
    (prop : AIProofSystem Statement Proof isTrue → Prop) :
    ∃ s, (A.dec s = true ↔ prop A) := by
  by_cases hp : prop A
  · exact ⟨s₁, by simp [h₁, hp]⟩
  · exact ⟨s₂, by simp [h₂, hp]⟩

/-- The model where `lemma2_trust_wall` fails: `Statement := Bool`, truth `= true`, and the
  system deciding by the identity.
  ORACLE: ai-ml/AIProofLimits.v : lemma2_trust_wall -/
theorem lemma2_trust_wall_counterexample :
    ¬ ∀ A : AIProofSystem Bool Unit (fun b => b = true), Trusted A →
      ∃ prop : AIProofSystem Bool Unit (fun b => b = true) → Prop,
        ¬ ∃ s, (A.dec s = true ↔ prop A) := fun h => by
  let A : AIProofSystem Bool Unit (fun b => b = true) :=
    ⟨id, fun _ => none, fun _ _ => false, fun _ => 0, fun _ h => h⟩
  obtain ⟨prop, hp⟩ := h A (trusted_always A)
  -- no case split on `prop A`: refute it with `s := true`, then use `s := false`
  have hn : ¬ prop A := fun hpA => hp ⟨true, iff_of_true rfl hpA⟩
  exact hp ⟨false, iff_of_false (fun e => Bool.noConfusion e) hn⟩

section Complexity

variable (size : Statement → ℕ)

/-- `polynomial_bounded`: only the free field `cost` is bounded. -/
def PolyBounded (A : AIProofSystem Statement Proof isTrue) : Prop :=
  ∃ k c : ℕ, ∀ s, A.cost s ≤ c * size s ^ k

/-- `in_NP s`. -/
def InNP (s : Statement) : Prop :=
  ∃ A : AIProofSystem Statement Proof isTrue, PolyBounded size A ∧
    (isTrue s ↔ ∃ p, A.verify p s = true)

/-- `in_P s`. -/
def InP (s : Statement) : Prop :=
  ∃ A : AIProofSystem Statement Proof isTrue, PolyBounded size A ∧ (isTrue s ↔ A.dec s = true)

/-- `verify_collapses_to_decide`. -/
def Collapses (A : AIProofSystem Statement Proof isTrue) : Prop :=
  ∀ s, (∃ p, A.verify p s = true) ↔ A.dec s = true

theorem oracle_polyBounded :
    PolyBounded size (oracle : AIProofSystem Statement Proof isTrue) :=
  ⟨0, 0, fun _ => Nat.le_refl _⟩

/-- **Every statement is "in P"** (the oracle decides it at cost `0`).
  ORACLE: ai-ml/AIProofLimits.v : in_P -/
theorem in_P_all (s : Statement) : InP (Proof := Proof) (isTrue := isTrue) size s :=
  ⟨oracle, oracle_polyBounded size, (oracle_dec s).symm⟩

/-- **`P_equals_NP` (the file's definition) is a theorem.**
  ORACLE: ai-ml/AIProofLimits.v : P_equals_NP -/
theorem P_equals_NP_holds :
    ∀ s, InNP (Proof := Proof) (isTrue := isTrue) size s →
      InP (Proof := Proof) (isTrue := isTrue) size s :=
  fun s _ => in_P_all size s

/-- **`p_eq_np_is_collapse` (Admitted) is provable**: both sides hold (the right side via
  the system that decides and verifies nothing).
  ORACLE: ai-ml/AIProofLimits.v : p_eq_np_is_collapse -/
theorem p_eq_np_is_collapse :
    (∀ s, InNP (Proof := Proof) (isTrue := isTrue) size s →
        InP (Proof := Proof) (isTrue := isTrue) size s) ↔
      ∀ s, InNP (Proof := Proof) (isTrue := isTrue) size s →
        ∃ A : AIProofSystem Statement Proof isTrue, Collapses A ∧ PolyBounded size A := by
  refine iff_of_true (P_equals_NP_holds size) fun _ _ => ?_
  refine ⟨⟨fun _ => false, fun _ => none, fun _ _ => false, fun _ => 0,
    fun _ h => Bool.noConfusion h⟩, fun _ => ?_, ⟨0, 0, fun _ => Nat.le_refl _⟩⟩
  simp

/-- **`lemma3_pvsnp_boundary` (Admitted) and `collapse_fails_at_boundary` hold vacuously**:
  their hypothesis `¬ P_equals_NP` is refutable.
  ORACLE: ai-ml/AIProofLimits.v : lemma3_pvsnp_boundary, collapse_fails_at_boundary -/
theorem not_P_ne_NP :
    ¬ ¬ ∀ s, InNP (Proof := Proof) (isTrue := isTrue) size s →
      InP (Proof := Proof) (isTrue := isTrue) size s :=
  fun h => h (P_equals_NP_holds size)

/-- **The main theorem `trusted_computing_ceiling` holds iff no statement is true.** If
  some statement `s` is true, the oracle is complete, sound, polynomial and self-trusting
  (`s` witnesses self-trust).
  ORACLE: ai-ml/AIProofLimits.v : trusted_computing_ceiling, complete, sound,
  self_trusting -/
theorem trusted_computing_ceiling_iff :
    (¬ ∃ A : AIProofSystem Statement Proof isTrue,
        (∀ s, isTrue s → A.dec s = true) ∧ Trusted A ∧ PolyBounded size A ∧
          ∃ s, (A.dec s = true ↔ Trusted A)) ↔ ∀ s, ¬ isTrue s := by
  constructor
  · intro h s hs
    refine h ⟨oracle, fun s => (oracle_dec s).2, trusted_always _, oracle_polyBounded size,
      s, ?_⟩
    exact iff_of_true ((oracle_dec s).2 hs) (trusted_always _)
  · rintro h ⟨A, -, -, -, s, hs⟩
    exact h s (A.trusts_decide s (hs.2 (trusted_always A)))

end Complexity

end TDLean.AIML.AgentsProofLimits
