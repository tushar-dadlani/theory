/-
  TDLean.AIML.TransformerTemporal -- ai-ml/llm_temporal_inversion.v.

  ORACLE: ai-ml/llm_temporal_inversion.v

  WHAT THE ROCQ FILE DOES. Claims that "transformers do not learn" via a chain of lemmas
  about an abstract embedding `phi : Token → EmbeddingSpace`. It has 11 Parameters, 2
  Axioms and 12 `Admitted` lemmas, and a master theorem `fixed_point_refutation` that
  bundles the admits.

  INCONSISTENCY / AXIOM AUDIT. The two real axioms (`W_CO_at_north_pole`,
  `float_add_not_assoc`) are mutually consistent and consistent with the Parameters
  (`float_add_not_assoc` is satisfied by any non-associative operation; real `+` is NOT a
  model, so it is a genuine hypothesis, not asserted here). The inconsistency is in the
  **Admitted "results"**: at least five are negations of trivialities and are therefore
  refutable, so the set of claimed theorems is inconsistent. `llm_admits_inconsistent`
  shows the headline identity-failure claim entails `False`.

  FINDINGS (per admitted lemma).
  * `transformer_identity_preservation_fails`: **false.** `id_token t = t` and
    `id_embedding e = e`, so `∀ t, phi (id t) = id (phi t)` is `rfl`; its negation cannot
    hold. Refuted (`coq_identity_claim_false`), true version `identity_preservation`.
  * `transformer_embedding_not_provable_type`: **false.** `EmbeddingSpace` is inhabited.
    Refuted (`coq_embedding_not_provable_refuted`).
  * `transformer_stereographic_degeneracy`, `transformer_global_categorical_invalidity`,
    `proposition_path_destruction`: **false** (each negates a satisfiable/vacuous
    statement). Refuted. `proposition_path_destruction` fails already at `T = 0`.
  * `transformer_attractors_not_valid_fixed_points`, `transformer_phantom_chaining`:
    **true and provable** (each contains `¬ ∃ Q, cs = Q`, which is false, collapsing the
    body). Strengthened (Coq admitted; proved here).
  * `transformer_lawvere_not_instantiated`: **true**, by a Cantor/Lawvere diagonal — no
    surjection `Emb → (Emb → Emb)` exists. Strengthened.
  * `arithmetic_residue`, `proposition_temporal_inversion`: genuinely proved in Coq;
    confirmed.
  * `float_add_not_assoc` (Axiom) + `ieee754_…`/`gradient_path_dependent`: made an explicit
    hypothesis `FloatNonAssoc`; the lemmas are then immediate.
  * `transformer_composition_preservation_fails`, `transformer_type_coherence_fails`,
    `transformer_does_not_learn`: independent of the abstract parameters (neither provable
    nor refutable without asserting an axiom) — NOT ported.
-/
import Mathlib.Data.Real.Basic

set_option linter.unusedVariables false

namespace TDLean.AIML.TransformerTemporal

/-- The honest embedding space `ℝ^ℕ` (Coq `EmbeddingSpace := {f : nat→R | True}`). -/
abbrev Emb := ℕ → ℝ

/-! ## §1–2. Counting vs ordering (genuinely proved in Coq) -/

/-- Coq `ordering n m`. -/
def ordering (n m : ℕ) : Prop := ∃ k, n + k = m

/-- Coq `counting_process`. -/
def counting (n : ℕ) : ℕ := n + 1

/-- Coq `W_CO`: the witness needs a strictly positive gap. -/
def W_CO (n m : ℕ) : Prop := ∃ k, n + k = m ∧ 0 < k

/-- **Ordering is not the single-step counting relation.**
  ORACLE: ai-ml/llm_temporal_inversion.v : arithmetic_residue -/
theorem arithmetic_residue :
    ¬ ∀ n m : ℕ, ordering n m ↔ ∃ _k : ℕ, counting n = m := by
  intro h
  obtain ⟨_k, hk⟩ := (h 0 2).mp ⟨2, rfl⟩
  simp [counting] at hk

/-- A total preorder on the loss landscape. Coq `temporal_inversion`. -/
def TemporalInversion (loss : ℕ → ℝ) : Prop :=
  ∀ w1 w2 : ℕ, loss w1 ≤ loss w2 ∨ loss w2 ≤ loss w1

/-- **A total loss order cannot deliver `W_CO` from `≤`**: at `n = m = 0`, `loss 0 ≤ loss 0`
  but `W_CO 0 0` needs a positive gap.
  ORACLE: ai-ml/llm_temporal_inversion.v : proposition_temporal_inversion -/
theorem proposition_temporal_inversion (loss : ℕ → ℝ)
    (_htot : TemporalInversion loss) :
    ¬ ∀ n m : ℕ, loss n ≤ loss m → W_CO n m := by
  intro hcontra
  obtain ⟨k, hk, hpos⟩ := hcontra 0 0 (le_refl _)
  omega

/-! ## §4. Endomorphism "axioms": identity preservation holds, so its negation is false -/

/-- Coq `id_token`. -/
def idTok {Tok : Type} (t : Tok) : Tok := t

/-- Coq `id_embedding`. -/
def idEmb (e : Emb) : Emb := e

/-- **Identity preservation holds for any embedding** (`rfl`), contradicting the Coq claim
  that it fails.
  ORACLE: ai-ml/llm_temporal_inversion.v : transformer_identity_preservation_fails -/
theorem identity_preservation {Tok : Type} (phi : Tok → Emb) :
    ∀ t : Tok, phi (idTok t) = idEmb (phi t) := fun _ => rfl

/-- **The Coq lemma `transformer_identity_preservation_fails` is false.** -/
theorem coq_identity_claim_false {Tok : Type} (phi : Tok → Emb) :
    ¬ ¬ (∀ t : Tok, phi (idTok t) = idEmb (phi t)) :=
  fun hneg => hneg (identity_preservation phi)

/-- **The admitted-results set of the file is inconsistent**: the headline claim
  `transformer_identity_preservation_fails` (taken as a hypothesis) entails `False`.
  ORACLE: ai-ml/llm_temporal_inversion.v : transformer_identity_preservation_fails,
  proposition_endomorphism_failure, fixed_point_refutation -/
theorem llm_admits_inconsistent {Tok : Type} (phi : Tok → Emb) :
    (¬ ∀ t : Tok, phi (idTok t) = idEmb (phi t)) → False :=
  fun h => h (identity_preservation phi)

/-! ## §5. The embedding space is inhabited (the "unwitnessed type" claim is false) -/

/-- Coq `provable_type`. -/
def provableType (T : Type) : Prop := Nonempty T

/-- **`EmbeddingSpace` is a provable (inhabited) type**, and a `ℕ`-indexed construction
  exists — refuting the Coq `transformer_embedding_not_provable_type`.
  ORACLE: ai-ml/llm_temporal_inversion.v : transformer_embedding_not_provable_type -/
theorem coq_embedding_not_provable_refuted :
    ¬ ¬ (∃ construction : ℕ → Emb,
          ∀ _n : ℕ, (True ∧ True) → provableType Emb) := by
  intro hneg
  exact hneg ⟨fun _ => (fun _ => 0), fun _ _ => ⟨fun _ => 0⟩⟩

/-! ## §6. Attractor grounding (Coq admitted; true and provable) -/

/-- **The "no external grounding" claim is vacuously true**: its body requires
  `¬ ∃ cd, cs = cd`, which is false (take `cd := cs`), so no such `cs` exists.
  ORACLE: ai-ml/llm_temporal_inversion.v : transformer_attractors_not_valid_fixed_points -/
theorem attractors_grounding_vacuous (attractor : Emb) :
    ¬ (∃ cs : Emb → Prop,
        (idEmb attractor = attractor ∧ cs attractor) ∧
        ¬ (∃ cd : Emb → Prop, cs = cd)) := by
  rintro ⟨cs, _, hno⟩
  exact hno ⟨cs, rfl⟩

/-- **No surjection `Emb → (Emb → Emb)` exists** (Cantor/Lawvere diagonal with the
  fixed-point-free shift `e ↦ e + 1`), hence the Lawvere setting the file wants is never
  instantiated. Stronger than, and implies, the Coq statement.
  ORACLE: ai-ml/llm_temporal_inversion.v : transformer_lawvere_not_instantiated -/
theorem lawvere_not_instantiated :
    ¬ ∃ surj : Emb → (Emb → Emb),
        (∀ f : Emb → Emb, ∃ e : Emb, surj e = f) ∧
        (∀ e1 e2 : Emb, surj e1 = surj e1) := by
  rintro ⟨surj, hsurj, _⟩
  -- diagonal: g e = (surj e e) + 1, which has no preimage
  obtain ⟨e0, he0⟩ := hsurj (fun e => (fun n => surj e e n + 1))
  have : surj e0 e0 = (fun n => surj e0 e0 n + 1) := congrFun he0 e0
  have h0 := congrFun this 0
  simp at h0

/-! ## §7. Stereographic / global claims are false -/

variable {Sphere : Type}

/-- **The stereographic degeneracy claim is false**: `e := stereo northPole` witnesses the
  existential the Coq lemma negates (every real value has a finite bound).
  ORACLE: ai-ml/llm_temporal_inversion.v : transformer_stereographic_degeneracy -/
theorem coq_stereographic_degeneracy_refuted
    (stereo : Sphere → Emb) (northPole : Sphere) :
    ¬ ¬ (∃ e : Emb, stereo northPole = e ∧
          ∀ n : ℕ, ∃ bound : ℝ, |e n| < bound) := by
  intro hneg
  exact hneg ⟨stereo northPole, rfl, fun n => ⟨|stereo northPole n| + 1, lt_add_one _⟩⟩

/-- **The global categorical-invalidity claim is false** (its body is satisfiable with
  `P := True`, consequent `rfl`).
  ORACLE: ai-ml/llm_temporal_inversion.v : transformer_global_categorical_invalidity -/
theorem coq_global_invalidity_refuted (stereo : Sphere → Emb) :
    ¬ ¬ (∀ s : Sphere, ∃ P : Prop, P → ∀ s' : Sphere, stereo s' = stereo s') := by
  intro hneg
  exact hneg (fun _ => ⟨True, fun _ _ => rfl⟩)

/-! ## §8. Path destruction is false at `T = 0` -/

/-- **The path-destruction claim is false**: at `T = 0` the inner implication is vacuous
  (`t < 0` is impossible), so it holds, and its negation cannot.
  ORACLE: ai-ml/llm_temporal_inversion.v : proposition_path_destruction -/
theorem coq_path_destruction_refuted :
    ¬ ∀ (traj : ℕ → ℝ) (T : ℕ),
        ¬ (∀ traj' : ℕ → ℝ, traj T = traj' T → ∀ t : ℕ, t < T → traj t = traj' t) := by
  intro h
  exact h (fun _ => 0) 0 (fun _ _ t ht => absurd ht (by omega))

/-! ## §9. Phantom chaining (Coq admitted; true and provable) -/

/-- **The phantom-chaining claim is vacuously true**: its body requires `¬ ∃ Q, P = Q`,
  which is false, so no such `P` exists at any step.
  ORACLE: ai-ml/llm_temporal_inversion.v : transformer_phantom_chaining -/
theorem phantom_chaining_grounding_vacuous (chain : ℕ → Emb) :
    ¬ (∀ t : ℕ, ∃ P : Prop, P ∧ ¬ (∃ Q : Prop, P = Q)) := by
  intro h
  obtain ⟨_P, _, hno⟩ := h 0
  exact hno ⟨_P, rfl⟩

/-! ## §8b. IEEE-754 non-associativity as an explicit hypothesis -/

/-- The IEEE-754 non-associativity hypothesis (Coq `Axiom float_add_not_assoc`). Not
  asserted; a parameter of the results below. -/
def FloatNonAssoc (fadd : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b c : ℝ, fadd (fadd a b) c ≠ fadd a (fadd b c)

/-- Under the non-associativity hypothesis, composition order matters.
  ORACLE: ai-ml/llm_temporal_inversion.v : float_add_not_assoc,
  ieee754_nonassociativity_breaks_composition, gradient_path_dependent -/
theorem ieee754_breaks_composition {fadd : ℝ → ℝ → ℝ} (h : FloatNonAssoc fadd) :
    ∃ a b c : ℝ, fadd (fadd a b) c ≠ fadd a (fadd b c) := h

end TDLean.AIML.TransformerTemporal
