/-
  TDLean.Category.ConstructiveReword -- constructive counterparts (step 2 of
  `docs/constructive/README.md`) of the `Category.CoqCover2` results whose *statement* is
  classical: `chi_algebra`, `lawvere_diag_facts`, `goal_facts`, `TOPOS_PROVER_MASTER`,
  `negation_has_gap`.

  The originals stay as they are. Findings:
  * `chi_algebra`'s De Morgan law `¬(P ∧ Q) = ¬P ∨ ¬Q` holds when `P` is decidable; the
    universal law implies weak excluded middle `¬R ∨ ¬¬R` (`chi_algebra_implies_wem`).
  * `lawvere_diag_facts` needs `phi t t` decidable on the diagonal; the universal statement is
    double-negation elimination (`lawvere_diag_facts_implies_dne`).
  * `goal_facts` / `TOPOS_PROVER_MASTER`: `¬ ∀ → ∃ ¬` holds for a decidable `chi` on a token
    type with an explicit enumeration (`goal_facts_dec`); without hypotheses only `¬ goalProved
    g ↔ ¬ ∀ t, g.chi t` remains (`goal_facts_weak`; even `¬¬ ∃ ¬` would be double-negation
    shift). Over `Bool` tokens the original form implies weak excluded middle
    (`goal_facts_implies_wem`).
  * `negation_has_gap` is **constructive as stated** (`negation_has_gap_constructive`): take
    the space `fun t => t = tneg ∨ chi t` instead of the full one; then uniqueness of the gap
    needs no stable equality. The step 1 reclassification of this row was too pessimistic.
-/
import TDLean.Category.CoqCover2

set_option linter.unusedDecidableInType false

namespace TDLean.Category.ConstructiveReword

open TDLean.Category.CoqCover2

variable {Token : Type*}

/-- Counterpart of `chi_algebra` (dec-hyp): the De Morgan law for `chiMeet` assumes `P`
  decidable pointwise; the other seven identities are unchanged. -/
theorem chi_algebra_dec :
    chiCompl (chiFull (Token := Token)) = chiEmpty ∧
    chiCompl (chiEmpty (Token := Token)) = chiFull ∧
    (∀ P Q : Token → Prop, (∀ t, P t ∨ ¬ P t) →
      chiCompl (chiMeet P Q) = chiJoin (chiCompl P) (chiCompl Q)) ∧
    (∀ P Q : Token → Prop, chiCompl (chiJoin P Q) = chiMeet (chiCompl P) (chiCompl Q)) ∧
    (∀ P : Token → Prop, chiMeet P chiFull = P) ∧
    (∀ P : Token → Prop, chiMeet P chiEmpty = chiEmpty) ∧
    (∀ P : Token → Prop, chiJoin P chiEmpty = P) ∧
    (∀ P : Token → Prop, chiJoin P chiFull = chiFull) := by
  refine ⟨funext fun _ => propext ⟨fun h => h trivial, False.elim⟩,
    funext fun _ => propext ⟨fun _ => trivial, fun _ h => h⟩,
    fun P Q hem => funext fun t => propext ⟨fun h => ?_, fun h hpq => ?_⟩,
    fun P Q => funext fun t => propext ⟨fun h => ⟨fun hp => h (Or.inl hp),
      fun hq => h (Or.inr hq)⟩, fun h hpq => hpq.elim h.1 h.2⟩,
    fun P => funext fun t => propext ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩,
    fun P => funext fun t => propext ⟨fun h => h.2, False.elim⟩,
    fun P => funext fun t => propext ⟨fun h => h.elim id False.elim, Or.inl⟩,
    fun P => funext fun t => propext ⟨fun _ => trivial, fun _ => Or.inr trivial⟩⟩
  · rcases hem t with hp | hp
    · exact Or.inr fun hq => h ⟨hp, hq⟩
    · exact Or.inl hp
  · rcases h with h | h
    · exact h hpq.1
    · exact h hpq.2

/-- **The hypothesis is necessary**: the universal De Morgan law of `chi_algebra`, at any
  inhabited token type, gives weak excluded middle. -/
theorem chi_algebra_implies_wem
    (H : ∀ P Q : Token → Prop, chiCompl (chiMeet P Q) = chiJoin (chiCompl P) (chiCompl Q))
    (t₀ : Token) (R : Prop) : ¬ R ∨ ¬ ¬ R := by
  have e := congrFun (H (fun _ => R) (fun _ => ¬ R)) t₀
  have h : chiCompl (chiMeet (fun _ => R) (fun _ => ¬ R)) t₀ := fun hr => hr.2 hr.1
  rw [e] at h
  exact h

/-- Counterpart of `lawvere_diag_facts` (dec-hyp): the two equivalences assume `phi t t`
  decidable on the diagonal. -/
theorem lawvere_diag_facts_dec :
    (∀ phi : Token → Token → Prop, (∀ t, phi t t ∨ ¬ phi t t) →
      (toposProved phi ↔ ∀ t, ¬ lawvereDiag phi t)) ∧
    toposProved (fun _ _ : Token => True) ∧
    (∀ (phi : Token → Token → Prop) t, ¬ phi t t → lawvereDiag phi t) ∧
    (∀ (phi : Token → Token → Prop) t, ¬ phi t t → ¬ toposProved phi) ∧
    (∀ phi : Token → Token → Prop, (∀ t, phi t t ∨ ¬ phi t t) →
      (toposProved phi ↔ ¬ ∃ t, lawvereDiag phi t)) := by
  refine ⟨fun phi hem => ⟨fun h t ht => ht (h t), fun h t => (hem t).elim id fun hn =>
      absurd hn (h t)⟩, fun _ => trivial, fun _ _ h => h, fun _ t h hall => h (hall t),
    fun phi hem => ⟨fun h ⟨t, ht⟩ => ht (h t), fun h t => (hem t).elim id fun hn =>
      absurd ⟨t, hn⟩ h⟩⟩

/-- **The hypothesis is necessary**: the first equivalence of `lawvere_diag_facts` for every
  `phi`, at any inhabited token type, is double-negation elimination. -/
theorem lawvere_diag_facts_implies_dne
    (H : ∀ phi : Token → Token → Prop, toposProved phi ↔ ∀ t, ¬ lawvereDiag phi t)
    (t₀ : Token) (R : Prop) (hnn : ¬ ¬ R) : R :=
  (H fun _ _ => R).2 (fun _ => hnn) t₀

/-- Weak form of `goal_facts` (no hypothesis): the second clause only as `¬ ∀`. -/
theorem goal_facts_weak (g : ToposProofGoal Token) :
    (goalProved g ↔ ∀ t, g.chi t) ∧ (¬ goalProved g ↔ ¬ ∀ t, g.chi t) ∧
    ((∀ t, g.chi t) → goalProved g) := by
  have key : goalProved g ↔ ∀ t, g.chi t :=
    ⟨fun h t => (g.phi_from_chi t t).1 (h t), fun h t => (g.phi_from_chi t t).2 (h t)⟩
  exact ⟨key, not_congr key, key.2⟩

/-- Search a list for a point where a decidable predicate fails. -/
theorem exists_not_of_list {p : Token → Prop} [DecidablePred p] :
    ∀ l : List Token, (¬ ∀ t ∈ l, p t) → ∃ t, ¬ p t
  | [], h => absurd (fun _ ht => absurd ht List.not_mem_nil) h
  | a :: l, h =>
    if ha : p a then
      exists_not_of_list l fun hl => h fun t ht =>
        (List.mem_cons.1 ht).elim (fun e => e ▸ ha) (hl t)
    else ⟨a, ha⟩

/-- Counterpart of `goal_facts` (dec-hyp): tokens listed by an explicit enumeration and
  `g.chi` decidable; then `¬ goalProved g → ∃ t, ¬ g.chi t` as in the original. -/
theorem goal_facts_dec (g : ToposProofGoal Token) [DecidablePred g.chi] (l : List Token)
    (hl : ∀ t, t ∈ l) :
    (goalProved g ↔ ∀ t, g.chi t) ∧ (¬ goalProved g → ∃ t, ¬ g.chi t) ∧
    ((∀ t, g.chi t) → goalProved g) := by
  obtain ⟨key, -, k2⟩ := goal_facts_weak g
  exact ⟨key, fun h => exists_not_of_list l fun hall => h (key.2 fun t => hall t (hl t)), k2⟩

/-- **The original form is not constructive**: `goal_facts`' second clause for all goals over
  `Bool` tokens gives weak excluded middle. -/
theorem goal_facts_implies_wem
    (H : ∀ g : ToposProofGoal Bool, ¬ goalProved g → ∃ t, ¬ g.chi t) (R : Prop) :
    ¬ R ∨ ¬ ¬ R := by
  obtain ⟨t, ht⟩ := H (goalOf fun b => cond b R (¬ R)) fun h => (h false) (h true)
  cases t with
  | true => exact Or.inl ht
  | false => exact Or.inr ht

/-- Counterpart of `TOPOS_PROVER_MASTER` (dec-hyp in the third clause: an explicit list of
  the tokens and `g.chi` decidable). -/
theorem TOPOS_PROVER_MASTER_dec (l : List Token) (hl : ∀ t, t ∈ l) :
    (∀ g : ToposProofGoal Token, goalProved g → ∀ t, g.chi t) ∧
    (∀ g : ToposProofGoal Token, (∀ t, g.chi t) → goalProved g) ∧
    (∀ g : ToposProofGoal Token, DecidablePred g.chi → ¬ goalProved g → ∃ t, ¬ g.chi t) ∧
    (∀ P Q : Token → Prop, (∀ t, P t ↔ Q t) → P = Q) ∧
    (∀ (A B C : Type) (f : A → B → C), Function.curry (Function.uncurry f) = f) ∧
    (∀ g : ToposProofGoal Token, goalProved g → ¬ ∃ t, lawvereDiag g.phi t) :=
  ⟨fun g => (goal_facts_weak g).1.1, fun g => (goal_facts_weak g).2.2,
    fun g _ => (goal_facts_dec g l hl).2.1,
    fun _ _ h => funext fun x => propext (h x), fun _ _ _ _ => rfl,
    fun _ h ⟨t, ht⟩ => ht (h t)⟩

/-- Counterpart of `negation_has_gap`: **the same statement**, choice-free. The gap structure
  uses the space `t = tneg ∨ chi t`, so uniqueness of the gap is immediate. -/
theorem negation_has_gap_constructive (chi : Token → Prop) (tneg : Token) (hf : ¬ chi tneg)
    (_hagree : ∀ t, t ≠ tneg → chi t) :
    ∃ g : TokenGap Token, g.gap = tneg ∧ ¬ goalProved (goalOf chi) :=
  ⟨{ space := fun t => t = tneg ∨ chi t, subspace := chi, gap := tneg, in_space := Or.inl rfl,
     not_in_sub := hf,
     agree := fun _ h => ⟨Or.inr, fun h' => h'.elim (fun e => absurd e h) id⟩,
     unique := fun _ hs hn => hs.elim id fun h => absurd h hn },
   rfl, fun h => hf (h tneg)⟩

end TDLean.Category.ConstructiveReword
