/-
  TDLean.Category.CoqCover2 -- the unnamed results of `category-topos/ToposProver.v`
  (phase 2 of the Coq migration: every Coq result gets a checked or recorded outcome).

  The file is propositional logic on predicates `Token → Prop` ("characteristic maps"),
  parametrised by an arbitrary `Token` type. Everything is ported here in that generality.
  Honest reading:
  * "subobject classifier" = funext + propext; `pullback chi := chi` (the identity, so
    `pullback_*` are `rfl`; NOT-PORTED); `curry_adj`/`uncurry_adj` are mathlib's
    `Function.curry`/`Function.uncurry`.
  * The "five language theorems" are about uninterpreted `Variable`s: `goldbach_chi_consistent`
    and `rh_topos_proved` conclude their own hypothesis (NOT-PORTED), `pneqnp_topos` says two
    predicates that differ at a point are different (`preds_ne_of_witness`; it has nothing to
    do with P vs NP), `critical_line_fixed_point` is double-negation elimination for a
    decidable predicate (nothing about ζ).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `CategoryWave1`.
-/
import Mathlib.Logic.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Category.CoqCover2

/-! ### Part 0, 1 -/

/-- ORACLE: category-topos/ToposProver.v : Sym3 -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym3 :=
  ⟨Sym3.enumList, fun x => List.mem_of_getElem? (Sym3.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: category-topos/ToposProver.v : axis -/
def axis : Sym3 → ℕ | .I => 0 | .F => 1 | .N => 2

/-- ORACLE: category-topos/ToposProver.v : sym3_exhaustive diagonal_is_midpoint -/
theorem sym3_facts : (∀ s : Sym3, s = .I ∨ s = .N ∨ s = .F) ∧ axis .F = 1 := by decide

/-- ORACLE: category-topos/ToposProver.v : omega_values_distinct -/
theorem omega_values_distinct : (True : Prop) ≠ False := fun h => cast h trivial

/-- ORACLE: category-topos/ToposProver.v : subobject_classifier_ext charmap_ext -/
theorem subobject_classifier_ext (X : Type*) (P Q : X → Prop) (h : ∀ x, P x ↔ Q x) : P = Q :=
  funext fun x => propext (h x)

section Token

variable {Token : Type*}

/-! ### Part 2: token gaps -/

/-- ORACLE: category-topos/ToposProver.v : chi_full -/
def chiFull : Token → Prop := fun _ => True
/-- ORACLE: category-topos/ToposProver.v : chi_empty -/
def chiEmpty : Token → Prop := fun _ => False

/-- ORACLE: category-topos/ToposProver.v : TokenGap -/
structure TokenGap (Token : Type*) where
  space : Token → Prop
  subspace : Token → Prop
  gap : Token
  in_space : space gap
  not_in_sub : ¬ subspace gap
  agree : ∀ t, t ≠ gap → (subspace t ↔ space t)
  unique : ∀ t, space t → ¬ subspace t → t = gap

/-- ORACLE: category-topos/ToposProver.v : gap_is_unique_disagreement non_gap_agree non_gap_in_full_space -/
theorem tokenGap_facts (g : TokenGap Token) :
    (∀ t, g.space t → ¬ g.subspace t → t = g.gap) ∧
    (∀ t, t ≠ g.gap → (g.subspace t ↔ g.space t)) ∧
    (∀ t, t ≠ g.gap → g.space t → g.subspace t) :=
  ⟨g.unique, g.agree, fun t h hs => (g.agree t h).2 hs⟩

/-! ### Part 3: the algebra of characteristic maps -/

/-- ORACLE: category-topos/ToposProver.v : chi_meet -/
def chiMeet (P Q : Token → Prop) : Token → Prop := fun t => P t ∧ Q t
/-- ORACLE: category-topos/ToposProver.v : chi_join -/
def chiJoin (P Q : Token → Prop) : Token → Prop := fun t => P t ∨ Q t
/-- ORACLE: category-topos/ToposProver.v : chi_complement -/
def chiCompl (P : Token → Prop) : Token → Prop := fun t => ¬ P t

/-- Complements of full/empty, De Morgan, unit and zero laws.
  ORACLE: category-topos/ToposProver.v : complement_full_is_empty complement_empty_is_full demorgan_meet demorgan_join meet_full_r meet_empty_r join_empty_r join_full_r -/
theorem chi_algebra :
    chiCompl (chiFull (Token := Token)) = chiEmpty ∧ chiCompl (chiEmpty (Token := Token)) = chiFull ∧
    (∀ P Q : Token → Prop, chiCompl (chiMeet P Q) = chiJoin (chiCompl P) (chiCompl Q)) ∧
    (∀ P Q : Token → Prop, chiCompl (chiJoin P Q) = chiMeet (chiCompl P) (chiCompl Q)) ∧
    (∀ P : Token → Prop, chiMeet P chiFull = P) ∧ (∀ P : Token → Prop, chiMeet P chiEmpty = chiEmpty) ∧
    (∀ P : Token → Prop, chiJoin P chiEmpty = P) ∧ (∀ P : Token → Prop, chiJoin P chiFull = chiFull) := by
  refine ⟨?_, ?_, fun P Q => ?_, fun P Q => ?_, fun P => ?_, fun P => ?_, fun P => ?_, fun P => ?_⟩ <;>
    funext t <;> apply propext <;> simp only [chiCompl, chiFull, chiEmpty, chiMeet, chiJoin] <;> tauto

/-- ORACLE: category-topos/ToposProver.v : complement_involutive critical_line_fixed_point -/
theorem complement_involutive (P : Token → Prop) (hem : ∀ t, P t ∨ ¬ P t) :
    chiCompl (chiCompl P) = P := by
  funext t; apply propext
  rcases hem t with h | h
  · exact iff_of_true (fun hn => hn h) h
  · exact ⟨fun hnn => absurd h hnn, fun hp => absurd hp h⟩

/-! ### Part 4: the Lawvere diagonal -/

/-- ORACLE: category-topos/ToposProver.v : lawvere_diag -/
def lawvereDiag (phi : Token → Token → Prop) : Token → Prop := fun t => ¬ phi t t
/-- ORACLE: category-topos/ToposProver.v : topos_proved -/
def toposProved (phi : Token → Token → Prop) : Prop := ∀ t, phi t t

/-- ORACLE: category-topos/ToposProver.v : proved_iff_no_obstruction full_phi_proved negation_creates_obstruction negation_makes_open zero_loss_iff_proved -/
theorem lawvere_diag_facts :
    (∀ phi : Token → Token → Prop, toposProved phi ↔ ∀ t, ¬ lawvereDiag phi t) ∧
    toposProved (fun _ _ : Token => True) ∧
    (∀ (phi : Token → Token → Prop) t, ¬ phi t t → lawvereDiag phi t) ∧
    (∀ (phi : Token → Token → Prop) t, ¬ phi t t → ¬ toposProved phi) ∧
    (∀ phi : Token → Token → Prop, toposProved phi ↔ ¬ ∃ t, lawvereDiag phi t) := by
  refine ⟨fun phi => ⟨fun h t ht => ht (h t), fun h t => Classical.not_not.1 (h t)⟩,
    fun _ => trivial, fun _ _ h => h, fun _ t h hall => h (hall t), fun phi => ⟨?_, ?_⟩⟩
  · exact fun h ⟨t, ht⟩ => ht (h t)
  · exact fun h t => Classical.not_not.1 fun ht => h ⟨t, ht⟩

/-! ### Part 5, 6: pullback (the identity), curry/uncurry, `meet_fold` -/

/-- ORACLE: category-topos/ToposProver.v : full_chi_eq_full_map -/
theorem full_chi_eq_full_map (chi : Token → Prop) (h : ∀ t, chi t) : chi = chiFull :=
  funext fun t => propext ⟨fun _ => trivial, fun _ => h t⟩

/-- `curry_adj`/`uncurry_adj` are `Function.curry`/`Function.uncurry`.
  ORACLE: category-topos/ToposProver.v : curry_uncurry_adj uncurry_curry_adj -/
theorem curry_uncurry_adj (A B C : Type*) :
    (∀ f : A → B → C, Function.curry (Function.uncurry f) = f) ∧
    (∀ f : A × B → C, Function.uncurry (Function.curry f) = f) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- ORACLE: category-topos/ToposProver.v : meet_fold (its third clause `p :: rest` only fires
  for `rest ≠ []`, written here as `p :: q :: rest`) -/
def meetFold : List (Token → Prop) → Token → Prop
  | [] => chiFull
  | [p] => p
  | p :: q :: rest => chiMeet p (meetFold (q :: rest))

/-- ORACLE: category-topos/ToposProver.v : in_meet_fold -/
theorem in_meet_fold : ∀ (maps : List (Token → Prop)) (t : Token),
    meetFold maps t ↔ ∀ chi ∈ maps, chi t
  | [], t => by simp [meetFold, chiFull]
  | [p], t => by simp [meetFold]
  | p :: q :: rest, t => by
    have ih := in_meet_fold (q :: rest) t
    rw [show meetFold (p :: q :: rest) t = (p t ∧ meetFold (q :: rest) t) from rfl, ih]
    simp

/-- ORACLE: category-topos/ToposProver.v : meet_fold_singleton forall_full meet_fold_all_full -/
theorem meet_fold_facts :
    (∀ P : Token → Prop, meetFold [P] = P) ∧
    (∀ (maps : List (Token → Prop)) (t : Token), (∀ _chi ∈ maps, chiFull t) →
      ∀ chi ∈ List.replicate maps.length chiFull, chi t) ∧
    (∀ (n : ℕ) (t : Token), meetFold (List.replicate n chiFull) t) := by
  refine ⟨fun _ => rfl, fun maps t _ chi hc => ?_, fun n t => ?_⟩
  · rw [List.eq_of_mem_replicate hc]; trivial
  · rw [in_meet_fold]; intro chi hc; rw [List.eq_of_mem_replicate hc]; trivial

/-! ### Part 7, 8: proof goals and token gaps -/

/-- ORACLE: category-topos/ToposProver.v : ToposProofGoal -/
structure ToposProofGoal (Token : Type*) where
  chi : Token → Prop
  phi : Token → Token → Prop
  phi_from_chi : ∀ i j, phi i j ↔ chi i

/-- ORACLE: category-topos/ToposProver.v : goal_proved -/
def goalProved (g : ToposProofGoal Token) : Prop := toposProved g.phi

/-- ORACLE: category-topos/ToposProver.v : goal_proved_iff_chi_full not_proved_implies_vanishing full_chi_always_proved -/
theorem goal_facts (g : ToposProofGoal Token) :
    (goalProved g ↔ ∀ t, g.chi t) ∧ (¬ goalProved g → ∃ t, ¬ g.chi t) ∧
    ((∀ t, g.chi t) → goalProved g) := by
  have key : goalProved g ↔ ∀ t, g.chi t :=
    ⟨fun h t => (g.phi_from_chi t t).1 (h t), fun h t => (g.phi_from_chi t t).2 (h t)⟩
  exact ⟨key, fun h => Classical.not_forall.1 (mt key.2 h), key.2⟩

/-- ORACLE: category-topos/ToposProver.v : gap_token_is_obstruction gap_makes_sentence_open -/
theorem gap_obstruction (g : TokenGap Token) :
    lawvereDiag (fun i _ => g.subspace i) g.gap ∧ ¬ toposProved (fun i _ => g.subspace i) :=
  ⟨g.not_in_sub, fun h => g.not_in_sub (h g.gap)⟩

/-- The goal of a characteristic map (`mkGoal chi (fun i _ => chi i) _`). -/
def goalOf (chi : Token → Prop) : ToposProofGoal Token := ⟨chi, fun i _ => chi i, fun _ _ => Iff.rfl⟩

/-- ORACLE: category-topos/ToposProver.v : existential_proved -/
theorem existential_proved (chi : Token → Prop) (h : ∀ t, chi t) : goalProved (goalOf chi) :=
  fun t => h t

/-- ORACLE: category-topos/ToposProver.v : negation_has_gap -/
theorem negation_has_gap (chi : Token → Prop) (tneg : Token) (hf : ¬ chi tneg)
    (hagree : ∀ t, t ≠ tneg → chi t) :
    ∃ g : TokenGap Token, g.gap = tneg ∧ ¬ goalProved (goalOf chi) :=
  ⟨{ space := chiFull, subspace := chi, gap := tneg, in_space := trivial, not_in_sub := hf,
     agree := fun t h => ⟨fun _ => trivial, fun _ => hagree t h⟩,
     unique := fun t _ hn => Classical.not_not.1 fun hne => hn (hagree t hne) },
   rfl, fun h => hf (h tneg)⟩

/-- `pneqnp_topos`: two predicates that differ at a point are different. (Nothing about
  P vs NP: `on_linear_axis`, `on_diagonal_axis` are uninterpreted section variables.)
  `hardness_is_classifier_gap` is the same statement.
  ORACLE: category-topos/ToposProver.v : pneqnp_topos hardness_is_classifier_gap -/
theorem preds_ne_of_witness (lin diag : Token → Prop) (h : ∃ t, diag t ∧ ¬ lin t) :
    (fun t => lin t) ≠ (fun t => diag t) := by
  obtain ⟨t, hd, hl⟩ := h
  intro heq
  exact hl (Eq.mpr (congrFun heq t) hd)

/-- ORACLE: category-topos/ToposProver.v : TOPOS_PROVER_MASTER -/
theorem TOPOS_PROVER_MASTER :
    (∀ g : ToposProofGoal Token, goalProved g → ∀ t, g.chi t) ∧
    (∀ g : ToposProofGoal Token, (∀ t, g.chi t) → goalProved g) ∧
    (∀ g : ToposProofGoal Token, ¬ goalProved g → ∃ t, ¬ g.chi t) ∧
    (∀ P Q : Token → Prop, (∀ t, P t ↔ Q t) → P = Q) ∧
    (∀ (A B C : Type) (f : A → B → C), Function.curry (Function.uncurry f) = f) ∧
    (∀ g : ToposProofGoal Token, goalProved g → ¬ ∃ t, lawvereDiag g.phi t) :=
  ⟨fun g => (goal_facts g).1.1, fun g => (goal_facts g).2.2, fun g => (goal_facts g).2.1,
    subobject_classifier_ext Token, fun _ _ _ _ => rfl,
    fun _ h ⟨t, ht⟩ => ht (h t)⟩

end Token

end TDLean.Category.CoqCover2
