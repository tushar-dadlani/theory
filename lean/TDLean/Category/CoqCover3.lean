/-
  TDLean.Category.CoqCover3 -- the unnamed results of
  `category-topos/triadic_predicate_algebra.v` (phase 2 of the Coq migration).

  `TVal`, `meet`, `join` are `Lawvere.TVal`, `Lawvere.meet`, `Lawvere.join` (verbatim).
  `Lawvere.meet_join_are_max`: `meet` is `max` on `I < N < F` and `join` is `max` on
  `N < I < F`. The proved laws of the file are one `decide` batch (`tva_table`); its
  Admitted `meet_join_absorption` is false (`meet_join_absorption_false`, from
  `Lawvere.absorption_false`). `compl` is the identity, so the "Boolean failure" lemmas are
  idempotence. The pointwise predicate laws are ported for every domain.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `CategoryWave1`.
-/
import TDLean.Category.Lawvere
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Category.CoqCover3

open TDLean.Category.Lawvere (TVal meet join)

/-- `tval_eq_dec` is the derived `DecidableEq` instance.
  ORACLE: category-topos/triadic_predicate_algebra.v : tval_eq_dec -/
def tval_eq_dec : (a b : TVal) → Decidable (a = b) := inferInstance

/-- ORACLE: category-topos/triadic_predicate_algebra.v : compl -/
def compl (a : TVal) : TVal := a

/-- ORACLE: category-topos/triadic_predicate_algebra.v : h_id -/
def hId (a : TVal) : TVal := a
/-- ORACLE: category-topos/triadic_predicate_algebra.v : h_const -/
def hConst (_ : TVal) : TVal := .F
/-- ORACLE: category-topos/triadic_predicate_algebra.v : h_flat -/
def hFlat : TVal → TVal | .F => .F | _ => .I

/-- The proved laws of Sections 3, 4, 5, 7.
  ORACLE: category-topos/triadic_predicate_algebra.v : join_comm join_assoc F_meet_absorb F_join_absorb I_meet_unit N_join_unit F_compl_fixed all_compl_fixed not_boolean_meet not_boolean_join no_boolean_bottom meet_dist_join join_dist_meet h_id_meet h_const_meet h_flat_meet h_flat_join -/
theorem tva_table :
    (∀ a b, join a b = join b a) ∧ (∀ a b c, join a (join b c) = join (join a b) c) ∧
    (∀ a, meet .F a = .F) ∧ (∀ a, join .F a = .F) ∧ (∀ a, meet .I a = a) ∧
    (∀ a, join .N a = a) ∧ compl .F = .F ∧ (∀ a, compl a = a) ∧
    (∀ a, meet a (compl a) = a) ∧ (∀ a, join a (compl a) = a) ∧
    (¬ ∃ bot : TVal, ∀ a, meet a bot = bot ∧ meet a bot ≠ a) ∧
    (∀ a b c, meet a (join b c) = join (meet a b) (meet a c)) ∧
    (∀ a b c, join a (meet b c) = meet (join a b) (join a c)) ∧
    (∀ a b, hId (meet a b) = meet (hId a) (hId b)) ∧
    (∀ a b, hConst (meet a b) = meet (hConst a) (hConst b)) ∧
    (∀ a b, hFlat (meet a b) = meet (hFlat a) (hFlat b)) ∧
    (∀ a b, hFlat (join a b) = join (hFlat a) (hFlat b)) := by
  decide

/-- **`meet_join_absorption` (Admitted) is false**: `meet I (join I N) = I ≠ N = meet I N`.
  ORACLE: category-topos/triadic_predicate_algebra.v : meet_join_absorption -/
theorem meet_join_absorption_false : ¬ ∀ a b, meet a (join a b) = meet a b :=
  fun h => TDLean.Category.Lawvere.absorption_false.2 (h _ _)

/-! ### Section 6: pointwise predicates, any domain -/

section Pred

variable {Domain : Type*}

/-- ORACLE: category-topos/triadic_predicate_algebra.v : pred_meet -/
def predMeet (P Q : Domain → TVal) : Domain → TVal := fun x => meet (P x) (Q x)
/-- ORACLE: category-topos/triadic_predicate_algebra.v : pred_join -/
def predJoin (P Q : Domain → TVal) : Domain → TVal := fun x => join (P x) (Q x)
/-- ORACLE: category-topos/triadic_predicate_algebra.v : pred_compl -/
def predCompl (P : Domain → TVal) : Domain → TVal := fun x => compl (P x)
/-- ORACLE: category-topos/triadic_predicate_algebra.v : pred_eq -/
def predEq (P Q : Domain → TVal) : Prop := ∀ x, P x = Q x

theorem meet_idem' : ∀ a : TVal, meet a a = a := by decide
theorem join_idem' : ∀ a : TVal, join a a = a := by decide
theorem meet_comm' : ∀ a b : TVal, meet a b = meet b a := by decide
theorem join_comm' : ∀ a b : TVal, join a b = join b a := by decide

/-- ORACLE: category-topos/triadic_predicate_algebra.v : pred_meet_idem pred_join_idem pred_meet_comm pred_join_comm pred_compl_self pred_contradiction_is_self pred_tautology_is_self -/
theorem pred_laws :
    (∀ P : Domain → TVal, predEq (predMeet P P) P) ∧
    (∀ P : Domain → TVal, predEq (predJoin P P) P) ∧
    (∀ P Q : Domain → TVal, predEq (predMeet P Q) (predMeet Q P)) ∧
    (∀ P Q : Domain → TVal, predEq (predJoin P Q) (predJoin Q P)) ∧
    (∀ P : Domain → TVal, predEq (predCompl P) P) ∧
    (∀ P : Domain → TVal, predEq (predMeet P (predCompl P)) P) ∧
    (∀ P : Domain → TVal, predEq (predJoin P (predCompl P)) P) :=
  ⟨fun P x => meet_idem' (P x), fun P x => join_idem' (P x),
    fun P Q x => meet_comm' (P x) (Q x), fun P Q x => join_comm' (P x) (Q x),
    fun _ _ => rfl, fun P x => meet_idem' (P x), fun P x => join_idem' (P x)⟩

end Pred

/-! ### Section 8: the quotient `{I, N} | {F}` -/

/-- The table of `f_equiv` (verbatim, `True`/`False` as `true`/`false`). -/
def fEquivB : TVal → TVal → Bool
  | .F, .F => true
  | .F, _ => false
  | _, .F => false
  | _, _ => true

/-- ORACLE: category-topos/triadic_predicate_algebra.v : f_equiv -/
def fEquiv (a b : TVal) : Prop := fEquivB a b = true

instance : DecidableRel fEquiv := fun a b => inferInstanceAs (Decidable (fEquivB a b = true))

/-- An equivalence relation respected by `meet` (and by `join`, not stated in Rocq).
  ORACLE: category-topos/triadic_predicate_algebra.v : f_equiv_refl f_equiv_sym f_equiv_trans meet_respects_equiv -/
theorem fEquiv_facts :
    (∀ a, fEquiv a a) ∧ (∀ a b, fEquiv a b → fEquiv b a) ∧
    (∀ a b c, fEquiv a b → fEquiv b c → fEquiv a c) ∧
    (∀ a b c d, fEquiv a c → fEquiv b d → fEquiv (meet a b) (meet c d)) ∧
    (∀ a b c d, fEquiv a c → fEquiv b d → fEquiv (join a b) (join c d)) := by
  decide

end TDLean.Category.CoqCover3
