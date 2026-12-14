/-
  TDLean.Foundations.ConstructiveReword -- constructive counterpart (step 2 of
  `docs/constructive/README.md`) of `Foundations.CoqCover7.the_contradiction`, whose
  statement concludes `proves F_C False` from its double negation.

  `the_contradiction_nn` proves `¬¬ proves F_C False` outright; `the_contradiction_dec` proves
  the original conclusion when `proves F_C False` is decidable; and the universal statement is
  double-negation elimination (`the_contradiction_implies_dne`).
-/
import TDLean.Foundations.CoqCover7

set_option linter.unusedDecidableInType false

namespace TDLean.Foundations.ConstructiveReword

/-- Counterpart of `the_contradiction` (double-neg). -/
theorem the_contradiction_nn {Sys : Type*} (proves : Sys → Prop → Prop) (F_C : Sys)
    (godel_sentence : Sys → Prop) (F_C_proves_godel : proves F_C (godel_sentence F_C))
    (godel_second : ∀ F, ¬ proves F False → ¬ proves F (godel_sentence F)) :
    ¬ ¬ proves F_C False :=
  fun h => godel_second F_C h F_C_proves_godel

/-- Counterpart of `the_contradiction` (dec-hyp). -/
theorem the_contradiction_dec {Sys : Type*} (proves : Sys → Prop → Prop) (F_C : Sys)
    [Decidable (proves F_C False)]
    (godel_sentence : Sys → Prop) (F_C_proves_godel : proves F_C (godel_sentence F_C))
    (godel_second : ∀ F, ¬ proves F False → ¬ proves F (godel_sentence F)) :
    proves F_C False :=
  if h : proves F_C False then h else absurd F_C_proves_godel (godel_second F_C h)

/-- **The hypothesis is necessary**: `the_contradiction` for all systems gives double-negation
  elimination. Model: one system, `proves _ P := P ∨ R`, Gödel sentence `¬¬R`. -/
theorem the_contradiction_implies_dne
    (H : ∀ (proves : Unit → Prop → Prop) (godel_sentence : Unit → Prop),
      proves () (godel_sentence ()) →
      (∀ F, ¬ proves F False → ¬ proves F (godel_sentence F)) → proves () False)
    (R : Prop) (hnn : ¬ ¬ R) : R :=
  (H (fun _ P => P ∨ R) (fun _ => ¬ ¬ R) (Or.inl hnn)
    (fun _ h h' => h'.elim (fun h'' => h'' fun r => h (Or.inr r)) fun r => h (Or.inr r))).elim
    False.elim id

end TDLean.Foundations.ConstructiveReword
