/-
  TDLean.Complexity.ConstructiveReword -- constructive counterparts (step 2 of
  `docs/constructive/README.md`) of `Complexity.CoqCover1.verified_iff_no_obstruction` and
  `Complexity.CoqCover4.stratification`, whose *statements* are classical.

  * `verified_iff_no_obstruction` is double-negation elimination on the diagonal: it holds when
    `φ i i` is decidable, and the universal statement is DNE
    (`verified_iff_no_obstruction_implies_dne`).
  * `stratification` is about `stratum`, defined by cases on two arbitrary propositions
    (`excluded_middle_informative` in Rocq). The counterpart `stratumDec` takes the two
    decisions as instances; `stratification_dec` is the same list of facts, and
    `stratification_of_dec` recovers the original (at the classical instances, so with choice).
-/
import TDLean.Complexity.CoqCover1
import TDLean.Complexity.CoqCover4

set_option linter.unusedDecidableInType false

namespace TDLean.Complexity.ConstructiveReword

/-! ## `verified_iff_no_obstruction` -/

section Verified

open TDLean.Complexity.CoqCover1 (lawvereDiag Verified)

/-- Counterpart of `verified_iff_no_obstruction` (dec-hyp on the diagonal). -/
theorem verified_iff_no_obstruction_dec {Inst : Type} (φ : Inst → Inst → Prop)
    (hem : ∀ i, φ i i ∨ ¬ φ i i) : Verified φ ↔ ∀ i, ¬ lawvereDiag φ i :=
  ⟨fun h i hc => hc (h i), fun h i => (hem i).elim id fun hn => absurd hn (h i)⟩

/-- **The hypothesis is necessary**: the universal statement is double-negation elimination. -/
theorem verified_iff_no_obstruction_implies_dne
    (H : ∀ φ : Unit → Unit → Prop, Verified φ ↔ ∀ i, ¬ lawvereDiag φ i) (R : Prop)
    (hnn : ¬ ¬ R) : R :=
  (H fun _ _ => R).2 (fun _ => hnn) ()

end Verified

/-! ## `stratification` -/

section Stratification

open TDLean.Complexity.CoqCover4 (Stratum stratum S3Nonempty)

variable {Formula Assignment : Type} (satisfies : Assignment → Formula → Prop)
  (neighbor : Assignment → Assignment → Prop)
  [hs : ∀ w φ, Decidable (satisfies w φ)]
  [hn : ∀ w φ, Decidable (∃ v, neighbor w v ∧ satisfies v φ)]

/-- `stratum` with the two case distinctions given as decision procedures. -/
def stratumDec (w : Assignment) (φ : Formula) : Stratum :=
  if satisfies w φ then (if ∃ v, neighbor w v ∧ satisfies v φ then .T2 else .T3) else .T1

/-- `S3Nonempty` for `stratumDec`. -/
def S3NonemptyDec (φ : Formula) : Prop := ∃ w, stratumDec satisfies neighbor w φ = .T3

/-- Counterpart of `stratification` (dec-hyp). -/
theorem stratification_dec (w : Assignment) (φ : Formula) :
    (stratumDec satisfies neighbor w φ = .T1 ↔ ¬ satisfies w φ) ∧
    (stratumDec satisfies neighbor w φ = .T2 ↔
      satisfies w φ ∧ ∃ v, neighbor w v ∧ satisfies v φ) ∧
    (stratumDec satisfies neighbor w φ = .T3 ↔
      satisfies w φ ∧ ¬ ∃ v, neighbor w v ∧ satisfies v φ) ∧
    (stratumDec satisfies neighbor w φ = .T1 ∨ stratumDec satisfies neighbor w φ = .T2 ∨
      stratumDec satisfies neighbor w φ = .T3) ∧
    (∀ s1 s2, stratumDec satisfies neighbor w φ = s1 →
      stratumDec satisfies neighbor w φ = s2 → s1 = s2) ∧
    (¬ S3NonemptyDec satisfies neighbor φ → stratumDec satisfies neighbor w φ = .T2 →
      ¬ S3NonemptyDec satisfies neighbor φ) := by
  refine ⟨?_, ?_, ?_, ?_, fun s1 s2 h1 h2 => h1.symm.trans h2, fun h _ => h⟩
  all_goals
    unfold stratumDec
    by_cases h1 : satisfies w φ
    · rw [if_pos h1]
      by_cases h2 : ∃ v, neighbor w v ∧ satisfies v φ
      · rw [if_pos h2]
        first
        | exact iff_of_false (fun e => Stratum.noConfusion e) (fun h => h h1)
        | exact iff_of_true rfl ⟨h1, h2⟩
        | exact iff_of_false (fun e => Stratum.noConfusion e) (fun h => h.2 h2)
        | exact Or.inr (Or.inl rfl)
      · rw [if_neg h2]
        first
        | exact iff_of_false (fun e => Stratum.noConfusion e) (fun h => h h1)
        | exact iff_of_false (fun e => Stratum.noConfusion e) (fun h => h2 h.2)
        | exact iff_of_true rfl ⟨h1, h2⟩
        | exact Or.inr (Or.inr rfl)
    · rw [if_neg h1]
      first
      | exact iff_of_true rfl h1
      | exact iff_of_false (fun e => Stratum.noConfusion e) (fun h => h1 h.1)
      | exact Or.inl rfl

omit hs hn in
/-- `stratum` is `stratumDec` at the classical decision procedures (by definition). -/
theorem stratum_eq_dec (w : Assignment) (φ : Formula) :
    stratum satisfies neighbor w φ =
      @stratumDec _ _ satisfies neighbor (fun _ _ => Classical.propDecidable _)
        (fun _ _ => Classical.propDecidable _) w φ :=
  rfl

omit hs hn in
/-- The counterpart implies the original (at the classical instances: uses choice). -/
theorem stratification_of_dec (w : Assignment) (φ : Formula) :
    (stratum satisfies neighbor w φ = .T1 ↔ ¬ satisfies w φ) ∧
    (stratum satisfies neighbor w φ = .T2 ↔
      satisfies w φ ∧ ∃ v, neighbor w v ∧ satisfies v φ) ∧
    (stratum satisfies neighbor w φ = .T3 ↔
      satisfies w φ ∧ ¬ ∃ v, neighbor w v ∧ satisfies v φ) ∧
    (stratum satisfies neighbor w φ = .T1 ∨ stratum satisfies neighbor w φ = .T2 ∨
      stratum satisfies neighbor w φ = .T3) ∧
    (∀ s1 s2, stratum satisfies neighbor w φ = s1 → stratum satisfies neighbor w φ = s2 →
      s1 = s2) ∧
    (¬ S3Nonempty satisfies neighbor φ → stratum satisfies neighbor w φ = .T2 →
      ¬ S3Nonempty satisfies neighbor φ) :=
  @stratification_dec _ _ satisfies neighbor (fun _ _ => Classical.propDecidable _)
    (fun _ _ => Classical.propDecidable _) w φ

end Stratification

end TDLean.Complexity.ConstructiveReword
