import TDLean.Foundations.CoqCover7
import TDLean.NumberTheory.QRatBridge

/-!
# Step 5 (A3 rationals): Foundations

Counterparts over `TDLean.Core.QRat` of the A3 rows of `Foundations`
(`CoqCover7`, `StructuralAssumption.v`). Each `…_constructive` is within `[propext, Quot.sound]`;
each `…_of_constructive` recovers the original statement through
`TDLean.NumberTheory.QRatBridge` (and uses choice, as the original does).
-/

set_option linter.unnecessarySimpa false

namespace TDLean.Foundations.ConstructiveQ

open TDLean.Core TDLean.NumberTheory.QRatBridge
open TDLean.Foundations.CoqCover7

/-- `reveals_assumption` over `QRat`. -/
def revealsAssumptionQ (F : AIS) (d : ℕ → QRat) (p : ℕ) : Prop := F.assumed p ∧ d p = 1 - d p

theorem half_reveals_assumption_constructive (F : AIS) (d : ℕ → QRat) (p : ℕ)
    (h : revealsAssumptionQ F d p) : d p = 1 / 2 :=
  QRat.eq_half_of_eq_one_sub h.2

theorem absorb_clears_half_step_constructive (F : AIS) (d : ℕ → QRat) (p0 : ℕ) :
    ¬ revealsAssumptionQ (absorb F p0) d p0 := fun h => h.1.2 rfl

theorem fully_absorbed_no_reveal_constructive (F : AIS) (d : ℕ → QRat) (hF : fullyAbsorbed F)
    (p : ℕ) : ¬ revealsAssumptionQ F d p := fun h => hF p h.1

theorem half_step_is_assumption_diagnostic_constructive (F : AIS) (d : ℕ → QRat) :
    (∀ p, revealsAssumptionQ F d p → d p = 1 / 2) ∧
    (∀ p, F.assumed p → ¬ revealsAssumptionQ (absorb F p) d p) ∧
    (fullyAbsorbed F → ∀ p, ¬ revealsAssumptionQ F d p) :=
  ⟨half_reveals_assumption_constructive F d, fun p _ => absorb_clears_half_step_constructive F d p,
   fully_absorbed_no_reveal_constructive F d⟩

theorem revealsAssumption_ofRat {F : AIS} {d : ℕ → ℚ} {p : ℕ} :
    revealsAssumption F d p ↔ revealsAssumptionQ F (fun n => ofRat (d n)) p := by
  unfold revealsAssumption revealsAssumptionQ
  constructor
  · exact fun h => ⟨h.1, by simpa using congrArg ofRat h.2⟩
  · exact fun h => ⟨h.1, ofRat_injective (by simpa using h.2)⟩

theorem half_reveals_assumption_of_constructive (F : AIS) (d : ℕ → ℚ) (p : ℕ)
    (h : revealsAssumption F d p) : d p = 1 / 2 :=
  ofRat_injective (by
    have := half_reveals_assumption_constructive F _ p (revealsAssumption_ofRat.1 h)
    simpa using this)

theorem absorb_clears_half_step_of_constructive (F : AIS) (d : ℕ → ℚ) (p0 : ℕ) :
    ¬ revealsAssumption (absorb F p0) d p0 := fun h =>
  absorb_clears_half_step_constructive F _ p0 (revealsAssumption_ofRat.1 h)

theorem fully_absorbed_no_reveal_of_constructive (F : AIS) (d : ℕ → ℚ) (hF : fullyAbsorbed F)
    (p : ℕ) : ¬ revealsAssumption F d p := fun h =>
  fully_absorbed_no_reveal_constructive F _ hF p (revealsAssumption_ofRat.1 h)

theorem half_step_is_assumption_diagnostic_of_constructive (F : AIS) (d : ℕ → ℚ) :
    (∀ p, revealsAssumption F d p → d p = 1 / 2) ∧
    (∀ p, F.assumed p → ¬ revealsAssumption (absorb F p) d p) ∧
    (fullyAbsorbed F → ∀ p, ¬ revealsAssumption F d p) :=
  ⟨half_reveals_assumption_of_constructive F d,
   fun p _ => absorb_clears_half_step_of_constructive F d p,
   fully_absorbed_no_reveal_of_constructive F d⟩

end TDLean.Foundations.ConstructiveQ
