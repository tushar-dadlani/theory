import TDLean.AIML.LearningDiamond
import TDLean.Core.FiniteBridge

/-!
# AIML: constructive counterparts of the `Finset.range` counts (step 4)

`LearningDiamond.field_balanced` and `crt_six` count over `Finset.range 6`, whose definition uses
`Classical.choice` (`docs/constructive/README.md`, step 3). The counterparts count over
`List.range 6` with the core library (`TDLean.Core.FiniteRange.countRange`); they are within
`[propext, Quot.sound]`. The `…_of_constructive` lemmas recover the originals through
`TDLean.Core.FiniteBridge` (and use choice, as the originals do).
-/

namespace TDLean.AIML.ConstructiveCount

open TDLean.Core.Finite TDLean.AIML.LearningDiamond

/-- `field_balanced`, constructively: each symbol occurs twice in `fieldFull 0, …, fieldFull 5`. -/
theorem field_balanced_constructive (s : Sym3) :
    countRange 6 (fun n => fieldFull n = s) = 2 := by
  cases s <;> decide

/-- `crt_six`, constructively. -/
theorem crt_six_constructive : ∀ a < 3, ∀ b < 2,
    countRange 6 (fun n => n % 3 = a ∧ n % 2 = b) = 1 := by
  decide

theorem field_balanced_of_constructive (s : Sym3) :
    ((Finset.range 6).filter fun n => fieldFull n = s).card = 2 := by
  rw [← countRange_eq_card_filter_range]; exact field_balanced_constructive s

theorem crt_six_of_constructive : ∀ a < 3, ∀ b < 2,
    ((Finset.range 6).filter fun n => n % 3 = a ∧ n % 2 = b).card = 1 := fun a ha b hb => by
  rw [← countRange_eq_card_filter_range]; exact crt_six_constructive a ha b hb

end TDLean.AIML.ConstructiveCount
