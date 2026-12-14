import TDLean.Complexity.ThreeSAT
import TDLean.Core.FiniteBridge

/-!
# Complexity: constructive counterpart of `ThreeSAT.clause_card_seven` (step 4)

`clause_card_seven` counts assignments `Fin 3 → Bool` with mathlib's `Pi.instFintype` (choice).
The counterpart counts with the core enumeration of `Fin 3 → Bool`
(`TDLean.Core.FiniteEnum`).
-/

namespace TDLean.Complexity.ConstructiveCount

open TDLean.Core.Finite

section
attribute [local instance high] TDLean.Core.Finite.decForall

/-- `clause_card_seven`, with the core `count`: a 3-clause has 7 models among 8 assignments. -/
theorem clause_card_seven_constructive (p : Fin 3 → Bool) :
    count (fun R : Fin 3 → Bool => (R 0 == p 0 || R 1 == p 1 || R 2 == p 2) = true) = 7 := by
  revert p; decide

end

theorem clause_card_seven_of_constructive (p : Fin 3 → Bool) :
    (Finset.univ.filter fun R : Fin 3 → Bool =>
      (R 0 == p 0 || R 1 == p 1 || R 2 == p 2) = true).card = 7 := by
  exact (card_filter_eq_count _).trans (clause_card_seven_constructive p)

end TDLean.Complexity.ConstructiveCount
