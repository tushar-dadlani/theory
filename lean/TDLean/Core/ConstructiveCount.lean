import TDLean.Core.Bridge
import TDLean.Core.CountingFinite
import TDLean.Core.FiniteBridge

/-!
# Core: the bridge from `card_point_constructive` back to `Bridge.card_point` (step 4)

`TDLean.Core.CountingFinite.card_point_constructive` (Mathlib-free, `[propext, Quot.sound]`) is
the constructive counterpart of `TDLean.Core.Bridge.card_point`. This module recovers the
original statement from it through `TDLean.Core.FiniteBridge.card_eq_fintype_card` (choice, as
in the original).
-/

namespace TDLean.Core.ConstructiveCount

open TDLean.Core.ArithmeticCore TDLean.Core.Finite

theorem card_point_of_constructive (A : Collection) : Fintype.card A.Point = A.count := by
  rw [← @card_eq_fintype_card _ (CountingFinite.enumPoint A)]
  exact CountingFinite.card_point_constructive A

end TDLean.Core.ConstructiveCount
