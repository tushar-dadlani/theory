import TDLean.Core.ArithmeticCore
import TDLean.Core.FiniteEnum

/-!
# The points of a collection are enumerated, and `count` is their number (core, no Mathlib)

Constructive counterpart of `TDLean.Core.Bridge.card_point` (`Fintype.card A.Point = A.count`),
whose statement uses mathlib's `Fintype` instances on `Fin`, `⊕` and `×` (they use
`Classical.choice`). Here `A.Point` gets a core `Enumeration` by recursion on the shape, and
`card_point_constructive` is within `[propext, Quot.sound]`. The link back to `Fintype.card` is
`TDLean.Core.ConstructiveCount.card_point_of_constructive`.
-/

namespace TDLean.Core.CountingFinite

open TDLean.Core.ArithmeticCore TDLean.Core.Finite

/-- The points of a collection, enumerated by recursion on the shape. -/
@[reducible] def enumPoint : (A : Collection) → Enumeration A.Point
  | .line n => inferInstanceAs (Enumeration (Fin (n + 1)))
  | .join A B =>
    letI := enumPoint A; letI := enumPoint B; inferInstanceAs (Enumeration (A.Point ⊕ B.Point))
  | .grid A B =>
    letI := enumPoint A; letI := enumPoint B; inferInstanceAs (Enumeration (A.Point × B.Point))

instance (A : Collection) : Enumeration A.Point := enumPoint A

/-- **`count` is the number of points**, with the core `card`. -/
theorem card_point_constructive : ∀ A : Collection, card A.Point = A.count
  | .line n => card_fin (n + 1)
  | .join A B => by
    have := @card_sum A.Point B.Point (enumPoint A) (enumPoint B)
    rw [card_point_constructive A, card_point_constructive B] at this
    exact this
  | .grid A B => by
    have := @card_prod A.Point B.Point (enumPoint A) (enumPoint B)
    rw [card_point_constructive A, card_point_constructive B] at this
    exact this

end TDLean.Core.CountingFinite
