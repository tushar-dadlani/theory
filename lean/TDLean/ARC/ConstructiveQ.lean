import TDLean.ARC.Landscape
import TDLean.NumberTheory.QRatBridge

/-!
# Step 5 (A3 rationals): ARC

`Landscape.coords` over `TDLean.Core.QRat`; `coords_sorted_constructive` is `decide`
(within `[propext, Quot.sound]`), and the bridge maps it back along `toRat`.
-/

namespace TDLean.ARC.ConstructiveQ

open TDLean.Core TDLean.NumberTheory.QRatBridge

/-- `Landscape.coords` over `QRat`. -/
def coordsQ : List QRat := [0, 178 / 1000, 1 / 3, 1 / 2, 618 / 1000, 3 / 4, 1]

theorem coords_sorted_constructive : coordsQ.Pairwise (· < ·) := by decide

theorem coords_ofQ : TDLean.ARC.Landscape.coords = coordsQ.map toRat := by
  simp [TDLean.ARC.Landscape.coords, coordsQ]

theorem coords_sorted_of_constructive : TDLean.ARC.Landscape.coords.Pairwise (· < ·) := by
  rw [coords_ofQ, List.pairwise_map]
  exact coords_sorted_constructive.imp fun h => toRat_lt.2 h

end TDLean.ARC.ConstructiveQ
