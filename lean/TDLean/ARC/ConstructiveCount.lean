import TDLean.ARC.Kleisli
import TDLean.Core.FiniteBridge

/-!
# ARC: constructive counterpart of `Kleisli.carriers_distinct` (step 4)

`carriers_distinct` states `Fintype.card (Unit × Unit) = 1` and `Fintype.card (Option Unit) = 2`
with mathlib's derived `Fintype` instances (`instFintypeProd`, `instFintypeOption`), which use
`Classical.choice`. The counterpart uses the core enumerations (`TDLean.Core.FiniteEnum`).
-/

namespace TDLean.ARC.ConstructiveCount

open TDLean.Core.Finite

/-- `carriers_distinct`, with the core `card`. -/
theorem carriers_distinct_constructive :
    card (Unit × Unit) = 1 ∧ card (Option Unit) = 2 ∧
      ∀ m n : Nat, List.replicate m () = List.replicate n () → m = n :=
  ⟨rfl, rfl, fun m n h => by
    have := congrArg List.length h
    rwa [List.length_replicate, List.length_replicate] at this⟩

theorem carriers_distinct_of_constructive :
    Fintype.card (Unit × Unit) = 1 ∧ Fintype.card (Option Unit) = 2 ∧
      Function.Injective (fun n => List.replicate n ()) := by
  obtain ⟨h1, h2, h3⟩ := carriers_distinct_constructive
  rw [← card_eq_fintype_card, ← card_eq_fintype_card]
  exact ⟨h1, h2, fun m n h => h3 m n h⟩

end TDLean.ARC.ConstructiveCount
