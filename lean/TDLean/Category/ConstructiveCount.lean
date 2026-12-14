import TDLean.Category.Lawvere
import TDLean.Core.FiniteBridge

/-!
# Category: constructive counterpart of `Lawvere.bihom_count` (step 4)

`bihom_count` counts the maps `TVal → TVal` preserving `meet` and `join` with mathlib's
`Pi.instFintype` (choice). The counterpart enumerates `TVal → TVal` with the core library
(`TDLean.Core.FiniteEnum`, maps built by updates) and decides the `∀` through the enumeration.
-/

namespace TDLean.Category.ConstructiveCount

open TDLean.Core.Finite TDLean.Category.Lawvere

instance : Enumeration TVal := .ofList [.I, .N, .F] (by decide) (fun x => by cases x <;> decide)

section
attribute [local instance high] TDLean.Core.Finite.decForall

/-- `bihom_count`, with the core `count`: six maps preserve both operations. -/
theorem bihom_count_constructive :
    count (fun f : TVal → TVal =>
      ∀ a b, f (meet a b) = meet (f a) (f b) ∧ f (join a b) = join (f a) (f b)) = 6 := by
  decide

end

theorem bihom_count_of_constructive :
    (Finset.univ.filter (fun f : TVal → TVal =>
      ∀ a b, f (meet a b) = meet (f a) (f b) ∧ f (join a b) = join (f a) (f b))).card = 6 := by
  exact (card_filter_eq_count _).trans bihom_count_constructive

end TDLean.Category.ConstructiveCount
