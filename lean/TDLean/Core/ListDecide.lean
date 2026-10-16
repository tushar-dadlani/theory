/-!
# Choice-free `decide` over small enumerated types

mathlib's derived `Fintype` instances use `Classical.choice` (through `List.nodup_range`, see
LEDGER §2), so `decide` on `∀ a : T, …` or `∃ a : T, …` for a finite inductive `T` silently
depends on it. This module imports nothing. It provides `Enum T` (a list containing every
element) and decision procedures for `∀`/`∃` through that list. They are definitions, not global
instances: a file opts in with

    attribute [local instance high] TDLean.Core.ListDecide.decForall
      TDLean.Core.ListDecide.decExists

after which its `decide` calls over types with an `Enum` instance are choice-free, and `decide`
everywhere else is unaffected. The list instances (`List.decidableBAll`, `List.decidableBEx`) are
passed explicitly, because instance search would otherwise pick the `Fintype` one.
-/

namespace TDLean.Core.ListDecide

/-- A list containing every element of `α`. -/
class Enum (α : Type) where
  elems : List α
  complete : ∀ a, a ∈ elems

/-- `∀ a : α, P a`, decided through `Enum.elems`. -/
@[reducible] def decForall {α : Type} [Enum α] (P : α → Prop) [DecidablePred P] :
    Decidable (∀ a, P a) :=
  @decidable_of_iff _ _ ⟨fun h a => h a (Enum.complete a), fun h a _ => h a⟩
    (List.decidableBAll P Enum.elems)

/-- `∃ a : α, P a`, decided through `Enum.elems`. -/
@[reducible] def decExists {α : Type} [Enum α] (P : α → Prop) [DecidablePred P] :
    Decidable (∃ a, P a) :=
  @decidable_of_iff _ _ ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, Enum.complete a, h⟩⟩
    (List.decidableBEx P Enum.elems)

/-- `Fin n` enumerated by `List.finRange`. -/
instance (n : Nat) : Enum (Fin n) := ⟨List.finRange n, List.mem_finRange⟩

/-- Products of enumerated types. -/
instance {α β : Type} [Enum α] [Enum β] : Enum (α × β) where
  elems := (Enum.elems (α := α)).flatMap fun a => (Enum.elems (α := β)).map fun b => (a, b)
  complete := fun ⟨a, b⟩ =>
    List.mem_flatMap.2 ⟨a, Enum.complete a, List.mem_map.2 ⟨b, Enum.complete b, rfl⟩⟩

end TDLean.Core.ListDecide
