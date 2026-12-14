import TDLean.Core.ListDecide
import Mathlib.Data.Fin.Tuple.Basic
/-!
# Choice-free enumerations of `Bool`, `Option` and of maps `Fin n → α`

Companion to `TDLean.Core.ListDecide`, which enumerates `Fin n` and products. mathlib's
`Pi.instFintype` and `Fin.fintype` use `Classical.choice` (through `List.nodup_range`, see
LEDGER §2), so `decide` on `∀ f : Fin n → Bool, …` or on `∃ v : Fin n → Bool, …` depends on it.
Here `Fin n → α` is enumerated by `Fin.cons`, from an enumeration of `α`. Opt in as for
`ListDecide`:

    attribute [local instance high] TDLean.Core.ListDecide.decForall
      TDLean.Core.ListDecide.decExists
-/

namespace TDLean.Core.ListDecide

/-- `Bool` enumerated as `[false, true]`. -/
instance : Enum Bool := ⟨[false, true], fun b => by cases b <;> decide⟩

/-- `Option α`: `none`, then the elements of `α`. -/
instance {α : Type} [Enum α] : Enum (Option α) where
  elems := none :: (Enum.elems (α := α)).map some
  complete
    | none => List.mem_cons_self
    | some a => List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, Enum.complete a, rfl⟩)

/-- All maps `Fin n → α` with values in `l`, built with `Fin.cons`. -/
def funList {α : Type} (l : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 => l.flatMap fun a => (funList l n).map fun f => Fin.cons a f

theorem mem_funList {α : Type} (l : List α) (hl : ∀ a, a ∈ l) :
    ∀ (n : Nat) (f : Fin n → α), f ∈ funList l n
  | 0, f => by
    have : f = Fin.elim0 := funext fun i => i.elim0
    exact this ▸ List.mem_singleton_self _
  | n + 1, f =>
    List.mem_flatMap.2 ⟨f 0, hl _, List.mem_map.2 ⟨Fin.tail f, mem_funList l hl n _,
      Fin.cons_self_tail f⟩⟩

/-- Maps `Fin n → α`, enumerated by `funList`. -/
instance {α : Type} [Enum α] (n : Nat) : Enum (Fin n → α) :=
  ⟨funList Enum.elems n, mem_funList _ Enum.complete n⟩

end TDLean.Core.ListDecide
