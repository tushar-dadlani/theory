/-
  TDLean.Symbols.CoqCover35 -- the unnamed results of `03-symbol-triangle/triadic_set_theory.v`.

  22 of the 25 results are about the axiomatised `TSet` interface
  (`Parameter mkTSet : (TSet → Prop) → TPhase → TSet`, `Axiom smembers_mkTSet`), which is naive
  comprehension: Russell's paradox, refuted in Lean as
  `TDLean.Foundations.Diagonal.tset_interface_false`. Those results are NOT-PORTED (they hold
  vacuously; three of them are `Admitted` in Rocq). The three ordinal results do not touch
  `TSet` and are ported here (`ordinal_facts`): two "streams" `OrdI n`, `OrdN n` below a top
  `OrdF`, i.e. the disjoint union of two chains with a common top. Nothing set-theoretic.

  Tier: L1.
-/
import Mathlib.Order.Basic

namespace TDLean.Symbols.CoqCover35

inductive TOrdinal | OrdI (n : Nat) | OrdN (n : Nat) | OrdF
  deriving DecidableEq

open TOrdinal

inductive ord_le : TOrdinal → TOrdinal → Prop
  | OI_le (m n : Nat) : m ≤ n → ord_le (OrdI m) (OrdI n)
  | ON_le (m n : Nat) : m ≤ n → ord_le (OrdN m) (OrdN n)
  | OI_OF (n : Nat) : ord_le (OrdI n) OrdF
  | ON_OF (n : Nat) : ord_le (OrdN n) OrdF
  | OF_refl : ord_le OrdF OrdF

def ord_add : TOrdinal → TOrdinal → TOrdinal
  | OrdF, _ => OrdF
  | _, OrdF => OrdF
  | OrdI m, OrdI n => OrdI (m + n)
  | OrdN m, OrdN n => OrdN (m + n)
  | OrdI _, OrdN _ => OrdF
  | OrdN _, OrdI _ => OrdF

/-- ORACLE: 03-symbol-triangle/triadic_set_theory.v : ordinal_stream_annihilation omega_ordinal_max ordinal_streams_incomparable -/
theorem ordinal_facts :
    (∀ m n : Nat, ord_add (OrdI m) (OrdN n) = OrdF) ∧
    (∀ o, ord_le o OrdF) ∧
    (∀ m n : Nat, ¬ ord_le (OrdI m) (OrdN n) ∧ ¬ ord_le (OrdN n) (OrdI m)) := by
  refine ⟨fun _ _ => rfl, fun o => ?_, fun m n => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩⟩
  cases o
  · exact .OI_OF _
  · exact .ON_OF _
  · exact .OF_refl

end TDLean.Symbols.CoqCover35
