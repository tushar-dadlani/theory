/-
  TDLean.Symbols.Point -- step 1 of the symbol ladder: one symbol is a point.

  `01-symbol-point/set1sym.v` defines a one-constructor type `Sym1 = S` with the constant
  operation `compose1 _ _ = S`, and a record `IsPoint A` (inhabited, all elements equal,
  reflexivity). Transcribed verbatim: `IsPoint A` is exactly mathlib's `Unique A` minus
  the choice of default, i.e. `Nonempty A ∧ Subsingleton A` (`isPoint_iff`).

  The other files of `01-symbol-point/` are not ported: `VanishingUnit.v`'s limit kernel is
  `fun _ => False` by definition, `vanishing_point.v`'s fixed point is unsatisfiable (so its
  theorems are vacuous), and `OriginPassage.v`, `UnitProperties.v`, `FixedPoint.v` rest on
  axioms. See LEDGER.md §3.4.
-/
import Mathlib.Logic.Unique

namespace TDLean.Symbols.Point

/-- ORACLE: 01-symbol-point/set1sym.v : Sym1, verbatim. -/
inductive Sym1 | S
  deriving DecidableEq, Repr

namespace Sym1

/-- ORACLE: set1sym.v : compose1, verbatim. -/
def compose1 (_ _ : Sym1) : Sym1 := S

instance : Unique Sym1 where
  default := S
  uniq | S => rfl

/-- ORACLE: set1sym.v : IsPoint, verbatim. -/
structure IsPoint (A : Type) : Prop where
  pt_exists : ∃ _ : A, True
  pt_unique : ∀ x y : A, x = y
  pt_self : ∀ x : A, x = x

/-- `IsPoint` is "nonempty and subsingleton": the content of `Unique` without the data. -/
theorem isPoint_iff (A : Type) : IsPoint A ↔ Nonempty A ∧ Subsingleton A :=
  ⟨fun h => ⟨let ⟨x, _⟩ := h.pt_exists; ⟨x⟩, ⟨h.pt_unique⟩⟩,
   fun ⟨⟨x⟩, hs⟩ => ⟨⟨x, trivial⟩, hs.elim, fun _ => rfl⟩⟩

/-- ORACLE: set1sym.v : set1_master -- the symbol exists, is unique, every composition is
  `S`, and `Sym1` is a point. Same statement. -/
theorem set1_master :
    (∃ s : Sym1, s = S) ∧ (∀ s : Sym1, s = S) ∧ (∀ a b : Sym1, compose1 a b = S) ∧
      IsPoint Sym1 :=
  ⟨⟨S, rfl⟩, fun | S => rfl, fun _ _ => rfl,
   (isPoint_iff _).2 ⟨inferInstance, inferInstance⟩⟩

end Sym1

end TDLean.Symbols.Point
