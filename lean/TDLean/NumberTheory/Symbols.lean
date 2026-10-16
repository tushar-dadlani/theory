/-
  TDLean.NumberTheory.Symbols -- the symbol alphabets of `number-theory/`, identified.

  The Rocq files in `number-theory/` hand-roll three small alphabets, each with a 4- or
  9-case operation table, and re-declare them per file under shared names. Transcribed
  verbatim and checked by the kernel, they are three different things:

      Rocq                                       | operation is          | here
      -------------------------------------------|-----------------------|---------------------
      `Sym3 = I_s | N_s | F_s`, `field_op` /     | ({+1,-1,0}, ×):       | `Sym3 ≃* SignType`
        `adelic_op` (adelic_padic, three_padic_  | I unit, N·N = I,      |
        suff, odd_padic)                         | F absorbing           |
      `Sym3 = A | B | C`, `the_law3`             | (ℤ/3, +): C = 0,      | `Sym3Dir ≃* Multiplicative (ZMod 3)`
        (directed_adic)                          | A = 1, B = 2          |
      `Sym2 = Zero | One`, `the_law` /           | NOR: One iff both     | `Sym2 ≃ Bool`, `law ↦ !(a || b)`
        `the_law2` (arithgeometry, directed_adic,| are Zero              |
        padic_collapse)                          |                       |

  So the two `Sym3`s are not the same structure (one is a monoid with zero, the other a
  group), and `Sym2`'s `the_law` is not a group law at all: it has no identity and is not
  associative (`Sym2.law_not_assoc`). The first is the `{I, N, F}` monoid of brick B7
  (`TDLean.MonoidAlgebra.Sym.SignType`), which mathlib already has as `SignType`.
-/
import Mathlib.Data.Sign.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.NumberTheory

-- choice-free `decide` over the enumerated types below (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-! ## `Sym3 = {I, N, F}`: the sign monoid -/

/-- ORACLE: number-theory/adelic_padic.v : Sym3 (also three_padic_suff.v, odd_padic.v). -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Fintype, Repr

namespace Sym3

/-- ORACLE: adelic_padic.v : field_op (= three_padic_suff.v : adelic_op), verbatim. -/
def op : Sym3 → Sym3 → Sym3
  | I, x => x
  | x, I => x
  | N, N => I
  | F, _ => F
  | _, F => F

instance : Mul Sym3 := ⟨op⟩

/-- I ↦ +1, N ↦ −1, F ↦ 0. -/
def toSignType : Sym3 ≃ SignType where
  toFun | I => .pos | N => .neg | F => .zero
  invFun | .pos => I | .neg => N | .zero => F
  left_inv := by decide
  right_inv := by decide

/-- The Rocq operation table is multiplication in `SignType`: `{I, N, F}` is
  `({+1, −1, 0}, ×)`, the monoid of brick B7. -/
def mulEquiv : Sym3 ≃* SignType :=
  { toSignType with map_mul' := by decide }

theorem op_eq (a b : Sym3) : op a b = mulEquiv.symm (mulEquiv a * mulEquiv b) := by
  revert a b; decide

end Sym3

/-! ## `Sym3Dir = {A, B, C}`: the cyclic group of order 3 -/

/-- ORACLE: number-theory/directed_adic.v : Sym3 (constructors A, B, C). A different
  structure from `Sym3` above despite the shared Rocq name. -/
inductive Sym3Dir | A | B | C
  deriving DecidableEq, Fintype, Repr

instance : TDLean.Core.ListDecide.Enum Sym3Dir :=
  ⟨[.A, .B, .C], fun a => by cases a <;> decide⟩

namespace Sym3Dir

/-- ORACLE: directed_adic.v : the_law3, verbatim. -/
def law : Sym3Dir → Sym3Dir → Sym3Dir
  | A, A => B | A, B => C | A, C => A
  | B, A => C | B, B => A | B, C => B
  | C, A => A | C, B => B | C, C => C

instance : Mul Sym3Dir := ⟨law⟩

/-- C ↦ 0, A ↦ 1, B ↦ 2 (written multiplicatively). -/
def toZMod3 : Sym3Dir ≃ Multiplicative (ZMod 3) where
  toFun | A => .ofAdd 1 | B => .ofAdd 2 | C => .ofAdd 0
  invFun x := match x.toAdd with | 0 => C | 1 => A | 2 => B
  left_inv a := by cases a <;> rfl
  right_inv x := by
    obtain ⟨y, rfl⟩ : ∃ y : ZMod 3, Multiplicative.ofAdd y = x := ⟨x.toAdd, rfl⟩
    revert y; decide

/-- `the_law3` is addition in `ℤ/3`, with `C` the identity and `A` a generator. -/
def mulEquiv : Sym3Dir ≃* Multiplicative (ZMod 3) :=
  { toZMod3 with map_mul' := by decide }

end Sym3Dir

/-! ## `Sym2 = {Zero, One}`: NOR -/

/-- ORACLE: number-theory/arithgeometry.v : Sym2 (also directed_adic.v, padic_collapse.v). -/
inductive Sym2 | Zero | One
  deriving DecidableEq, Fintype, Repr

instance : TDLean.Core.ListDecide.Enum Sym2 := ⟨[.Zero, .One], fun a => by cases a <;> decide⟩

namespace Sym2

/-- ORACLE: arithgeometry.v : the_law (= directed_adic.v : the_law2), verbatim. -/
def law : Sym2 → Sym2 → Sym2
  | Zero, Zero => One | One, One => Zero
  | Zero, One => Zero | One, Zero => Zero

/-- Zero ↦ false, One ↦ true. -/
def toBool : Sym2 ≃ Bool where
  toFun | Zero => false | One => true
  invFun | false => Zero | true => One
  left_inv := by decide
  right_inv := by decide

/-- `the_law` is NOR. -/
theorem law_eq_nor (a b : Sym2) : toBool (law a b) = !(toBool a || toBool b) := by
  revert a b; decide

/-- NOR is not associative, so `the_law` is no group (or monoid) law. -/
theorem law_not_assoc : ¬ ∀ a b c : Sym2, law (law a b) c = law a (law b c) := by
  decide

/-- Nor has it an identity element. -/
theorem law_no_identity : ¬ ∃ e : Sym2, ∀ a, law e a = a := by
  decide

end Sym2

end TDLean.NumberTheory
