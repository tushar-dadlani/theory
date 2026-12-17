/-
  TDLean.NumberTheory.Sym3Core -- the `{I, N, F}` alphabet and its operation, without Mathlib.

  The Mathlib-free part of `TDLean.NumberTheory.Symbols` for `Sym3` (same names): the inductive
  type with `DecidableEq` and `Repr`, the Rocq operation table `Sym3.op` and `Mul Sym3`.
  `Symbols` imports this file and adds `Fintype Sym3` and the identification with `SignType`.
-/

namespace TDLean.NumberTheory

/-! ## `Sym3 = {I, N, F}`: the sign monoid -/

/-- ORACLE: number-theory/adelic_padic.v : Sym3 (also three_padic_suff.v, odd_padic.v). -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Repr

namespace Sym3

/-- ORACLE: adelic_padic.v : field_op (= three_padic_suff.v : adelic_op), verbatim. -/
def op : Sym3 → Sym3 → Sym3
  | I, x => x
  | x, I => x
  | N, N => I
  | F, _ => F
  | _, F => F

instance : Mul Sym3 := ⟨op⟩

end Sym3

end TDLean.NumberTheory
