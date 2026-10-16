/-
  TDLean.NumberTheory.ArithGeometry

  ORACLE: number-theory/arithgeometry.v

  What the Rocq file proves. Two two-element types with a binary operation,
  `(MetaOp = {Fold, Unfold}, meta_law)` and `(Sym2 = {Zero, One}, the_law)`, and the
  bijection `sym2_to_meta : Zero ↦ Fold, One ↦ Unfold` commutes with the operations
  (`same_law_at_every_level`). Both operations are NOR (`meta_law_eq_nor`,
  `TDLean.NumberTheory.Sym2.law_eq_nor`). So the file proves that two copies of the
  NOR magma on a 2-element set are isomorphic (`sym2MetaEquiv : Sym2 ≃ MetaOp`), plus
  three table entries.

  mathlib identification. `metaToBool : MetaOp ≃ Bool` (Fold ↦ false) carries `meta_law`
  to `fun a b => !(a || b)`; `sym2_to_meta` is `Sym2.toBool.trans metaToBool.symm`
  (`sym2MetaEquiv_eq`). `Sym2` and `the_law` are the shared `TDLean.NumberTheory.Sym2`
  and `Sym2.law` (verbatim the same table).

  Findings.
  * The header's "fold ∘ unfold = identity" and the table comment "identity passes
    through" are false: `meta_law Fold Unfold = Fold` and `meta_law Unfold Fold = Fold`,
    and `meta_law` has no identity element at all (`meta_law_no_identity`); it is not
    associative either (`meta_law_not_assoc`).
  * `meta_symbols_interchangeable` (named for interchangeability of the symbols) says
    `meta_law a a ≠ a` with witness `meta_law a a`: i.e. `x ↦ meta_law x x` is NOT
    (`meta_law_self`, an involution without fixed points). The genuine
    "interchangeability" — that swapping `Fold ↔ Unfold` is an automorphism — is false:
    `swap (meta_law Fold Unfold) ≠ meta_law (swap Fold) (swap Unfold)` (`swap_not_automorphism`).
    (Swapping turns NOR into NAND.)
-/
import TDLean.NumberTheory.Symbols

namespace TDLean.NumberTheory.ArithGeometry

-- choice-free `decide` over the enumerated types below (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- ORACLE: number-theory/arithgeometry.v : MetaOp. -/
inductive MetaOp | Fold | Unfold
  deriving DecidableEq, Fintype, Repr

instance : TDLean.Core.ListDecide.Enum MetaOp := ⟨[.Fold, .Unfold], fun a => by cases a <;> decide⟩

open MetaOp

/-- ORACLE: number-theory/arithgeometry.v : meta_law, verbatim. -/
def meta_law : MetaOp → MetaOp → MetaOp
  | Fold, Fold => Unfold
  | Unfold, Unfold => Fold
  | Fold, Unfold => Fold
  | Unfold, Fold => Fold

/-- ORACLE: number-theory/arithgeometry.v : fold_fold_is_unfold. -/
theorem fold_fold_is_unfold : meta_law Fold Fold = Unfold := rfl

/-- ORACLE: number-theory/arithgeometry.v : unfold_unfold_is_fold. -/
theorem unfold_unfold_is_fold : meta_law Unfold Unfold = Fold := rfl

/-- ORACLE: number-theory/arithgeometry.v : meta_symbols_interchangeable.
  What it says: `meta_law a a` differs from `a`. It does not say the symbols are
  interchangeable (see `swap_not_automorphism`); it says the diagonal of `meta_law` is
  negation (`meta_law_self`). -/
theorem meta_symbols_interchangeable : ∀ a : MetaOp, ∃ b : MetaOp, b ≠ a ∧ meta_law a a = b :=
  fun a => ⟨meta_law a a, by cases a <;> decide, rfl⟩

/-- ORACLE: number-theory/arithgeometry.v : Sym2 — the shared alphabet
  `TDLean.NumberTheory.Sym2`; `the_law` is `Sym2.law` (same table). -/
abbrev Sym2 := TDLean.NumberTheory.Sym2

/-- ORACLE: number-theory/arithgeometry.v : the_law (= `TDLean.NumberTheory.Sym2.law`). -/
abbrev the_law := TDLean.NumberTheory.Sym2.law

/-- ORACLE: number-theory/arithgeometry.v : sym2_to_meta, verbatim. -/
def sym2_to_meta : Sym2 → MetaOp
  | .Zero => Fold
  | .One => Unfold

/-- ORACLE: number-theory/arithgeometry.v : same_law_at_every_level.
  `sym2_to_meta` is a magma homomorphism `(Sym2, the_law) → (MetaOp, meta_law)`; it is a
  bijection (`sym2MetaEquiv`), so the two magmas are isomorphic. -/
theorem same_law_at_every_level (a b : Sym2) :
    sym2_to_meta (the_law a b) = meta_law (sym2_to_meta a) (sym2_to_meta b) := by
  revert a b; decide

/-! ## Identification and findings -/

/-- `Fold ↦ false`, `Unfold ↦ true`. -/
def metaToBool : MetaOp ≃ Bool where
  toFun | Fold => false | Unfold => true
  invFun | false => Fold | true => Unfold
  left_inv := by decide
  right_inv := by decide

/-- `meta_law` is NOR. -/
theorem meta_law_eq_nor (a b : MetaOp) :
    metaToBool (meta_law a b) = !(metaToBool a || metaToBool b) := by
  revert a b; decide

/-- `sym2_to_meta` as a bijection. -/
def sym2MetaEquiv : Sym2 ≃ MetaOp := TDLean.NumberTheory.Sym2.toBool.trans metaToBool.symm

theorem sym2MetaEquiv_eq (s : Sym2) : sym2MetaEquiv s = sym2_to_meta s := by
  revert s; decide

/-- `meta_law a a` is the negation of `a`. -/
theorem meta_law_self (a : MetaOp) : metaToBool (meta_law a a) = !metaToBool a := by
  revert a; decide

/-- Contrary to the header ("fold ∘ unfold = identity"), `meta_law` has no identity. -/
theorem meta_law_no_identity : ¬ ∃ e : MetaOp, ∀ a, meta_law e a = a := by
  decide

/-- `meta_law` is not associative. -/
theorem meta_law_not_assoc :
    ¬ ∀ a b c : MetaOp, meta_law (meta_law a b) c = meta_law a (meta_law b c) := by
  decide

/-- Swapping `Fold ↔ Unfold` is not an automorphism of `meta_law` (it maps NOR to NAND). -/
theorem swap_not_automorphism :
    let swap : MetaOp → MetaOp := fun | Fold => Unfold | Unfold => Fold
    swap (meta_law Fold Unfold) ≠ meta_law (swap Fold) (swap Unfold) := by
  decide

end TDLean.NumberTheory.ArithGeometry
