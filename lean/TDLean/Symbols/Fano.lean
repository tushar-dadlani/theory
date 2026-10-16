/-
  TDLean.Symbols.Fano -- seven symbols as the Fano plane PG(2, 2).

  `03-symbol-triangle/fanoplanetriadic.v` encodes seven symbols as the seven nonzero vectors
  of `{0,1}³` and calls three of them a line when their XOR is zero; `FanoRayBundle.v` lists
  the seven lines. Rocq checks the encoding is injective and nonzero, and checks each listed
  line by evaluation. It never proves the plane axioms. Here, over `(ZMod 2)³`:

  * the encoding is a bijection onto the nonzero vectors (`sym7_equiv_nonzero`);
  * the seven lines of `FanoRayBundle.v` are exactly the collinear triples
    (`collinear_iff_mem_lines`);
  * two distinct points lie on exactly one line (`two_points_one_line`), and two distinct
    lines meet in exactly one point (`two_lines_one_point`) -- so it is a projective plane.

  `fanoplanetriadic.v : fano_line_Map_I_out_N_in` (Admitted) is **false**:
  `(1,1,1) + (1,1,0) + (0,1,0) = (0,1,1)` (`fano_line_Map_I_out_N_in_false`). The line through
  `Map` and `I_out` is `{F_in, I_out, Map}` (`FanoRayBundle.v : fano_line_6`).
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide

namespace TDLean.Symbols.Fano

/-- The ambient space `GF(2)³`. -/
abbrev V := ZMod 2 × ZMod 2 × ZMod 2

/-- ORACLE: 03-symbol-triangle/fanoplanetriadic.v : Sym7, verbatim. -/
inductive Sym7 | I_in | N_in | F_in | Map | I_out | N_out | F_out
  deriving DecidableEq, Fintype, Repr

open Sym7

/-- ORACLE: fanoplanetriadic.v : sym7_to_vec (= FanoRayBundle.v : FP_*), verbatim. -/
def toVec : Sym7 → V
  | I_in => (1, 0, 0) | N_in => (0, 1, 0) | F_in => (0, 0, 1) | Map => (1, 1, 1)
  | I_out => (1, 1, 0) | N_out => (0, 1, 1) | F_out => (1, 0, 1)

/-- The inverse of `toVec` on nonzero vectors, as a table (`0` goes to `F_out`, unused). -/
def ofVec (v : V) : Sym7 :=
  if v = (1, 0, 0) then I_in else if v = (0, 1, 0) then N_in else if v = (0, 0, 1) then F_in
  else if v = (1, 1, 1) then Map else if v = (1, 1, 0) then I_out else if v = (0, 1, 1) then N_out
  else F_out

section
-- `(ZMod 2)³` enumerated (TDLean.Core.ListDecide), so the check below avoids `ZMod.fintype`
instance : TDLean.Core.ListDecide.Enum (ZMod 2) :=
  inferInstanceAs (TDLean.Core.ListDecide.Enum (Fin 2))

attribute [local instance high] TDLean.Core.ListDecide.decForall

theorem toVec_ofVec : ∀ v : V, v ≠ 0 → toVec (ofVec v) = v := by decide

end

/-- ORACLE: fanoplanetriadic.v : sym7_exhausts_nonzero_GF2_3 (nonzero) + sym7_vecs_distinct
  (injective), strengthened: the encoding is onto the nonzero vectors as well. The inverse is
  the explicit table `ofVec` (`Equiv.ofBijective` would choose it with `Classical.choice`). -/
def sym7_equiv_nonzero : Sym7 ≃ {v : V // v ≠ 0} where
  toFun s := ⟨toVec s, by cases s <;> decide⟩
  invFun v := ofVec v.1
  left_inv s := by cases s <;> rfl
  right_inv v := Subtype.ext (toVec_ofVec v.1 v.2)

/-- ORACLE: fanoplanetriadic.v : on_fano_line (XOR of the three vectors is zero). -/
def OnLine (a b c : Sym7) : Prop := toVec a + toVec b + toVec c = 0

instance (a b c : Sym7) : Decidable (OnLine a b c) := inferInstanceAs (Decidable (_ = _))

/-! The plane-axiom checks below are kernel `decide`. mathlib's derived `Fintype Sym7` and
`Finset.decidableEq` both depend on `Classical.choice` (LEDGER §2), so this file decides
`∀ a : Sym7` and equality of `Finset Sym7` through the explicit list of the seven points instead;
the checks are then choice-free. -/

/-- The seven points, listed. -/
def allSym7 : List Sym7 := [I_in, N_in, F_in, Map, I_out, N_out, F_out]

theorem mem_allSym7 (a : Sym7) : a ∈ allSym7 := by cases a <;> decide

/-- `∀ a : Sym7` decided through `allSym7` (the list instance is passed explicitly: instance
  search would otherwise pick the derived `Fintype Sym7`, which uses choice). -/
@[reducible] def decForallSym7 (P : Sym7 → Prop) [DecidablePred P] : Decidable (∀ a, P a) :=
  @decidable_of_iff _ _ ⟨fun h a => h a (mem_allSym7 a), fun h a _ => h a⟩
    (List.decidableBAll P allSym7)

/-- Equality of `Finset Sym7` decided pointwise through `allSym7`. -/
@[reducible] def decEqFinsetSym7 : DecidableEq (Finset Sym7) := fun s t =>
  @decidable_of_iff _ _ ⟨fun h => Finset.ext fun a => h a (mem_allSym7 a), fun h _ _ => h ▸ Iff.rfl⟩
    (List.decidableBAll (fun a => a ∈ s ↔ a ∈ t) allSym7)

attribute [local instance high] decForallSym7 decEqFinsetSym7

/-- ORACLE: 03-symbol-triangle/FanoRayBundle.v : fano_line_1 … fano_line_7, as a list. -/
def lines : List (Finset Sym7) :=
  [{I_in, N_in, I_out}, {I_in, F_in, F_out}, {I_in, N_out, Map}, {N_in, F_in, N_out},
   {N_in, F_out, Map}, {F_in, I_out, Map}, {I_out, N_out, F_out}]

/-- ORACLE: FanoRayBundle.v : fano_line_1 … fano_line_7 (each listed triple XORs to zero),
  strengthened to: a triple is collinear iff it is one of the seven. (No distinctness
  hypothesis is needed: if two points coincide the sum is the third, nonzero, vector.) -/
theorem collinear_iff_mem_lines : ∀ a b c : Sym7, OnLine a b c ↔ {a, b, c} ∈ lines := by
  decide

/-- ORACLE: 03-symbol-triangle/fanoplanetriadic.v : fano_line_Map_I_out_N_in -- Admitted
  there, and false: `(1,1,1) + (1,1,0) + (0,1,0) = (0,1,1) ≠ 0`. -/
theorem fano_line_Map_I_out_N_in_false : ¬ OnLine Map I_out N_in := by decide

/-- Two distinct points lie on exactly one line. -/
theorem two_points_one_line :
    ∀ a b : Sym7, a ≠ b → ∃ l ∈ lines, a ∈ l ∧ b ∈ l ∧
      ∀ l' ∈ lines, a ∈ l' → b ∈ l' → l' = l := by
  decide

/-- Two distinct lines meet in exactly one point. -/
theorem two_lines_one_point : ∀ l₁ ∈ lines, ∀ l₂ ∈ lines, l₁ ≠ l₂ → (l₁ ∩ l₂).card = 1 := by
  decide

/-- Seven lines, three points on each, three lines through each point. -/
theorem counts :
    lines.length = 7 ∧ (∀ l ∈ lines, l.card = 3) ∧
      ∀ p : Sym7, (lines.filter (p ∈ ·)).length = 3 := by
  decide

end TDLean.Symbols.Fano
