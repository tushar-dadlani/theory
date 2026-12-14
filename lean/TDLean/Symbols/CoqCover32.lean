/-
  TDLean.Symbols.CoqCover32 -- the unnamed results of `03-symbol-triangle/ThreeSymbolAlgebra.v`.

  Two kinds of results:
  * TABLE: the labels `Sym3`, `Op2`, `Angle`, `Op5` and the literal maps `sym_angle`,
    `op_angle`, `op5_axis`, `ops_on_axis` (`algebra_table`);
  * COVERED: `sym_add … sym_mod` are ℕ's `+ - * / %` (Rocq's `sym_div a 0 = 0` and
    `sym_mod a 0 = a` are exactly Lean's `a / 0` and `a % 0`, `sym_div_eq`, `sym_mod_eq`),
    so the eleven arithmetic laws are core `Nat` lemmas (`nat_laws`).

  Honest reading: "three symbols force five operations" is the assertion of a 5-entry table
  `op5_axis`; nothing derives `+ - * / %` from three symbols. `euclidean_identity` needs no
  `b > 0` (`nat_laws`, first conjunct, holds for every `b`). `algebra_closure` is "every
  function has a value".

  Tier: L1.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.CoqCover32

inductive Sym3 | I | N | F
  deriving DecidableEq, Fintype, Repr
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym3 :=
  ⟨Sym3.enumList, fun x => List.mem_of_getElem? (Sym3.enumList_getElem?_ctorIdx_eq x)⟩
inductive Op2 | OR | AND
  deriving DecidableEq, Fintype, Repr
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Op2 :=
  ⟨Op2.enumList, fun x => List.mem_of_getElem? (Op2.enumList_getElem?_ctorIdx_eq x)⟩
inductive Angle | Ang0 | Ang90 | Ang45
  deriving DecidableEq, Fintype, Repr
inductive Op5 | ADD | SUB | MUL | DIV | MOD
  deriving DecidableEq, Fintype, Repr
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Op5 :=
  ⟨Op5.enumList, fun x => List.mem_of_getElem? (Op5.enumList_getElem?_ctorIdx_eq x)⟩

open Sym3 Op2 Angle Op5

def sym_angle : Sym3 → Angle | I => Ang0 | N => Ang90 | F => Ang45
def op_angle : Op2 → Angle | OR => Ang0 | AND => Ang90
def op5_axis : Op5 → Angle
  | ADD => Ang0 | SUB => Ang0 | MUL => Ang90 | DIV => Ang45 | MOD => Ang90
def ops_on_axis : Angle → ℕ | Ang0 => 2 | Ang90 => 2 | Ang45 => 1

def sym_div (a b : ℕ) : ℕ := match b with | 0 => 0 | _ => a / b
def sym_mod (a b : ℕ) : ℕ := match b with | 0 => a | _ => a % b

theorem sym_div_eq (a b : ℕ) : sym_div a b = a / b := by cases b <;> simp [sym_div]
theorem sym_mod_eq (a b : ℕ) : sym_mod a b = a % b := by cases b <;> simp [sym_mod]

/-- The label tables.
  ORACLE: 03-symbol-triangle/ThreeSymbolAlgebra.v : exactly_three_symbols symbols_distinct two_operators_distinct sym_op_axis_correspondence F_is_diagonal add_sub_on_0deg mul_mod_on_90deg div_on_diagonal five_ops_distinct ops_count_by_axis ops_axis_assignment -/
theorem algebra_table :
    (∀ s : Sym3, s = I ∨ s = N ∨ s = F) ∧ (I ≠ N ∧ N ≠ F ∧ I ≠ F) ∧ OR ≠ AND ∧
    (sym_angle I = op_angle OR ∧ sym_angle N = op_angle AND) ∧
    (sym_angle F = Ang45 ∧ ∀ o, op_angle o ≠ Ang45) ∧
    (op5_axis ADD = Ang0 ∧ op5_axis SUB = Ang0) ∧
    (op5_axis MUL = Ang90 ∧ op5_axis MOD = Ang90) ∧
    (op5_axis DIV = Ang45 ∧ ∀ o, o ≠ DIV → op5_axis o ≠ Ang45) ∧
    (ADD ≠ SUB ∧ ADD ≠ MUL ∧ ADD ≠ DIV ∧ ADD ≠ MOD ∧ SUB ≠ MUL ∧ SUB ≠ DIV ∧ SUB ≠ MOD ∧
      MUL ≠ DIV ∧ MUL ≠ MOD ∧ DIV ≠ MOD) ∧
    ops_on_axis Ang0 + ops_on_axis Ang90 + ops_on_axis Ang45 = 5 ∧
    (op5_axis ADD = Ang0 ∧ op5_axis SUB = Ang0 ∧ op5_axis MUL = Ang90 ∧
      op5_axis MOD = Ang90 ∧ op5_axis DIV = Ang45) := by
  decide

/-- The arithmetic laws, from core `Nat` lemmas (`Nat.div_add_mod`, `Nat.mod_lt`,
  `Nat.mod_mod`, `Nat.dvd_iff_mod_eq_zero`, …). The Euclidean identity holds for all `b`.
  ORACLE: 03-symbol-triangle/ThreeSymbolAlgebra.v : add_comm add_assoc add_identity sub_reverses_add add_sub_self mul_comm mul_assoc mul_identity mul_dist_add mul_absorb euclidean_identity mod_bounded div_exact_iff_mod_zero div_mul_mod_roundtrip mod_idempotent algebra_closure three_symbols_two_ops_five_arith -/
theorem nat_laws :
    (∀ a b : ℕ, sym_div a b * b + sym_mod a b = a) ∧
    (∀ a b : ℕ, b > 0 → sym_mod a b < b) ∧
    (∀ a b : ℕ, b > 0 → (sym_mod a b = 0 ↔ ∃ k, a = k * b)) ∧
    (∀ a b : ℕ, b > 0 → sym_mod (sym_mod a b) b = sym_mod a b) ∧
    (∀ a b : ℕ, a + b = b + a) ∧ (∀ a b c : ℕ, a + (b + c) = a + b + c) ∧
    (∀ a : ℕ, a + 0 = a ∧ 0 + a = a) ∧ (∀ a b : ℕ, a + b - b = a) ∧ (∀ a : ℕ, a - a = 0) ∧
    (∀ a b : ℕ, a * b = b * a) ∧ (∀ a b c : ℕ, a * (b * c) = a * b * c) ∧
    (∀ a : ℕ, a * 1 = a ∧ 1 * a = a) ∧ (∀ a b c : ℕ, a * (b + c) = a * b + a * c) ∧
    (∀ a : ℕ, a * 0 = 0 ∧ 0 * a = 0) ∧
    (∀ (op : Op5) (a b : ℕ), ∃ r : ℕ, match op with
      | ADD => r = a + b | SUB => r = a - b | MUL => r = a * b
      | DIV => r = sym_div a b | MOD => r = sym_mod a b) := by
  refine ⟨fun a b => ?_, fun a b hb => ?_, fun a b hb => ?_, fun a b hb => ?_, Nat.add_comm,
    fun a b c => (Nat.add_assoc a b c).symm, fun a => ⟨Nat.add_zero a, Nat.zero_add a⟩,
    Nat.add_sub_cancel, Nat.sub_self, Nat.mul_comm, fun a b c => (Nat.mul_assoc a b c).symm,
    fun a => ⟨Nat.mul_one a, Nat.one_mul a⟩, Nat.left_distrib,
    fun a => ⟨Nat.mul_zero a, Nat.zero_mul a⟩, fun op a b => ?_⟩
  · rw [sym_div_eq, sym_mod_eq, Nat.mul_comm]; exact Nat.div_add_mod a b
  · rw [sym_mod_eq]; exact Nat.mod_lt a hb
  · rw [sym_mod_eq, ← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, by rw [hk, Nat.mul_comm]⟩,
      fun ⟨k, hk⟩ => ⟨k, by rw [hk, Nat.mul_comm]⟩⟩
  · rw [sym_mod_eq, sym_mod_eq]; exact Nat.mod_mod a b
  · cases op <;> exact ⟨_, rfl⟩

end TDLean.Symbols.CoqCover32
