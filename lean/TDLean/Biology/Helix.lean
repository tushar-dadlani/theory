/-
  TDLean.Biology.Helix -- the "double helix" of `biology/NANDDoubleHelix.v` and
  `biology/double_helix.v`: Boolean gates on a bit paired with its complement, and a
  six-element "helix" `Sym2 × Sym3`.

  ORACLE: biology/NANDDoubleHelix.v, biology/double_helix.v

  WHAT THE ROCQ FILES PROVE.
  * `NANDDoubleHelix.v` (0 admits): a bit `a` is stored with its complement `¬a`
    (`make_helix a k = (a, ¬a, k)`); NAND is the OR of the complements (De Morgan), and
    NOT/AND/OR/XOR and a full adder are checked on the 2–8 Boolean cases. No biology:
    the "strands" are the even and odd positions `2k`, `2k+1`.
  * `double_helix.v` (7 admits): `Sym2 = {Zero, One}` with `the_law2`, `Sym3 = {A, B, C}`
    with `the_law3`, `Helix6 = Sym2 × Sym3`, `helix_pos (op, od) = 3·bit + trit`. The header
    says `Sym2 = ℤ/2`, `Sym3 = ℤ/3`, `Helix6 ≅ ℤ/6` "by CRT". In fact:
    - `the_law2` is NOR (`law2_eq_nor`). It is not associative, has no identity and `Zero`
      is not an inverse, so the admitted `law2_assoc`, `law2_identity`,
      `law2_self_inverse`, `operator_strand_period2` are **false**; each one is a closed
      false statement, so the file's context is **inconsistent** (`double_helix_inconsistent`).
    - `the_law3` IS ℤ/3, but with identity `C`, not `A`: `law3_identity` (admitted) is
      false, and the true statement is `law3_C_identity` / `law3_hom`.
    - `helix_op_assoc` and `helix_identity_left` are "proved" from those admits and are
      false (`helix_op_assoc_false`, `helix_identity_left_false`); `helix_pos_mod6`
      (admitted) is false.
    - `helix_pos = 3·bit + trit` is a mixed-radix code, not the CRT map: the operator is
      `pos / 3`, not `pos mod 2` (`crt_operator_recovery` admitted and false;
      `operator_recovery` is the true form). `generator_order6` holds only because the
      table is computed (true by evaluation).

  HERE. The honest content: the gate identities, the full adder, the bijection
  `helix_pos : Sym2 × Sym3 ≃ {0,…,5}`, and the repaired group: XOR on `Sym2` and `the_law3`
  on `Sym3`, under the genuine CRT map `(3·bit + 4·z₃) mod 6`, is a group isomorphic to ℤ/6
  (`crtPos_hom`, `crtPos_bij`).
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Biology.Helix

/-! ## `NANDDoubleHelix.v` -- gates on a bit and its complement -/

/-- ORACLE: biology/NANDDoubleHelix.v : nand -/
def nand (a b : Bool) : Bool := !(a && b)

/-- NOT, AND, OR, XOR from NAND.
  ORACLE: biology/NANDDoubleHelix.v : nand_00, nand_01, nand_10, nand_11,
  not_from_nand_correct, and_from_nand_correct, or_from_nand_correct, xor_from_nand_correct -/
theorem nand_universal (a b : Bool) :
    nand a a = !a ∧ nand (nand a b) (nand a b) = (a && b) ∧
      nand (nand a a) (nand b b) = (a || b) ∧
      nand (nand a (nand a b)) (nand b (nand a b)) = xor a b := by
  cases a <;> cases b <;> decide

/-- The record of `NANDDoubleHelix.v` (the `helix_val` field duplicates `helix_f` and is dropped).
  ORACLE: biology/NANDDoubleHelix.v : HelixBit -/
structure HelixBit where
  f : Bool
  n : Bool
  rank : Nat
  deriving DecidableEq, Repr

/-- ORACLE: biology/NANDDoubleHelix.v : make_helix -/
def makeHelix (a : Bool) (k : Nat) : HelixBit := ⟨a, !a, k⟩

/-- ORACLE: biology/NANDDoubleHelix.v : helix_nand -/
def helixNand (ha hb : HelixBit) : Bool := ha.n || hb.n

/-- ORACLE: biology/NANDDoubleHelix.v : helix_xor -/
def helixXor (ha hb : HelixBit) : Bool := (ha.f || hb.f) && (ha.n || hb.n)

/-- ORACLE: biology/NANDDoubleHelix.v : helix_full_adder -/
def helixFullAdder (ha hb : HelixBit) (carry : Bool) : Bool × Bool :=
  let xab := helixXor ha hb
  (xor xab carry, !(helixNand ha hb) || (xab && carry))

/-- "NAND as the OR of the complement strands" is De Morgan; the other helix gates likewise.
  ORACLE: biology/NANDDoubleHelix.v : helix_nand_correct, helix_and_correct, helix_or_correct,
  helix_xor_correct, helix_not_correct, all_ops_from_two_strands, helix_complement -/
theorem helix_gates (a b : Bool) (k : Nat) :
    helixNand (makeHelix a k) (makeHelix b k) = nand a b ∧
      (!(helixNand (makeHelix a k) (makeHelix b k))) = (a && b) ∧
      ((makeHelix a k).f || (makeHelix b k).f) = (a || b) ∧
      helixXor (makeHelix a k) (makeHelix b k) = xor a b ∧
      (makeHelix a k).n = !(makeHelix a k).f := by
  cases a <;> cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The full adder adds: `s + 2·cout = a + b + cin`.
  ORACLE: biology/NANDDoubleHelix.v : helix_full_adder_correct -/
theorem helixFullAdder_correct (a b c : Bool) (k : Nat) :
    (helixFullAdder (makeHelix a k) (makeHelix b k) c).1.toNat +
        2 * (helixFullAdder (makeHelix a k) (makeHelix b k) c).2.toNat =
      a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The two "strands" are the even and odd positions.
  ORACLE: biology/NANDDoubleHelix.v : f_strand_is_i_phase, n_strand_is_n_phase,
  strands_are_halfstep_apart, helix_period_two -/
theorem strand_parity (k : Nat) : (2 * k) % 2 = 0 ∧ (2 * k + 1) % 2 = 1 := by
  constructor <;> omega

/-! ## `double_helix.v` -- `Sym2`, `Sym3`, `Helix6` -/

/-- ORACLE: biology/double_helix.v : Sym2 -/
inductive Sym2 | zero | one
  deriving DecidableEq, Repr, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym2 :=
  ⟨Sym2.enumList, fun x => List.mem_of_getElem? (Sym2.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: biology/double_helix.v : Sym3 -/
inductive Sym3 | A | B | C
  deriving DecidableEq, Repr, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym3 :=
  ⟨Sym3.enumList, fun x => List.mem_of_getElem? (Sym3.enumList_getElem?_ctorIdx_eq x)⟩

open Sym2 Sym3

/-- ORACLE: biology/double_helix.v : the_law2 -/
def law2 : Sym2 → Sym2 → Sym2
  | zero, zero => one
  | one, one => zero
  | _, _ => zero

/-- ORACLE: biology/double_helix.v : bit_of -/
def bitOf : Sym2 → Nat
  | zero => 0
  | one => 1

/-- `the_law2` is NOR, not the group ℤ/2 claimed in the header.
  ORACLE: biology/double_helix.v : the_law2, law2_comm -/
theorem law2_eq_nor (a b : Sym2) :
    bitOf (law2 a b) = (!(decide (bitOf a = 1) || decide (bitOf b = 1))).toNat ∧
      law2 a b = law2 b a := by
  cases a <;> cases b <;> decide

/-- ORACLE: biology/double_helix.v:73 law2_assoc -/
theorem law2_assoc_false : ¬ ∀ a b c : Sym2, law2 (law2 a b) c = law2 a (law2 b c) := by
  decide

/-- No element of `Sym2` is an identity for `the_law2`; in particular not `Zero`.
  ORACLE: biology/double_helix.v:80 law2_identity -/
theorem law2_identity_false : ¬ ∃ e : Sym2, ∀ a, law2 e a = a := by decide

/-- ORACLE: biology/double_helix.v:86 law2_self_inverse -/
theorem law2_self_inverse_false : ¬ ∀ a : Sym2, law2 a a = zero := by decide

/-- ORACLE: biology/double_helix.v:279 operator_strand_period2 -/
theorem operator_strand_period2_false : ¬ ∀ op : Sym2, law2 (law2 op op) zero = zero := by
  decide

/-- ORACLE: biology/double_helix.v : the_law3 -/
def law3 : Sym3 → Sym3 → Sym3
  | A, A => B | A, B => C | A, C => A
  | B, A => C | B, B => A | B, C => B
  | C, A => A | C, B => B | C, C => C

/-- ORACLE: biology/double_helix.v : trit_of -/
def tritOf : Sym3 → Nat
  | A => 0 | B => 1 | C => 2

/-- The value of `the_law3` in ℤ/3: `A ↦ 1`, `B ↦ 2`, `C ↦ 0`.
  ORACLE: biology/double_helix.v -- auxiliary to this port -/
def z3 : Sym3 → Fin 3
  | A => 1 | B => 2 | C => 0

/-- `the_law3` is ℤ/3 (commutative, associative, via `z3`), with identity `C`.
  ORACLE: biology/double_helix.v : law3_comm, law3_assoc, C_is_only_fixpoint, rotate3_order3 -/
theorem law3_hom (a b : Sym3) : z3 (law3 a b) = z3 a + z3 b := by
  cases a <;> cases b <;> decide

/-- ORACLE: biology/double_helix.v -- auxiliary to this port -/
theorem z3_bijective : Function.Bijective z3 := by decide

/-- The identity of `the_law3` is `C`.
  ORACLE: biology/double_helix.v : C_is_only_fixpoint -/
theorem law3_C_identity (a : Sym3) : law3 C a = a ∧ law3 a C = a := by cases a <;> decide

/-- `A` is not the identity.
  ORACLE: biology/double_helix.v:116 law3_identity -/
theorem law3_identity_false : ¬ ∀ a : Sym3, law3 A a = a := by decide

/-- The closed false admits of `double_helix.v` make its context inconsistent: any one of them
  proves `False`.
  ORACLE: biology/double_helix.v:73 law2_assoc, :80 law2_identity, :86 law2_self_inverse,
  :116 law3_identity, :279 operator_strand_period2 -/
theorem double_helix_inconsistent :
    ((∀ a b c : Sym2, law2 (law2 a b) c = law2 a (law2 b c)) → False) ∧
      ((∀ a : Sym2, law2 zero a = a) → False) ∧
      ((∀ a : Sym2, law2 a a = zero) → False) ∧
      ((∀ a : Sym3, law3 A a = a) → False) ∧
      ((∀ op : Sym2, law2 (law2 op op) zero = zero) → False) :=
  ⟨law2_assoc_false, fun h => law2_identity_false ⟨zero, h⟩, law2_self_inverse_false,
    law3_identity_false, operator_strand_period2_false⟩

/-- ORACLE: biology/double_helix.v : Helix6 -/
abbrev Helix6 := Sym2 × Sym3

/-- ORACLE: biology/double_helix.v : helix_pos -/
def helixPos (h : Helix6) : Nat := 3 * bitOf h.1 + tritOf h.2

/-- `helix_pos` is a bijection onto `{0,…,5}`; position 5 is exactly `(One, C)`.
  ORACLE: biology/double_helix.v : helix_positions_distinct, helix_pos_bounded,
  termination_position_is_unique -/
theorem helixPos_bij :
    (∀ h₁ h₂ : Helix6, helixPos h₁ = helixPos h₂ → h₁ = h₂) ∧ (∀ h, helixPos h ≤ 5) ∧
      (∀ n ≤ 5, ∃ h, helixPos h = n) ∧ (∀ h, helixPos h = 5 ↔ h = (one, C)) := by
  refine ⟨by decide, by decide, ?_, by decide⟩
  intro n hn
  have : ∀ n : Fin 6, ∃ h, helixPos h = n := by decide
  exact this ⟨n, by omega⟩

/-- ORACLE: biology/double_helix.v : helix_op -/
def helixOp (h₁ h₂ : Helix6) : Helix6 := (law2 h₁.1 h₂.1, law3 h₁.2 h₂.2)

/-- ORACLE: biology/double_helix.v:236 helix_op_assoc (proved in Rocq from the false `law2_assoc`) -/
theorem helix_op_assoc_false :
    ¬ ∀ h₁ h₂ h₃ : Helix6, helixOp (helixOp h₁ h₂) h₃ = helixOp h₁ (helixOp h₂ h₃) := by
  decide

/-- `(Zero, A)` is not a left identity.
  ORACLE: biology/double_helix.v:259 helix_identity_left -/
theorem helix_identity_left_false : ¬ ∀ h : Helix6, helixOp (zero, A) h = h := by decide

/-- ORACLE: biology/double_helix.v:316 helix_pos_mod6 -/
theorem helix_pos_mod6_false :
    ¬ ∀ h₁ h₂ : Helix6, helixPos (helixOp h₁ h₂) % 6 = (helixPos h₁ + helixPos h₂) % 6 := by
  decide

/-- ORACLE: biology/double_helix.v : pos_to_op -/
def posToOp (n : Nat) : Sym2 := if n % 2 = 0 then zero else one

/-- ORACLE: biology/double_helix.v:336 crt_operator_recovery -/
theorem crt_operator_recovery_false : ¬ ∀ h : Helix6, posToOp (helixPos h) = h.1 := by decide

/-- The true recoveries: operator = `pos / 3`, operand = `pos mod 3`.
  ORACLE: biology/double_helix.v : crt_operand_recovery, crt_operator_recovery -/
theorem operator_recovery (h : Helix6) :
    helixPos h / 3 = bitOf h.1 ∧ helixPos h % 3 = tritOf h.2 := by
  obtain ⟨a, b⟩ := h; cases a <;> cases b <;> decide

/-- ORACLE: biology/double_helix.v : helix_power -/
def helixPower (h : Helix6) : Nat → Helix6
  | 0 => (zero, A)
  | n + 1 => helixOp h (helixPower h n)

/-- True by evaluation of the (non-group) table.
  ORACLE: biology/double_helix.v : generator_order6 -/
theorem generator_order6 : helixPower (one, B) 6 = (zero, A) := by decide

/-- ORACLE: biology/double_helix.v : encode_helix -/
def encodeHelix (rank : Nat) (h : Helix6) : Nat := 6 * rank + helixPos h

/-- ORACLE: biology/double_helix.v : master_helix_theorem, helix_rank_period,
  helix_termination_encodes_max, helix_identity_encodes_base, operator_advance_spacing,
  operand_A_to_B_spacing, operand_B_to_C_spacing -/
theorem encodeHelix_facts (rank : Nat) (h : Helix6) :
    encodeHelix rank h = 6 * rank + 3 * bitOf h.1 + tritOf h.2 ∧
      encodeHelix (rank + 1) h = encodeHelix rank h + 6 := by
  constructor <;> simp [encodeHelix, helixPos] <;> ring

/-! ### The repaired group: XOR on `Sym2`, `the_law3` on `Sym3`, the genuine CRT map -/

/-- XOR on `Sym2`: the group ℤ/2.
  ORACLE: biology/double_helix.v -- auxiliary to this port -/
def xor2 : Sym2 → Sym2 → Sym2
  | zero, a => a
  | one, zero => one
  | one, one => zero

/-- The repaired product law.
  ORACLE: biology/double_helix.v -- auxiliary to this port -/
def fixedOp (h₁ h₂ : Helix6) : Helix6 := (xor2 h₁.1 h₂.1, law3 h₁.2 h₂.2)

/-- The CRT map `ℤ/2 × ℤ/3 → ℤ/6`, `(b, t) ↦ 3b + 4t mod 6`.
  ORACLE: biology/double_helix.v -- auxiliary to this port -/
def crtPos (h : Helix6) : Nat := (3 * bitOf h.1 + 4 * (z3 h.2).val) % 6

/-- The CRT map is a homomorphism to addition mod 6 and a bijection onto `{0,…,5}`: this is
  the `ℤ/2 × ℤ/3 ≅ ℤ/6` the header claims, after replacing NOR by XOR and the position code
  by the CRT map. Absent in Rocq.
  ORACLE: biology/double_helix.v : helix_op, helix_pos -/
theorem crtPos_hom (h₁ h₂ : Helix6) :
    crtPos (fixedOp h₁ h₂) = (crtPos h₁ + crtPos h₂) % 6 := by
  revert h₁ h₂; decide

/-- ORACLE: biology/double_helix.v : helix_positions_distinct -/
theorem crtPos_bij :
    (∀ h₁ h₂ : Helix6, crtPos h₁ = crtPos h₂ → h₁ = h₂) ∧ (∀ h, crtPos h < 6) ∧
      crtPos (zero, C) = 0 := by
  refine ⟨by decide, by decide, by decide⟩

end TDLean.Biology.Helix
