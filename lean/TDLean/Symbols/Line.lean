/-
  TDLean.Symbols.Line -- step 2 of the symbol ladder: two symbols, the line and its half-step.

  What `02-symbol-line/` proves, once the prose is set aside:

      Rocq                                        | here
      --------------------------------------------|----------------------------------------
      `set2sym.v` : `Sym2`, `compose2`            | `Sym2 ≃ Bool`, `compose2 ↦ &&` (AND;
                                                  |   not the NOR `the_law` of number-theory/)
      `set2sym.v` : `set2_duality`                | De Morgan
      `HalfStepImplications.v` : `IN`, `op_IN`,   | `IN ≃* Multiplicative (ZMod 2)`
        `IN_iso_Z2_op`                            |
      `HalfStepRecovery.v` : five routes to ½     | linear algebra over ℚ and ℝ
      `encoding_any_symbol.v` : `2r + i`          | `Nat.div_add_mod`; `log₂(2n) = log₂ n + 1`
      `VariableEncodingPerStep.v`                 | binary digits round-trip

  `set2sym.v : set2_halfstep_forced` is the statement `1 + 1 = 2` and is not ported.
  `encoding_any_sym_same_same.v` has two Admitted lemmas that are false
  (`same_encodes_to_halfstep`, `swap_preserves_encoding`; LEDGER.md §3.4) and is not ported;
  `encoding_any_symbol_variant.v` is a byte-identical copy of `encoding_any_symbol.v`.
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import TDLean.NumberTheory.ZModChoiceFree
import TDLean.Core.ListDecide

namespace TDLean.Symbols.Line

/-! ## `Sym2 = {0, 1}`, composition is AND -/

/-- ORACLE: 02-symbol-line/set2sym.v : Sym2, verbatim. -/
inductive Sym2 | S_zero | S_one
  deriving DecidableEq, Fintype, Repr
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym2 :=
  ⟨Sym2.enumList, fun x => List.mem_of_getElem? (Sym2.enumList_getElem?_ctorIdx_eq x)⟩

namespace Sym2

/-- ORACLE: set2sym.v : compose2, verbatim ("0 absorbs, 1 is identity"). -/
def compose2 : Sym2 → Sym2 → Sym2
  | S_zero, _ => S_zero
  | _, S_zero => S_zero
  | S_one, S_one => S_one

/-- `S_zero ↦ false`, `S_one ↦ true`. -/
def toBool : Sym2 ≃ Bool where
  toFun | S_zero => false | S_one => true
  invFun | false => S_zero | true => S_one
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- `compose2` is Boolean AND. (The `Sym2` of `number-theory/` composes by NOR instead --
  `TDLean.NumberTheory.Sym2.law`; the two files share a name, not a structure.) -/
theorem compose2_eq_and (a b : Sym2) : toBool (compose2 a b) = (toBool a && toBool b) := by
  cases a <;> cases b <;> rfl

/-- ORACLE: set2sym.v : set2_duality, verbatim (De Morgan). -/
theorem set2_duality (a b : Bool) :
    (a || b) = !(!a && !b) ∧ (a && b) = !(!a || !b) := by
  revert a b; decide

/-- ORACLE: set2sym.v : set2_is_line -- two distinct elements, and every element is one of
  them. Same statement. -/
theorem set2_is_line :
    S_zero ≠ S_one ∧ (∀ s : Sym2, s = S_zero ∨ s = S_one) ∧
      (∀ s₁ s₂ s₃ : Sym2, s₁ = s₂ ∨ s₂ = s₃ ∨ s₁ = s₃) :=
  ⟨Sym2.noConfusion, fun | .S_zero => .inl rfl | .S_one => .inr rfl,
   fun s₁ s₂ s₃ => by
    cases s₁ <;> cases s₂ <;> cases s₃ <;>
      first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)⟩

end Sym2

/-! ## `{I, N}` is the group of order 2 -/

/-- ORACLE: 02-symbol-line/HalfStepImplications.v : IN, verbatim. -/
inductive IN | elt_I | elt_N
  deriving DecidableEq, Fintype, Repr

namespace IN

/-- ORACLE: HalfStepImplications.v : op_IN, verbatim. -/
def op : IN → IN → IN
  | elt_I, x => x
  | x, elt_I => x
  | elt_N, elt_N => elt_I

instance : Mul IN := ⟨op⟩

/-- ORACLE: HalfStepImplications.v : to_Z2 (0 for I, 1 for N), as an equivalence. -/
instance : TDLean.Core.ListDecide.Enum IN := ⟨[.elt_I, .elt_N], fun a => by cases a <;> decide⟩

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

def toZ2 : IN ≃ ZMod 2 where
  toFun | elt_I => 0 | elt_N => 1
  invFun x := if x = 0 then elt_I else elt_N
  left_inv a := by cases a <;> rfl
  right_inv := (by decide : ∀ x : ZMod 2,
    (match (if x = 0 then elt_I else elt_N : IN) with | elt_I => 0 | elt_N => 1) = x)

/-- ORACLE: HalfStepImplications.v : IN_iso_Z2_op + half_step_generates_Z2.
  Rocq checks the group axioms and that `to_Z2` turns `op_IN` into `+ mod 2`; here that is
  one statement: `({I, N}, op_IN)` is isomorphic to `ℤ/2` (written multiplicatively). -/
def mulEquiv : IN ≃* Multiplicative (ZMod 2) :=
  { toZ2.trans Multiplicative.ofAdd with map_mul' := by decide }

/-- So `op_IN` is a group law: associativity is inherited, not re-checked. -/
instance : CommGroup IN := mulEquiv.toEquiv.commGroup

end IN

/-! ## The half-step: every route lands on ½ -/

/-- ORACLE: 02-symbol-line/HalfStepRecovery.v : half_step_uniquely_determined.
  Five conditions -- reflection fixed point, self-inverse step, bisector, mean, zero of
  `2x − 1` -- each pin the value to ½. Rocq states this over `Q` with setoid `==`;
  here over `ℚ` with `=`, where the two agree. -/
theorem half_step_uniquely_determined (s₁ s₂ s₃ s₄ s₅ : ℚ)
    (h₁ : s₁ = 1 - s₁) (h₂ : s₂ + s₂ = 1) (h₃ : s₃ = (0 + 1) / 2) (h₄ : s₄ = (0 + 1) / 2)
    (h₅ : 2 * s₅ - 1 = 0) :
    s₁ = s₂ ∧ s₂ = s₃ ∧ s₃ = s₄ ∧ s₄ = s₅ ∧ s₅ = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> subst h₃ h₄ <;> linarith

/-- ORACLE: HalfStepRecovery.v : half_step_in_R, verbatim. -/
theorem half_step_in_R (x : ℝ) (h : x = 1 - x ∨ x + x = 1 ∨ 2 * x - 1 = 0) : x = 1 / 2 := by
  rcases h with h | h | h <;> linarith

/-! ## Encoding on the half-step line: position `2r + i` -/

/-- ORACLE: 02-symbol-line/encoding_any_symbol.v : encode_symbol, verbatim. -/
def encode (rank info : ℕ) : ℕ := 2 * rank + info

/-- ORACLE: encoding_any_symbol.v : halfstep_encoding_perfect -- decoding by `/ 2` and
  `% 2` recovers rank and info bit. Same statement. -/
theorem halfstep_encoding_perfect (rank info : ℕ) (hi : info ≤ 1) :
    encode rank info / 2 = rank ∧ encode rank info % 2 = info := by
  unfold encode; exact ⟨by omega, by omega⟩

/-- ORACLE: encoding_any_symbol.v : encode_injective, verbatim. -/
theorem encode_injective (r₁ r₂ i₁ i₂ : ℕ) (h₁ : i₁ ≤ 1) (h₂ : i₂ ≤ 1)
    (h : encode r₁ i₁ = encode r₂ i₂) : r₁ = r₂ ∧ i₁ = i₂ := by
  unfold encode at h; exact ⟨by omega, by omega⟩

/-- Every position is hit: `encode` is a bijection `ℕ × {0,1} → ℕ`. Rocq states only
  `length (seq 0 (2n)) = 2n` (`encoding_covers_2n`); this is the content behind it. -/
theorem encode_surjective (p : ℕ) : encode (p / 2) (p % 2) = p := by
  unfold encode; omega

/-- ORACLE: encoding_any_symbol.v : halfstep_encoding_is_optimal --
  `log₂ n + 1 = log₂ (2n)` for `n ≥ 1`. Same statement, with `Nat.log2`. -/
theorem halfstep_encoding_is_optimal (n : ℕ) (hn : 1 ≤ n) :
    Nat.log2 n + 1 = Nat.log2 (2 * n) := by
  rw [Nat.log2_def (2 * n), if_pos (by omega), Nat.mul_div_cancel_left _ two_pos]

/-! ## One half-step bit per level: binary digits -/

/-- ORACLE: 02-symbol-line/VariableEncodingPerStep.v : encode_with_fuel, verbatim. -/
def encodeWithFuel : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, n => n % 2 :: encodeWithFuel f (n / 2)

/-- ORACLE: VariableEncodingPerStep.v : decode_multi, verbatim. -/
def decodeMulti : List ℕ → ℕ
  | [] => 0
  | b :: rest => b + 2 * decodeMulti rest

/-- ORACLE: VariableEncodingPerStep.v : encode_decode_with_fuel -- the round trip, given
  enough fuel. Same statement; this is the content of `variable_encoding_per_step`, whose
  other conjuncts restate the definition of the k-th bit. -/
theorem encode_decode_with_fuel (fuel m : ℕ) (h : m < 2 ^ fuel) :
    decodeMulti (encodeWithFuel fuel m) = m := by
  induction fuel generalizing m with
  | zero => rw [pow_zero, Nat.lt_one_iff] at h; subst h; rfl
  | succ f ih =>
    rcases m with _ | m
    · rfl
    · have hlt : (m + 1) / 2 < 2 ^ f := by rw [pow_succ] at h; omega
      simp only [encodeWithFuel, decodeMulti, ih _ hlt]
      omega

end TDLean.Symbols.Line
