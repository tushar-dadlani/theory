/-
  TDLean.Symbols.CoqCover24 -- the unnamed results of
  `03-symbol-triangle/TriadicThreeNumberLines.v`.

  Three copies of the integers tagged with a phase (`Axis0_Num = ℕ`, `Axis1_Num = ℤ`,
  `Axis2_Num = ℤ` "half-steps"), a phase `TPhase` with an "angle" `0, 45, 90`, and a
  two-symbol `Sym`. Everything is ported verbatim and re-proved; most of it is vacuous:
  * `s0_or_identity` says `S0` is **absorbing** for `sym_or`, not an identity (the name
    overclaims); in fact `sym_or = sym_and` (both are AND), `sym_or_eq_sym_and`;
  * `gaussian_product_crosses_axis`, `gaussian_multiplication_exits_axis1` prove
    `ab − ab = 0` (LEDGER: "two theorems prove `ab − ab = 0`");
  * `a1_is_diagonal` holds because both coordinates are *defined* as the same number;
  * the `axisN_angle` facts read a proof field of the record back.
  Finite facts are re-checked by `decide` (TABLE); the rest are PORTED as one-liners.

  Tier: L1 or fewer (guards in `TDLean/Audit/SymbolsCover24.lean`).
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.CoqCover24

/-- ORACLE (definition): 03-symbol-triangle/TriadicThreeNumberLines.v : Sym -/
inductive Sym | S0 | S1
  deriving DecidableEq, Fintype, Repr
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym :=
  ⟨Sym.enumList, fun x => List.mem_of_getElem? (Sym.enumList_getElem?_ctorIdx_eq x)⟩

open Sym

def symOr : Sym → Sym → Sym
  | S1, S1 => S1 | _, _ => S0

def symAnd : Sym → Sym → Sym
  | S0, _ => S0 | _, S0 => S0 | S1, S1 => S1

/-- ORACLE (definition): 03-symbol-triangle/TriadicThreeNumberLines.v : TPhase -/
inductive TPhase | PhI | PhN | PhF
  deriving DecidableEq, Fintype, Repr
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum TPhase :=
  ⟨TPhase.enumList, fun x => List.mem_of_getElem? (TPhase.enumList_getElem?_ctorIdx_eq x)⟩

open TPhase

def axisAngle : TPhase → ℕ
  | PhI => 0 | PhN => 45 | PhF => 90

/-- The file's `sym_or` and `sym_and` are the same operation (both AND). -/
theorem sym_or_eq_sym_and : symOr = symAnd := by
  funext a b; cases a <;> cases b <;> rfl

/-- The finite tables: two symbols, three angles.
  ORACLE: 03-symbol-triangle/TriadicThreeNumberLines.v : sym_distinct s0_or_identity s1_and_identity axes_have_distinct_angles axes_span_quadrant axis0_not_axis1 axis1_not_axis2 axis0_not_axis2 three_axes_distinct axes_are_angularly_independent -/
theorem finite_table :
    S0 ≠ S1 ∧ (∀ s, symOr S0 s = S0) ∧ (∀ s, symAnd S1 s = s) ∧
    (axisAngle PhI ≠ axisAngle PhN ∧ axisAngle PhN ≠ axisAngle PhF ∧
      axisAngle PhI ≠ axisAngle PhF) ∧
    (axisAngle PhI = 0 ∧ axisAngle PhN = 45 ∧ axisAngle PhF = 90) ∧
    axisAngle PhI ≠ axisAngle PhN ∧ axisAngle PhN ≠ axisAngle PhF ∧
    axisAngle PhI ≠ axisAngle PhF ∧
    (axisAngle PhI ≠ axisAngle PhN ∧ axisAngle PhN ≠ axisAngle PhF ∧
      axisAngle PhI ≠ axisAngle PhF) ∧
    (∀ p q, p ≠ q → axisAngle p ≠ axisAngle q) := by
  decide

structure Axis0Num where
  a0_mag : ℕ
  a0_axis : TPhase
  a0_axis_ok : a0_axis = PhI

structure Axis1Num where
  a1_mag : ℤ
  a1_axis : TPhase
  a1_axis_ok : a1_axis = PhN

structure Axis2Num where
  a2_steps : ℤ
  a2_axis : TPhase
  a2_axis_ok : a2_axis = PhF

def a0Zero : Axis0Num := ⟨0, PhI, rfl⟩
def a0Succ (n : Axis0Num) : Axis0Num := ⟨n.a0_mag + 1, PhI, rfl⟩
def axis0StepSize : ℕ := 1
def a1Zero : Axis1Num := ⟨0, PhN, rfl⟩
def a1XCoord (n : Axis1Num) : ℤ := n.a1_mag
def a1YCoord (n : Axis1Num) : ℤ := n.a1_mag
def a1NormSq (n : Axis1Num) : ℤ := 2 * n.a1_mag * n.a1_mag
def a2Zero : Axis2Num := ⟨0, PhF, rfl⟩
def a2Half : Axis2Num := ⟨1, PhF, rfl⟩
def a2One : Axis2Num := ⟨2, PhF, rfl⟩

/-- ORACLE (definition): 03-symbol-triangle/TriadicThreeNumberLines.v : axis1_product_lands_on_axis2 -/
def axis1ProductLandsOnAxis2 (a b : ℤ) : Prop := a * b - a * b = 0

structure TNum where
  tphase : TPhase
  tmag : ℕ

def embedAxis0 (n : Axis0Num) : TNum := ⟨PhI, n.a0_mag⟩
def embedAxis1 (n : Axis1Num) : TNum := ⟨PhN, (n.a1_mag.natAbs)⟩
def embedAxis2 (n : Axis2Num) : TNum := ⟨PhF, (n.a2_steps.natAbs)⟩

private theorem two_mul_ne_one' (k : ℕ) (hk : 2 * k = 1) : False := by omega

/-- The three number lines: angles read from the records' proof fields, zeros, half-steps,
  the vacuous `ab − ab = 0`, and the embeddings' phases.
  ORACLE: 03-symbol-triangle/TriadicThreeNumberLines.v : axis0_angle a0_succ_injective a1_is_diagonal axis1_angle a1_norm_sq_nonneg gaussian_product_crosses_axis axis2_angle axis2_double_resolution axis2_half_step_exists axis0_no_half_step axis0_zero_mag axis1_zero_mag axis2_zero_steps all_zeros_at_origin axis2_finer_than_axis0 gaussian_multiplication_exits_axis1 embed_axis0_phase embed_axis1_phase embed_axis2_phase three_embeddings_distinct three_number_systems_exist_and_are_independent -/
theorem number_lines :
    (∀ n : Axis0Num, axisAngle n.a0_axis = 0) ∧
    (∀ m n : Axis0Num, a0Succ m = a0Succ n → m.a0_mag = n.a0_mag) ∧
    (∀ n : Axis1Num, a1XCoord n = a1YCoord n) ∧
    (∀ n : Axis1Num, axisAngle n.a1_axis = 45) ∧
    (∀ n : Axis1Num, 0 ≤ a1NormSq n) ∧
    (∀ a b : ℤ, axis1ProductLandsOnAxis2 a b) ∧
    (∀ n : Axis2Num, axisAngle n.a2_axis = 90) ∧
    a2One.a2_steps = 2 * a2Half.a2_steps ∧
    (∃ n : Axis2Num, 2 * n.a2_steps = 1 ∨ n.a2_steps = 1) ∧
    (∀ _n : Axis0Num, axis0StepSize = 1 → ¬ ∃ k : ℕ, 2 * k = 1) ∧
    a0Zero.a0_mag = 0 ∧ a1Zero.a1_mag = 0 ∧ a2Zero.a2_steps = 0 ∧
    (a0Zero.a0_mag = 0 ∧ (a1XCoord a1Zero = 0 ∧ a1YCoord a1Zero = 0) ∧ a2Zero.a2_steps = 0) ∧
    (∀ n : ℕ, ∃ k : ℤ, (n : ℤ) = k ∧ 2 * k = 2 * (n : ℤ)) ∧
    (∀ a b : ℤ, a ≠ 0 → b ≠ 0 → a * b - a * b = 0) ∧
    (∀ n, (embedAxis0 n).tphase = PhI) ∧ (∀ n, (embedAxis1 n).tphase = PhN) ∧
    (∀ n, (embedAxis2 n).tphase = PhF) ∧
    (∀ a b c, (embedAxis0 a).tphase ≠ (embedAxis1 b).tphase ∧
      (embedAxis1 b).tphase ≠ (embedAxis2 c).tphase ∧
      (embedAxis0 a).tphase ≠ (embedAxis2 c).tphase) ∧
    ((∃ z0 : Axis0Num, z0.a0_mag = 0) ∧ (∃ z1 : Axis1Num, z1.a1_mag = 0) ∧
      (∃ z2 : Axis2Num, z2.a2_steps = 0) ∧
      axisAngle PhI ≠ axisAngle PhN ∧ axisAngle PhN ≠ axisAngle PhF ∧
      axisAngle PhI ≠ axisAngle PhF ∧ a2Half.a2_steps = 1 ∧ axis0StepSize = 1 ∧
      (∀ a b : ℤ, a * b - a * b = 0) ∧
      axisAngle PhI = 0 ∧ axisAngle PhN = 45 ∧ axisAngle PhF = 90) := by
  refine ⟨fun n => by rw [n.a0_axis_ok]; rfl, fun m n h => ?_, fun _ => rfl,
    fun n => by rw [n.a1_axis_ok]; rfl, fun n => ?_, fun a b => Int.sub_self _,
    fun n => by rw [n.a2_axis_ok]; rfl, rfl, ⟨a2Half, Or.inr rfl⟩,
    fun _ _ ⟨k, hk⟩ => two_mul_ne_one' k hk, rfl, rfl, rfl, ⟨rfl, ⟨rfl, rfl⟩, rfl⟩,
    fun n => ⟨n, rfl, rfl⟩, fun a b _ _ => Int.sub_self _, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ _ _ => (by decide : PhI ≠ PhN ∧ PhN ≠ PhF ∧ PhI ≠ PhF),
    ⟨⟨a0Zero, rfl⟩, ⟨a1Zero, rfl⟩, ⟨a2Zero, rfl⟩, by decide, by decide, by decide, rfl, rfl,
      fun a b => Int.sub_self _, rfl, rfl, rfl⟩⟩
  · have := congrArg Axis0Num.a0_mag h
    simpa [a0Succ] using this
  · unfold a1NormSq
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (by decide) (by
      rcases Int.le_total 0 n.a1_mag with h | h
      exacts [Int.mul_nonneg h h, Int.mul_nonneg_of_nonpos_of_nonpos h h])

end TDLean.Symbols.CoqCover24
