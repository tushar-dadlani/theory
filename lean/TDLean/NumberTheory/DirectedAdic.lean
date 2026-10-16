/-
  TDLean.NumberTheory.DirectedAdic

  ORACLE: number-theory/directed_adic.v

  WHAT THE FILE PROVES. Everything is finite case analysis on small enumerated types:
  * `the_law2` (= `Sym2.law`, NOR) and `the_law3` (= `Sym3Dir.law`, addition in `ℤ/3`) are
    commutative, hence so is the componentwise law `helix_op` on `Helix6 = Sym2 × Sym3Dir`.
  * `Direction = {Outbound, Inbound}` with `flip_dir` an involution and `dir_compose` the
    XOR / sign rule; `DirectedElem = Helix6 × Direction`.
  * Lookup-table facts about three labelling functions `op_direction : Sym2 → Direction`,
    `od_direction : Sym3Dir → Direction`, `helix_direction : Helix6 → Direction`
    (`helix_direction h = Outbound ↔ h ∈ {(Zero,A), (Zero,B)}`).
  * `helix_inv` is an involution; `de_reverse` flips the direction tag.

  MATHLIB IDENTIFICATIONS.
  * `Helix6 ≃ Sym2 × Sym3Dir` (`Helix6.equivProd`), carrying `helix_op` to the
    componentwise law (`helix_op_equivProd`).
  * `Direction ≃* Multiplicative (ZMod 2)` (`Direction.mulEquiv`): `dir_compose` is
    addition mod 2, `flip_dir` is adding 1.
  * `helix_pos : Helix6 → ℕ` is a bijection onto `Fin 6` (`helixPosEquiv`), and under it
    `helix_inv` is negation in `ZMod 6` (`helix_pos_helix_inv`). This is the one true
    content of the header's "reversing direction is exact negation in Z/6Z".
  * `rotate3 s = s * A`, `inv_rotate3 s = s * B` in `Sym3Dir ≅ ℤ/3` (A ↦ 1, B ↦ 2, C ↦ 0).

  FINDINGS.
  * The two `Admitted` results are FALSE; their negations are proved here:
    `rotate3_is_outbound_step` fails at `s = B` (`rotate3 B = C`, which is `Inbound`), and
    `law3_to_C_means_converging` fails at `a = b = C` (`C` is the identity of `ℤ/3`, so
    `the_law3 C C = C`). Honest versions: `rotate3_outbound_iff`, `law3_eq_C_iff`.
  * `inv_rotate3_is_inbound_step` is a tautology (`d = Outbound ∨ d = Inbound` holds for
    every `d`); in fact `inv_rotate3` of `s ≠ A` is always `Outbound`, the opposite of
    what the name says (`inv_rotate3_outbound_of_ne_A`).
  * `helix_op` is NOT a group law and `Helix6` is NOT `ℤ/6`: the `Sym2` component is NOR, so
    `helix_op` is a commutative, non-associative magma with no identity
    (`helix_op_not_assoc`, `helix_op_no_identity`). In particular `helix_identity = (Zero,A)`
    is not neutral: `helix_op h helix_identity ≠ h` for EVERY `h`
    (`helix_op_identity_ne`); `helix_inv` is not an inverse for `helix_op` (there is no
    identity to be inverse with respect to); and `helix_pos` does not turn `helix_op` into
    addition mod 6 (`helix_op_not_pos_add`). The header's "the ring Z/6Z × Z/2Z" is wrong.
    Note also that `trit_of` puts `A ↦ 0`, while `A` is the generator and `C` the identity
    of `the_law3`.
  * `de_compose_identity_right` honestly states only that the DIRECTION component is
    unchanged; the comment's "leaves both position and direction unchanged" is false
    (`de_compose_directed_identity_ne`).
  * `master_direction_theorem`'s comments call `helix_identity` "the unique fully-outbound
    element" and `helix_terminal` "the unique fully-inbound element"; neither uniqueness
    holds (`identity_not_unique_outbound`, `terminal_not_unique_inbound`), and the
    statement itself does not claim it.
  * `double_reverse_is_identity` only compares direction tags; the full involution
    `de_reverse_involutive` holds too.
  * `undirected_law_loses_order` is literally `law2_is_commutative` restated.
-/
import TDLean.NumberTheory.Symbols
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Prod

namespace TDLean.NumberTheory.DirectedAdic

-- choice-free `decide` over the enumerated types below (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

open TDLean.NumberTheory
open Sym2 Sym3Dir

/-! ## Base system -/

/-- ORACLE: directed_adic.v : bit_of. -/
def bit_of : Sym2 → ℕ
  | .Zero => 0
  | .One => 1

/-- ORACLE: directed_adic.v : trit_of. Note `A ↦ 0` although `A` is the generator, not the
  identity, of `the_law3` (`Sym3Dir.mulEquiv` sends `A ↦ 1`, `C ↦ 0`). -/
def trit_of : Sym3Dir → ℕ
  | .A => 0
  | .B => 1
  | .C => 2

/-- ORACLE: directed_adic.v : Helix6 (record `mkHelix`). -/
structure Helix6 where
  operator : Sym2
  operand : Sym3Dir
  deriving DecidableEq, Fintype, Repr

instance : TDLean.Core.ListDecide.Enum Helix6 :=
  ⟨[⟨.Zero, .A⟩, ⟨.Zero, .B⟩, ⟨.Zero, .C⟩, ⟨.One, .A⟩, ⟨.One, .B⟩, ⟨.One, .C⟩],
   fun ⟨o, d⟩ => by cases o <;> cases d <;> decide⟩

/-- `Helix6` is the product `Sym2 × Sym3Dir`. -/
def Helix6.equivProd : Helix6 ≃ Sym2 × Sym3Dir where
  toFun h := (h.operator, h.operand)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- ORACLE: directed_adic.v : helix_pos. -/
def helix_pos (h : Helix6) : ℕ := 3 * bit_of h.operator + trit_of h.operand

/-- ORACLE: directed_adic.v : helix_op (componentwise `the_law2`, `the_law3`). -/
def helix_op (h1 h2 : Helix6) : Helix6 :=
  ⟨Sym2.law h1.operator h2.operator, Sym3Dir.law h1.operand h2.operand⟩

/-- `helix_op` is the componentwise law on `Sym2 × Sym3Dir`. -/
theorem helix_op_equivProd (h1 h2 : Helix6) :
    Helix6.equivProd (helix_op h1 h2) =
      (Sym2.law (Helix6.equivProd h1).1 (Helix6.equivProd h2).1,
       (Helix6.equivProd h1).2 * (Helix6.equivProd h2).2) := rfl

/-- ORACLE: directed_adic.v : helix_identity. Not an identity for `helix_op`. -/
def helix_identity : Helix6 := ⟨.Zero, .A⟩
/-- ORACLE: directed_adic.v : helix_generator. -/
def helix_generator : Helix6 := ⟨.One, .B⟩
/-- ORACLE: directed_adic.v : helix_terminal. -/
def helix_terminal : Helix6 := ⟨.One, .C⟩

/-- ORACLE: directed_adic.v : helix_inv, verbatim. -/
def helix_inv (h : Helix6) : Helix6 :=
  match h.operator, h.operand with
  | .Zero, .A => ⟨.Zero, .A⟩
  | .Zero, .B => ⟨.One, .C⟩
  | .Zero, .C => ⟨.One, .B⟩
  | .One, .A => ⟨.One, .A⟩
  | .One, .B => ⟨.Zero, .C⟩
  | .One, .C => ⟨.Zero, .B⟩

/-! ### What `Helix6` is (and is not) -/

/-- `helix_pos` is a bijection `Helix6 ≃ Fin 6`. -/
def helixPosEquiv : Helix6 ≃ Fin 6 where
  toFun h := ⟨helix_pos h, by
    rcases h with ⟨o, d⟩; cases o <;> cases d <;> simp [helix_pos, bit_of, trit_of]⟩
  invFun i := match i with
    | 0 => ⟨.Zero, .A⟩ | 1 => ⟨.Zero, .B⟩ | 2 => ⟨.Zero, .C⟩
    | 3 => ⟨.One, .A⟩ | 4 => ⟨.One, .B⟩ | 5 => ⟨.One, .C⟩
  left_inv := by decide
  right_inv := by decide

/-- Under `helix_pos`, `helix_inv` is negation in `ZMod 6`. -/
theorem helix_pos_helix_inv (h : Helix6) :
    ((helix_pos (helix_inv h) : ℕ) : ZMod 6) = -((helix_pos h : ℕ) : ZMod 6) := by
  revert h; decide

/-- But `helix_op` is not addition of positions mod 6:
  `helix_op helix_identity helix_identity = (One, B)`, at position 4, not 0 + 0. -/
theorem helix_op_not_pos_add :
    ¬ ∀ h1 h2 : Helix6, ((helix_pos (helix_op h1 h2) : ℕ) : ZMod 6) =
      (helix_pos h1 : ZMod 6) + (helix_pos h2 : ZMod 6) := by
  intro H
  exact absurd (H helix_identity helix_identity) (by decide)

/-- `helix_op` is not associative (its `Sym2` component is NOR). -/
theorem helix_op_not_assoc :
    ¬ ∀ a b c : Helix6, helix_op (helix_op a b) c = helix_op a (helix_op b c) := by
  intro H
  exact absurd (H ⟨.Zero, .C⟩ ⟨.Zero, .C⟩ ⟨.One, .C⟩) (by decide)

/-- `helix_op` has no identity element. -/
theorem helix_op_no_identity : ¬ ∃ e : Helix6, ∀ h, helix_op e h = h := by
  decide

/-- `helix_identity` is never neutral on the right: `helix_op h helix_identity ≠ h` for every
  `h` (NOR with `Zero` negates the `Sym2` component). -/
theorem helix_op_identity_ne (h : Helix6) : helix_op h helix_identity ≠ h := by
  revert h; decide

/-! ## Part I: commutativity -/

/-- ORACLE: number-theory/directed_adic.v : law2_is_commutative. -/
theorem law2_is_commutative (a b : Sym2) : Sym2.law a b = Sym2.law b a := by
  revert a b; decide

/-- ORACLE: number-theory/directed_adic.v : law3_is_commutative. (`ℤ/3` is commutative.) -/
theorem law3_is_commutative (a b : Sym3Dir) : Sym3Dir.law a b = Sym3Dir.law b a := by
  revert a b; decide

/-- ORACLE: number-theory/directed_adic.v : helix_op_is_commutative. -/
theorem helix_op_is_commutative (h1 h2 : Helix6) : helix_op h1 h2 = helix_op h2 h1 := by
  simp only [helix_op, law2_is_commutative h1.operator, law3_is_commutative h1.operand]

/-- ORACLE: number-theory/directed_adic.v : undirected_law_loses_order.
  Literally `law2_is_commutative` again. -/
theorem undirected_law_loses_order (a b : Sym2) : Sym2.law a b = Sym2.law b a :=
  law2_is_commutative a b

/-! ## Part II: direction -/

/-- ORACLE: directed_adic.v : Direction. -/
inductive Direction | Outbound | Inbound
  deriving DecidableEq, Fintype, Repr

instance : TDLean.Core.ListDecide.Enum Direction :=
  ⟨[.Outbound, .Inbound], fun a => by cases a <;> decide⟩

open Direction

/-- ORACLE: directed_adic.v : flip_dir. -/
def flip_dir : Direction → Direction
  | Outbound => Inbound
  | Inbound => Outbound

/-- ORACLE: number-theory/directed_adic.v : flip_dir_involution. -/
theorem flip_dir_involution (d : Direction) : flip_dir (flip_dir d) = d := by
  cases d <;> rfl

/-- ORACLE: directed_adic.v : DirectedElem (record `mkDirected`). -/
structure DirectedElem where
  de_helix : Helix6
  de_dir : Direction
  deriving DecidableEq, Fintype, Repr

instance : TDLean.Core.ListDecide.Enum DirectedElem :=
  ⟨(TDLean.Core.ListDecide.Enum.elems (α := Helix6)).flatMap fun h =>
      [⟨h, .Outbound⟩, ⟨h, .Inbound⟩],
   fun ⟨⟨o, d⟩, r⟩ => by cases o <;> cases d <;> cases r <;> decide⟩

/-- ORACLE: directed_adic.v : de_pos. -/
def de_pos (e : DirectedElem) : ℕ := helix_pos e.de_helix

/-- ORACLE: directed_adic.v : de_reverse. -/
def de_reverse (e : DirectedElem) : DirectedElem :=
  ⟨helix_inv e.de_helix, flip_dir e.de_dir⟩

/-! ## Part III: the operator strand -/

/-- ORACLE: directed_adic.v : op_direction. -/
def op_direction : Sym2 → Direction
  | .Zero => Outbound
  | .One => Inbound

/-- ORACLE: number-theory/directed_adic.v : zero_op_is_outbound. -/
theorem zero_op_is_outbound : op_direction .Zero = Outbound := rfl

/-- ORACLE: number-theory/directed_adic.v : one_op_is_inbound. -/
theorem one_op_is_inbound : op_direction .One = Inbound := rfl

/-- ORACLE: number-theory/directed_adic.v : law2_computes_direction.
  The truth table of NOR, relabelled. -/
theorem law2_computes_direction (a b : Sym2) :
    op_direction (Sym2.law a b) =
      match a, b with
      | .Zero, .Zero => Inbound
      | .One, .One => Outbound
      | _, _ => Outbound := by
  cases a <;> cases b <;> rfl

/-- ORACLE: number-theory/directed_adic.v : self_application_flips_direction.
  (`NOR(s, s) = ¬s`.) -/
theorem self_application_flips_direction (s : Sym2) :
    op_direction (Sym2.law s s) = flip_dir (op_direction s) := by
  cases s <;> rfl

/-! ## Part IV: the operand strand -/

/-- ORACLE: directed_adic.v : rotate3. -/
def rotate3 : Sym3Dir → Sym3Dir
  | .A => .B
  | .B => .C
  | .C => .A

/-- ORACLE: directed_adic.v : inv_rotate3. -/
def inv_rotate3 : Sym3Dir → Sym3Dir
  | .A => .C
  | .B => .A
  | .C => .B

/-- `rotate3` is multiplication by the generator `A` (adding 1 in `ℤ/3`). -/
theorem rotate3_eq_mul_A (s : Sym3Dir) : rotate3 s = s * .A := by
  revert s; decide

/-- `inv_rotate3` is multiplication by `B = A⁻¹` (subtracting 1 in `ℤ/3`). -/
theorem inv_rotate3_eq_mul_B (s : Sym3Dir) : inv_rotate3 s = s * .B := by
  revert s; decide

/-- ORACLE: directed_adic.v : od_direction. -/
def od_direction : Sym3Dir → Direction
  | .A => Outbound
  | .B => Outbound
  | .C => Inbound

/-- ORACLE: number-theory/directed_adic.v : A_and_B_are_outbound. -/
theorem A_and_B_are_outbound : od_direction .A = Outbound ∧ od_direction .B = Outbound :=
  ⟨rfl, rfl⟩

/-- ORACLE: number-theory/directed_adic.v : C_is_inbound. -/
theorem C_is_inbound : od_direction .C = Inbound := rfl

/-- ORACLE: number-theory/directed_adic.v : rotate3_is_outbound_step. `Admitted` in Coq, and
  FALSE: the Coq statement `∀ s, s ≠ C → od_direction (rotate3 s) = Outbound` fails at
  `s = B`, since `rotate3 B = C` and `od_direction C = Inbound`. This is its negation. -/
theorem rotate3_is_outbound_step :
    ¬ ∀ s : Sym3Dir, s ≠ .C → od_direction (rotate3 s) = Outbound := by
  intro H
  exact absurd (H .B (by decide)) (by decide)

/-- Honest version of `rotate3_is_outbound_step`: the forward rotation lands `Outbound`
  exactly when it does not start at `B`. -/
theorem rotate3_outbound_iff (s : Sym3Dir) :
    od_direction (rotate3 s) = Outbound ↔ s ≠ .B := by
  revert s; decide

/-- ORACLE: number-theory/directed_adic.v : inv_rotate3_is_inbound_step.
  VACUOUS: the conclusion `d = Outbound ∨ d = Inbound` holds for every `d : Direction`,
  so the hypothesis `s ≠ A` is unused. See `inv_rotate3_outbound_of_ne_A` for what is true
  (and contrary to the name). -/
theorem inv_rotate3_is_inbound_step (s : Sym3Dir) (_ : s ≠ .A) :
    od_direction (inv_rotate3 s) = Outbound ∨ od_direction (inv_rotate3 s) = Inbound := by
  cases od_direction (inv_rotate3 s) <;> simp

/-- What is actually true: for `s ≠ A` the backward rotation lands `Outbound`, never
  `Inbound`. -/
theorem inv_rotate3_outbound_of_ne_A (s : Sym3Dir) (hs : s ≠ .A) :
    od_direction (inv_rotate3 s) = Outbound := by
  revert s; decide

/-- ORACLE: number-theory/directed_adic.v : law3_to_C_means_converging. `Admitted` in Coq,
  and FALSE: `C` is the identity of `the_law3`, so `the_law3 C C = C` while `(C, C)` is
  neither `(A, B)` nor `(B, A)`. This is its negation. -/
theorem law3_to_C_means_converging :
    ¬ ∀ a b : Sym3Dir, Sym3Dir.law a b = .C → (a = .A ∧ b = .B) ∨ (a = .B ∧ b = .A) := by
  intro H
  exact absurd (H .C .C rfl) (by decide)

/-- Honest version: `the_law3 a b = C` iff `b = a⁻¹` in `ℤ/3`, i.e. iff `(a, b)` is one of
  `(A, B)`, `(B, A)`, `(C, C)`. -/
theorem law3_eq_C_iff (a b : Sym3Dir) :
    Sym3Dir.law a b = .C ↔
      (a = .A ∧ b = .B) ∨ (a = .B ∧ b = .A) ∨ (a = .C ∧ b = .C) := by
  revert a b; decide

/-! ## Part V: the directed helix -/

/-- ORACLE: directed_adic.v : helix_direction. -/
def helix_direction (h : Helix6) : Direction :=
  match op_direction h.operator, od_direction h.operand with
  | Outbound, Outbound => Outbound
  | _, _ => Inbound

/-- ORACLE: number-theory/directed_adic.v : identity_is_outbound. -/
theorem identity_is_outbound : helix_direction helix_identity = Outbound := rfl

/-- ORACLE: number-theory/directed_adic.v : terminal_is_inbound. -/
theorem terminal_is_inbound : helix_direction helix_terminal = Inbound := rfl

/-- ORACLE: number-theory/directed_adic.v : generator_is_inbound. -/
theorem generator_is_inbound : helix_direction helix_generator = Inbound := rfl

/-- ORACLE: number-theory/directed_adic.v : outbound_elements. -/
theorem outbound_elements (h : Helix6) :
    helix_direction h = Outbound ↔
      (h.operator = .Zero ∧ h.operand = .A) ∨ (h.operator = .Zero ∧ h.operand = .B) := by
  revert h; decide

/-- `helix_identity` is not the unique `Outbound` element (Coq comment in
  `master_direction_theorem`): `(Zero, B)` is also `Outbound`. -/
theorem identity_not_unique_outbound :
    ∃ h : Helix6, h ≠ helix_identity ∧ helix_direction h = Outbound :=
  ⟨⟨.Zero, .B⟩, by decide, rfl⟩

/-- `helix_terminal` is not the unique `Inbound` element: e.g. `(Zero, C)` is `Inbound`
  (four of the six elements are). -/
theorem terminal_not_unique_inbound :
    ∃ h : Helix6, h ≠ helix_terminal ∧ helix_direction h = Inbound :=
  ⟨⟨.Zero, .C⟩, by decide, rfl⟩

/-- ORACLE: number-theory/directed_adic.v : de_reverse_flips_direction. -/
theorem de_reverse_flips_direction (e : DirectedElem) :
    (de_reverse e).de_dir = flip_dir e.de_dir := rfl

/-- ORACLE: number-theory/directed_adic.v : double_reverse_is_identity.
  Only the direction tags are compared; `de_reverse_involutive` is the full statement. -/
theorem double_reverse_is_identity (e : DirectedElem) :
    (de_reverse (de_reverse e)).de_dir = e.de_dir :=
  flip_dir_involution _

/-- ORACLE: number-theory/directed_adic.v : helix_inv_involution. -/
theorem helix_inv_involution (h : Helix6) : helix_inv (helix_inv h) = h := by
  revert h; decide

/-- `de_reverse` is an involution on the whole element, not only on the direction tag. -/
theorem de_reverse_involutive (e : DirectedElem) : de_reverse (de_reverse e) = e := by
  rcases e with ⟨h, d⟩
  simp [de_reverse, helix_inv_involution, flip_dir_involution]

/-! ## Part VI: directed composition -/

/-- ORACLE: directed_adic.v : dir_compose (XOR, the sign rule). -/
def dir_compose : Direction → Direction → Direction
  | Outbound, Outbound => Outbound
  | Inbound, Inbound => Outbound
  | _, _ => Inbound

instance : Mul Direction := ⟨dir_compose⟩

/-- Outbound ↦ 0, Inbound ↦ 1 (written multiplicatively). -/
def Direction.toZMod2 : Direction ≃ Multiplicative (ZMod 2) where
  toFun | Outbound => .ofAdd 0 | Inbound => .ofAdd 1
  invFun x := match x.toAdd with | 0 => Outbound | 1 => Inbound
  left_inv := by decide
  right_inv x := by
    obtain ⟨y, rfl⟩ : ∃ y : ZMod 2, Multiplicative.ofAdd y = x := ⟨x.toAdd, rfl⟩
    revert y; decide

/-- `dir_compose` is addition in `ℤ/2`. -/
def Direction.mulEquiv : Direction ≃* Multiplicative (ZMod 2) :=
  { Direction.toZMod2 with map_mul' := by decide }

/-- `flip_dir` is composition with `Inbound` (adding 1 mod 2). -/
theorem flip_dir_eq_compose (d : Direction) : flip_dir d = dir_compose Inbound d := by
  cases d <;> rfl

/-- ORACLE: directed_adic.v : de_compose. -/
def de_compose (e1 e2 : DirectedElem) : DirectedElem :=
  ⟨helix_op e1.de_helix e2.de_helix, dir_compose e1.de_dir e2.de_dir⟩

/-- ORACLE: number-theory/directed_adic.v : dir_compose_is_Z2. -/
theorem dir_compose_is_Z2 :
    dir_compose Outbound Outbound = Outbound ∧ dir_compose Outbound Inbound = Inbound ∧
      dir_compose Inbound Outbound = Inbound ∧ dir_compose Inbound Inbound = Outbound :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ORACLE: directed_adic.v : directed_identity. -/
def directed_identity : DirectedElem := ⟨helix_identity, Outbound⟩

/-- ORACLE: number-theory/directed_adic.v : de_compose_identity_right.
  Says only that the direction is unchanged; the helix component becomes
  `helix_op h helix_identity`, which is never `h` (`de_compose_directed_identity_ne`). -/
theorem de_compose_identity_right (e : DirectedElem) :
    de_compose e directed_identity = ⟨helix_op e.de_helix helix_identity, e.de_dir⟩ := by
  rcases e with ⟨h, d⟩; cases d <;> rfl

/-- `directed_identity` is not a right identity for `de_compose`, for any element. -/
theorem de_compose_directed_identity_ne (e : DirectedElem) :
    de_compose e directed_identity ≠ e := by
  intro H
  exact helix_op_identity_ne e.de_helix (congrArg DirectedElem.de_helix H)

/-- ORACLE: number-theory/directed_adic.v : two_inbound_is_outbound. -/
theorem two_inbound_is_outbound (e1 e2 : DirectedElem) (h1 : e1.de_dir = Inbound)
    (h2 : e2.de_dir = Inbound) : (de_compose e1 e2).de_dir = Outbound := by
  simp [de_compose, h1, h2, dir_compose]

/-- ORACLE: number-theory/directed_adic.v : master_direction_theorem.
  A conjunction of earlier results. The Coq comments' "unique fully-outbound/inbound
  element" claims are not part of the statement and are false
  (`identity_not_unique_outbound`, `terminal_not_unique_inbound`). -/
theorem master_direction_theorem :
    (∀ a b : Sym2, Sym2.law a b = Sym2.law b a) ∧
      (∀ a b : Sym3Dir, Sym3Dir.law a b = Sym3Dir.law b a) ∧
      helix_direction helix_identity = Outbound ∧
      helix_direction helix_terminal = Inbound ∧
      dir_compose Inbound Inbound = Outbound ∧
      (∀ e : DirectedElem, (de_reverse (de_reverse e)).de_dir = e.de_dir) :=
  ⟨law2_is_commutative, law3_is_commutative, rfl, rfl, rfl, double_reverse_is_identity⟩

end TDLean.NumberTheory.DirectedAdic
