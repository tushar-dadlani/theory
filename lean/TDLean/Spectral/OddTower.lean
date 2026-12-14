/-
  TDLean.Spectral.OddTower

  ORACLE: 05-higher-symbols/OddTower.v

  What the Rocq file proves. Finite checks on four small composition tables and some
  arithmetic, all by `reflexivity`/case analysis:
  * `Sym1` (one element) with the constant operation `compose1`;
  * `Sym3 = {I, N, F}` with `field3`: `I` is a two-sided identity, `N·N = I`, `F` absorbs;
    it is associative (`level3_flat`);
  * `Sym5 = {Y, O, M, H, X}` with `metric5`: every element is idempotent, `M` absorbs, and
    `(X·H)·O = O ≠ M = X·(H·O)` (`level5_curved`); `pow2 5 - 1 = 31`;
  * `Sym7` (seven symbols) with `formal7`: seven diagonal entries and six entries of the row
    of `Map`;
  * `energy : Sym7 → ℕ` sums to `9`, `0+1+3 = 0+1+3`, `energy Map = 1`;
  * gaps: `2r / 2 = r`, the coordinate swap of a pair is an involution, `6 < 7`, `9 > 8`;
  * `ODD_TOWER` conjoins fourteen of these.

  mathlib identifications.
  * `Sym1 ≃ Unit` (`sym1Equiv`).
  * `(Sym3, field3)` is the group `ℤ/2` with a zero adjoined:
    `sym3MulEquiv : Sym3 ≃* WithZero (Multiplicative (ZMod 2))` (`I ↦ 1`, `N ↦ ofAdd 1`,
    `F ↦ 0`). Associativity is inherited from there.
  * `pow2 n = 2 ^ n` (`pow2_eq`); `halfstep_encode` is the bijection `ℕ × Fin 2 ≃ ℕ`,
    `(r, i) ↦ 2r + i` with inverse `(n / 2, n % 2)` (`halfstepEquiv`); `swap` is
    `Prod.swap` under `Point ≃ ℕ × ℕ` (`pointEquiv_swap`).

  Findings (names vs content). No result is false. The names are physics labels for these
  finite tables and nothing more: "field equations" are the diagonal of a 3×3 table,
  "Einstein's equations", "metric tensor", "Riemann curvature" and "curved space" name the
  failure of associativity of a 5-element magma at one triple, "energy" is a function
  `Sym7 → ℕ`, "cosmological constant" is `energy Map = 1`, "31 streams" is `2⁵ - 1 = 31`.
  The header's claims about `formal7` go beyond the file and are partly false:
  * "`/∘/ = I` (involution)": the entry `Map·Map = I_in` holds, but left multiplication by
    `Map` is not an involution of `Sym7` (`Map·(Map·Map) = I_out ≠ Map`,
    `formal7_map_not_involutive`); it is one on the six symbols other than `Map`
    (`formal7_map_involutive_off_map`).
  * `formal7` has no identity: `I_in·N_in = I_in` (`formal7_I_in_not_identity`); it is
    neither associative nor commutative (`formal7_not_assoc`, `formal7_not_comm`).
  `gap6_incomplete` is a Rocq `Definition` whose type is `3 + 3 = 6`; ported as a theorem.
  Axioms: subsets of `propext`, `Classical.choice`, `Quot.sound` (`ODD_TOWER`: `propext`,
  `Quot.sound`).
-/
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import TDLean.Core.ListDecide

namespace TDLean.Spectral.OddTower

/-! ### Level 1 -/

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : Sym1. One element. -/
inductive Sym1 : Type
  | S_exists
  deriving DecidableEq, Fintype

open Sym1

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : compose1. The constant operation. -/
def compose1 (_ _ : Sym1) : Sym1 := S_exists

/-- ORACLE: 05-higher-symbols/OddTower.v : level1_exists. -/
theorem level1_exists : ∃ s : Sym1, s = S_exists := ⟨S_exists, rfl⟩

/-- ORACLE: 05-higher-symbols/OddTower.v : level1_unique. `Sym1` has one element. -/
theorem level1_unique (s : Sym1) : s = S_exists := by cases s; rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : level1_idempotent. -/
theorem level1_idempotent : compose1 S_exists S_exists = S_exists := rfl

/-- `Sym1` is `Unit`. -/
def sym1Equiv : Sym1 ≃ Unit where
  toFun _ := ()
  invFun _ := S_exists
  left_inv s := (level1_unique s).symm
  right_inv _ := rfl

/-! ### Level 3 -/

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : Sym3. -/
inductive Sym3 : Type
  | I_s | N_s | F_s
  deriving DecidableEq, Fintype

open Sym3

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : field3. `I` identity, `N·N = I`, `F`
absorbing. -/
def field3 : Sym3 → Sym3 → Sym3
  | I_s, x => x
  | x, I_s => x
  | N_s, N_s => I_s
  | F_s, _ => F_s
  | _, F_s => F_s

/-- ORACLE: 05-higher-symbols/OddTower.v : field_eq_I. A table entry: `I·I = I`. -/
theorem field_eq_I : field3 I_s I_s = I_s := rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : field_eq_N. A table entry: `N·N = I`. -/
theorem field_eq_N : field3 N_s N_s = I_s := rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : field_eq_F. A table entry: `F·F = F`. -/
theorem field_eq_F : field3 F_s F_s = F_s := rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : level3_flat. `field3` is associative. -/
theorem level3_flat (a b c : Sym3) : field3 (field3 a b) c = field3 a (field3 b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : level3_absorption. `F·s = F`. -/
theorem level3_absorption (s : Sym3) : field3 F_s s = F_s := by cases s <;> rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : level3_resolution. `N·N = I`. -/
theorem level3_resolution : field3 N_s N_s = I_s := rfl

instance : Mul Sym3 := ⟨field3⟩

/-- `WithZero` is `Option`; decidable equality for the finite check below. -/
instance : DecidableEq (WithZero (Multiplicative (ZMod 2))) :=
  inferInstanceAs (DecidableEq (Option (Multiplicative (ZMod 2))))

/-- `WithZero` is `Option`; finiteness for the finite check below. -/
instance : Fintype (WithZero (Multiplicative (ZMod 2))) :=
  inferInstanceAs (Fintype (Option (Multiplicative (ZMod 2))))

/-- `(Sym3, field3)` is `ℤ/2` with a zero adjoined: `I ↦ 1`, `N ↦ ofAdd 1`, `F ↦ 0`. -/
def sym3MulEquiv : Sym3 ≃* WithZero (Multiplicative (ZMod 2)) where
  toFun
    | I_s => 1
    | N_s => ((Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2)) : WithZero _)
    | F_s => 0
  invFun x := if x = 0 then F_s else if x = 1 then I_s else N_s
  left_inv a := by cases a <;> decide
  -- the three values, by hand (`decide` here goes through `ZMod.fintype`, which uses choice)
  right_inv
    | none => rfl
    | some ⟨0, _⟩ => rfl
    | some ⟨1, _⟩ => rfl
  map_mul' a b := by cases a <;> cases b <;> decide

/-! ### Level 5 -/

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : Sym5. -/
inductive Sym5 : Type
  | Y | O | M | H | X
  deriving DecidableEq, Fintype

open Sym5

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : metric5. A 5×5 table (a magma). -/
def metric5 : Sym5 → Sym5 → Sym5
  | Y, Y => Y | O, O => O | M, M => M | H, H => H | X, X => X
  | M, _ => M | _, M => M
  | H, Y => H | Y, H => H | H, O => M | O, H => Y
  | O, Y => O | Y, O => O
  | X, Y => X | Y, X => X | X, H => O | H, X => M | X, O => H | O, X => M

/-- ORACLE: 05-higher-symbols/OddTower.v : level5_idempotents. Every element is idempotent. -/
theorem level5_idempotents :
    metric5 Y Y = Y ∧ metric5 O O = O ∧ metric5 M M = M ∧ metric5 H H = H ∧
      metric5 X X = X :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- ORACLE: 05-higher-symbols/OddTower.v : level5_curved. `metric5` is not associative at the
triple `(X, H, O)`. (No geometry is involved.) -/
theorem level5_curved : metric5 (metric5 X H) O ≠ metric5 X (metric5 H O) := by decide

/-- ORACLE: 05-higher-symbols/OddTower.v : curvature_lhs. `(X·H)·O = O`. -/
theorem curvature_lhs : metric5 (metric5 X H) O = O := rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : curvature_rhs. `X·(H·O) = M`. -/
theorem curvature_rhs : metric5 X (metric5 H O) = M := rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : level5_singularity. `M·s = M`. -/
theorem level5_singularity (s : Sym5) : metric5 M s = M := by cases s <;> rfl

/-- `M` is a two-sided zero of `metric5`. -/
theorem metric5_M_zero (s : Sym5) : metric5 M s = M ∧ metric5 s M = M := by
  cases s <;> exact ⟨rfl, rfl⟩

/-- `metric5` is not commutative: `H·O = M`, `O·H = Y`. -/
theorem metric5_not_comm : metric5 H O ≠ metric5 O H := by decide

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : pow2. -/
def pow2 : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * pow2 k

/-- `pow2 n = 2 ^ n`. -/
theorem pow2_eq (n : ℕ) : pow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow2, ih, pow_succ, Nat.mul_comm]

/-- ORACLE: 05-higher-symbols/OddTower.v : level5_streams. `2⁵ - 1 = 31`. -/
theorem level5_streams : pow2 5 - 1 = 31 := rfl

/-! ### Level 7 -/

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : Sym7. -/
inductive Sym7 : Type
  | S7_I_in | S7_N_in | S7_F_in | S7_Map | S7_I_out | S7_N_out | S7_F_out
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym7 :=
  ⟨Sym7.enumList, fun x => List.mem_of_getElem? (Sym7.enumList_getElem?_ctorIdx_eq x)⟩

open Sym7

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : formal7. A 7×7 table. -/
def formal7 : Sym7 → Sym7 → Sym7
  | S7_I_in, S7_I_in => S7_I_in | S7_N_in, S7_N_in => S7_I_in
  | S7_F_in, S7_F_in => S7_F_in
  | S7_I_out, S7_I_out => S7_I_out | S7_N_out, S7_N_out => S7_I_out
  | S7_F_out, S7_F_out => S7_F_out
  | S7_Map, S7_Map => S7_I_in
  | S7_Map, S7_I_in => S7_I_out | S7_Map, S7_N_in => S7_N_out
  | S7_Map, S7_F_in => S7_F_out
  | S7_Map, S7_I_out => S7_I_in | S7_Map, S7_N_out => S7_N_in
  | S7_Map, S7_F_out => S7_F_in
  | S7_F_in, _ => S7_F_in | _, S7_F_in => S7_F_in
  | S7_F_out, _ => S7_F_out | _, S7_F_out => S7_F_out
  | _, _ => S7_I_in

/-- ORACLE: 05-higher-symbols/OddTower.v : level7_field_equations. The seven diagonal entries
of `formal7`. -/
theorem level7_field_equations :
    formal7 S7_I_in S7_I_in = S7_I_in ∧ formal7 S7_N_in S7_N_in = S7_I_in ∧
      formal7 S7_F_in S7_F_in = S7_F_in ∧ formal7 S7_Map S7_Map = S7_I_in ∧
      formal7 S7_I_out S7_I_out = S7_I_out ∧ formal7 S7_N_out S7_N_out = S7_I_out ∧
      formal7 S7_F_out S7_F_out = S7_F_out :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ORACLE: 05-higher-symbols/OddTower.v : topos_is_map. A table entry: `Map·Map = I_in`. -/
theorem topos_is_map : formal7 S7_Map S7_Map = S7_I_in := rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : topos_resolves. The row of `Map` swaps `_in` and
`_out` on the six symbols other than `Map`. -/
theorem topos_resolves :
    formal7 S7_Map S7_I_in = S7_I_out ∧ formal7 S7_Map S7_N_in = S7_N_out ∧
      formal7 S7_Map S7_F_in = S7_F_out ∧ formal7 S7_Map S7_I_out = S7_I_in ∧
      formal7 S7_Map S7_N_out = S7_N_in ∧ formal7 S7_Map S7_F_out = S7_F_in :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ORACLE: 05-higher-symbols/OddTower.v : topos_nontrivial. Two constructors differ. -/
theorem topos_nontrivial : S7_Map ≠ S7_I_in := by decide

/-- ORACLE: 05-higher-symbols/OddTower.v : level7_structure. `3 + 1 + 3 = 7`. -/
theorem level7_structure : 3 + 1 + 3 = 7 := rfl

/-- Left multiplication by `Map` is an involution on the six symbols other than `Map`. -/
theorem formal7_map_involutive_off_map (x : Sym7) (hx : x ≠ S7_Map) :
    formal7 S7_Map (formal7 S7_Map x) = x := by
  cases x <;> first | rfl | exact absurd rfl hx

/-- **Finding.** Left multiplication by `Map` is not an involution of `Sym7`:
`Map·(Map·Map) = I_out`. -/
theorem formal7_map_not_involutive :
    formal7 S7_Map (formal7 S7_Map S7_Map) = S7_I_out ∧
      ¬ Function.Involutive (formal7 S7_Map) :=
  ⟨rfl, fun h => absurd (h S7_Map) (by decide)⟩

/-- **Finding.** `I_in` is not an identity of `formal7`: `I_in·N_in = I_in`. -/
theorem formal7_I_in_not_identity : formal7 S7_I_in S7_N_in = S7_I_in := rfl

section
-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

/-- **Finding.** `formal7` is not associative. -/
theorem formal7_not_assoc :
    ¬ ∀ a b c : Sym7, formal7 (formal7 a b) c = formal7 a (formal7 b c) := by decide

end

/-- **Finding.** `formal7` is not commutative. -/
theorem formal7_not_comm : ¬ ∀ a b : Sym7, formal7 a b = formal7 b a := by decide

/-! ### Level 9 -/

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : table_entries. `3 * 3`. -/
def table_entries : ℕ := 3 * 3

/-- ORACLE: 05-higher-symbols/OddTower.v : nine_entries. `3 * 3 = 9`. -/
theorem nine_entries : table_entries = 9 := rfl

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : energy. A function `Sym7 → ℕ`. -/
def energy : Sym7 → ℕ
  | S7_I_in => 0 | S7_N_in => 1 | S7_F_in => 3
  | S7_Map => 1
  | S7_I_out => 0 | S7_N_out => 1 | S7_F_out => 3

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : total_energy. -/
def total_energy : ℕ :=
  energy S7_I_in + energy S7_N_in + energy S7_F_in + energy S7_Map +
    energy S7_I_out + energy S7_N_out + energy S7_F_out

/-- ORACLE: 05-higher-symbols/OddTower.v : level9_closure. The values of `energy` sum to `9`. -/
theorem level9_closure : total_energy = 9 := rfl

/-- `total_energy` is the sum of `energy` over all of `Sym7`. -/
theorem total_energy_eq_sum : total_energy = ∑ s : Sym7, energy s := by decide

/-- ORACLE: 05-higher-symbols/OddTower.v : nine_is_three_squared. `9 = 3 * 3`. -/
theorem nine_is_three_squared : 9 = 3 * 3 := rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : energy_conservation. `0 + 1 + 3 = 0 + 1 + 3`: the
`_in` and `_out` symbols have the same energies. -/
theorem energy_conservation :
    energy S7_I_in + energy S7_N_in + energy S7_F_in =
      energy S7_I_out + energy S7_N_out + energy S7_F_out :=
  rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : cosmological_constant. `energy Map = 1`. -/
theorem cosmological_constant : energy S7_Map = 1 := rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : energy_decomposition. `(0+1+3) + 1 + (0+1+3) = 9`. -/
theorem energy_decomposition : (0 + 1 + 3) + 1 + (0 + 1 + 3) = 9 := rfl

/-! ### The even gaps -/

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : halfstep_encode. -/
def halfstep_encode (rank info : ℕ) : ℕ := 2 * rank + info

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : halfstep_rank. -/
def halfstep_rank (pos : ℕ) : ℕ := pos / 2

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : halfstep_info. -/
def halfstep_info (pos : ℕ) : ℕ := pos % 2

/-- ORACLE: 05-higher-symbols/OddTower.v : gap2_roundtrip. `(2r + 0) / 2 = r`. -/
theorem gap2_roundtrip (r : ℕ) : halfstep_rank (halfstep_encode r 0) = r := by
  unfold halfstep_rank halfstep_encode; omega

/-- The full round trip: for `i < 2`, rank and info recover `(r, i)`. -/
theorem halfstep_roundtrip (r i : ℕ) (hi : i < 2) :
    halfstep_rank (halfstep_encode r i) = r ∧ halfstep_info (halfstep_encode r i) = i := by
  unfold halfstep_rank halfstep_info halfstep_encode; exact ⟨by omega, by omega⟩

/-- `halfstep_encode` is the bijection `ℕ × Fin 2 ≃ ℕ`, inverse `(n / 2, n % 2)`. -/
def halfstepEquiv : ℕ × Fin 2 ≃ ℕ where
  toFun p := halfstep_encode p.1 p.2
  invFun n := (halfstep_rank n, ⟨halfstep_info n, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    obtain ⟨r, i, hi⟩ := p
    have h := halfstep_roundtrip r i hi
    simp only [Prod.mk.injEq, Fin.mk.injEq]
    exact h
  right_inv n := by
    change 2 * (n / 2) + n % 2 = n
    omega

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : Point. -/
structure Point where
  pt_x : ℕ
  pt_y : ℕ

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : swap. -/
def swap (p : Point) : Point := ⟨p.pt_y, p.pt_x⟩

/-- ORACLE: 05-higher-symbols/OddTower.v : gap4_involution. -/
theorem gap4_involution (p : Point) : swap (swap p) = p := rfl

/-- `Point ≃ ℕ × ℕ`. -/
def pointEquiv : Point ≃ ℕ × ℕ where
  toFun p := (p.pt_x, p.pt_y)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Under `pointEquiv`, `swap` is `Prod.swap`. -/
theorem pointEquiv_swap (p : Point) : pointEquiv (swap p) = (pointEquiv p).swap := rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : gap6_incomplete. (A Rocq `Definition` whose type is
the proposition `3 + 3 = 6`.) -/
theorem gap6_incomplete : 3 + 3 = 6 := rfl

/-- ORACLE: 05-higher-symbols/OddTower.v : gap6_lt_7. `6 < 7`. -/
theorem gap6_lt_7 : 6 < 7 := by decide

/-- ORACLE (definition): 05-higher-symbols/OddTower.v : observer_denom. `level + 1`. -/
def observer_denom (level : ℕ) : ℕ := level + 1

/-- ORACLE: 05-higher-symbols/OddTower.v : gap8_descends. `9 > 8`. -/
theorem gap8_descends : observer_denom 8 > observer_denom 7 := by decide

/-! ### Master theorem -/

/-- ORACLE: 05-higher-symbols/OddTower.v : ODD_TOWER. The conjunction of fourteen of the finite
checks above. -/
theorem ODD_TOWER :
    (∃ s : Sym1, s = S_exists) ∧
      compose1 S_exists S_exists = S_exists ∧
      (field3 I_s I_s = I_s ∧ field3 N_s N_s = I_s ∧ field3 F_s F_s = F_s) ∧
      (∀ a b c, field3 (field3 a b) c = field3 a (field3 b c)) ∧
      metric5 (metric5 X H) O ≠ metric5 X (metric5 H O) ∧
      pow2 5 - 1 = 31 ∧
      3 + 1 + 3 = 7 ∧
      formal7 S7_Map S7_Map = S7_I_in ∧
      (formal7 S7_Map S7_I_in = S7_I_out ∧ formal7 S7_Map S7_N_in = S7_N_out ∧
        formal7 S7_Map S7_F_in = S7_F_out) ∧
      total_energy = 9 ∧
      energy S7_I_in + energy S7_N_in + energy S7_F_in =
        energy S7_I_out + energy S7_N_out + energy S7_F_out ∧
      (∀ r, halfstep_rank (halfstep_encode r 0) = r) ∧
      (∀ p : Point, swap (swap p) = p) ∧
      6 < 7 :=
  ⟨level1_exists, level1_idempotent, ⟨field_eq_I, field_eq_N, field_eq_F⟩, level3_flat,
    level5_curved, level5_streams, level7_structure, topos_is_map, ⟨rfl, rfl, rfl⟩,
    level9_closure, energy_conservation, gap2_roundtrip, gap4_involution, gap6_lt_7⟩

end TDLean.Spectral.OddTower
