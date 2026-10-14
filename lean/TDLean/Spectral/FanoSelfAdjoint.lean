/-
  TDLean.Spectral.FanoSelfAdjoint

  ORACLE: spectral-theory/FanoSelfAdjoint.v

  WHAT THE ROCQ FILE PROVES. Everything is a finite check on enumerated types: `FanoPoint` has
  the 7 listed constructors and they are distinct; `TriangleVertex` has 3, `SquareVertex` 4;
  `map_compose` (swap `*_in ↔ *_out`, fix `P_Map`) is an involution; seven explicit triples
  `fano_line_1 … fano_line_7` are listed (`length = 7`); `fano_polar_line` is a table; and a
  `Record … : Prop` bundles these facts. "Self-adjoint" in the file MEANS "involution".

  WHAT IS PROVED HERE BEYOND THE TRANSCRIPTION (mathlib identifications).
  * The seven triples really are a Fano plane: with lines indexed by `Line7` and incidence
    `p ∈ l ↔ p` is one of the three entries of `fano_line l`, we build the mathlib instance
    `Configuration.ProjectivePlane FanoPoint Line7` (`instProjectivePlane`) and prove its
    order is 2 (`order_eq_two`).
  * It is isomorphic, incidence-preservingly, to PG(2,2) as mathlib models it:
    `pointEquiv, lineEquiv : … ≃ ℙ (ZMod 2) (Fin 3 → ZMod 2)` with
    `p ∈ l ↔ pointEquiv p ∈ lineEquiv l` (`mem_iff_PG`), the mathlib incidence being
    orthogonality (`Configuration.ofField`). Coordinates: `I_in = 001`, `N_in = 010`,
    `Map = 011`, `F_in = 100`, `N_out = 101`, `I_out = 110`, `F_out = 111`.
  * `map_compose` is an involution, so its permutation matrix is Hermitian
    (`mapMatrix_isHermitian : (mapMatrix).IsHermitian` over `ℝ`) — this is the precise sense
    in which it is "self-adjoint". `mapPerm : Equiv.Perm FanoPoint` bundles it.
  * `Sym3` with `tri_op` is the multiplicative monoid `SignType`
    (`I ↦ 1`, `N ↦ -1`, `F ↦ 0`): `sym3MulEquiv : Sym3 ≃* SignType`.
  * `SquareVertex ≃ ZMod 2 × ZMod 2` (`squareEquiv`).

  FINDINGS.
  * `fano_polar_line` is NOT a polarity: polarity requires `p ∈ π(q) ↔ q ∈ π(p)`, which fails
    for `p = I_in`, `q = F_out` (`fano_polar_not_polarity`). A genuine polarity (the standard
    orthogonal one of PG(2,2)) is given by `stdPolar` (`stdPolar_symm`, `stdPolar_bijective`);
    its absolute points are `Map, N_out, I_out`, i.e. the line `fano_line_7`.
  * The master-theorem claim 6 / the comment of `domain_poles_contain_map` ("domain points map to
    polar lines containing the Map") is FALSE: the polar line of `N_in` is `fano_line_4`, which
    does not contain `P_Map` (`domain_poles_contain_map_false`). The Rocq theorem itself only
    restates the definitions of lines 1, 6, 7 (`rfl`) and never mentions `fano_polar_line`.
  * `map_compose` (the "self-adjoint Map") is NOT a collineation of the Fano plane: it sends
    line 2 `{I_in, F_in, N_out}` to `{I_out, F_out, N_in}`, which is no line
    (`map_compose_not_collineation`). So it is an involution of the point set only.
  * `map_self_adjoint` is literally `map_involution` (same statement).
  * `triangle_plus_map_is_four`, `four_key_points`, `fano_has_seven_lines` are list-length
    computations; `square_diagonal_is_map`, `map_is_self_conjugate`'s second conjunct and
    `domain_poles_contain_map` are unfoldings of definitions (`rfl`). The record fields
    `three_domain`, `one_map`, `three_codomain` (`∃ d, d = P`) are trivially true.
  * `map_is_self_conjugate` does not state that `P_Map` lies on its polar line; that true fact
    is `map_on_own_polar`. Under `fano_polar_line` six of the seven points lie on their own
    polar line (all but `F_out`), which again is impossible for a polarity of PG(2,2) (whose
    absolute points form exactly one line, 3 points).
-/
import Mathlib.Combinatorics.Configuration
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Sign.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.Tactic.FinCases

namespace TDLean.Spectral.FanoSelfAdjoint

/-! ## Part 1: the three symbols -/

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : Sym3. -/
inductive Sym3 : Type
  | I_s | N_s | F_s
  deriving DecidableEq, Fintype, Repr

open Sym3

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : tri_op. (Rocq's first-match semantics.) -/
def tri_op : Sym3 → Sym3 → Sym3
  | I_s, x => x
  | x, I_s => x
  | N_s, N_s => I_s
  | F_s, _ => F_s
  | _, F_s => F_s

instance : Mul Sym3 := ⟨tri_op⟩

/-- `I ↦ 1`, `N ↦ -1`, `F ↦ 0`. -/
def sym3ToSign : Sym3 → SignType
  | I_s => 1
  | N_s => -1
  | F_s => 0

/-- `(Sym3, tri_op)` is the multiplicative structure of `SignType = {-1, 0, 1}`. -/
def sym3MulEquiv : Sym3 ≃* SignType where
  toFun := sym3ToSign
  invFun s := match s with
    | .pos => I_s
    | .neg => N_s
    | .zero => F_s
  left_inv x := by cases x <;> rfl
  right_inv s := by cases s <;> rfl
  map_mul' x y := by cases x <;> cases y <;> rfl

/-! ## Part 2: the seven points -/

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : FanoPoint. -/
inductive FanoPoint : Type
  | P_I_in | P_N_in | P_F_in | P_Map | P_I_out | P_N_out | P_F_out
  deriving DecidableEq, Fintype, Repr

open FanoPoint

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : fano_has_seven_points. -/
theorem fano_has_seven_points (p : FanoPoint) :
    p = P_I_in ∨ p = P_N_in ∨ p = P_F_in ∨ p = P_Map ∨
      p = P_I_out ∨ p = P_N_out ∨ p = P_F_out := by
  cases p <;> simp

/-- The honest cardinality statement. -/
theorem card_fanoPoint : Fintype.card FanoPoint = 7 := rfl

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : fano_points_distinct. -/
theorem fano_points_distinct :
    P_I_in ≠ P_N_in ∧ P_I_in ≠ P_F_in ∧ P_I_in ≠ P_Map ∧
    P_I_in ≠ P_I_out ∧ P_I_in ≠ P_N_out ∧ P_I_in ≠ P_F_out ∧
    P_N_in ≠ P_F_in ∧ P_N_in ≠ P_Map ∧ P_N_in ≠ P_I_out ∧
    P_N_in ≠ P_N_out ∧ P_N_in ≠ P_F_out ∧
    P_F_in ≠ P_Map ∧ P_F_in ≠ P_I_out ∧ P_F_in ≠ P_N_out ∧
    P_F_in ≠ P_F_out ∧
    P_Map ≠ P_I_out ∧ P_Map ≠ P_N_out ∧ P_Map ≠ P_F_out ∧
    P_I_out ≠ P_N_out ∧ P_I_out ≠ P_F_out ∧
    P_N_out ≠ P_F_out := by
  decide

/-! ## Part 3: the triangle -/

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : TriangleVertex. -/
inductive TriangleVertex : Type
  | TV_I | TV_N | TV_F
  deriving DecidableEq, Fintype, Repr

open TriangleVertex

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : triangle_to_fano. -/
def triangle_to_fano : TriangleVertex → FanoPoint
  | TV_I => P_I_in
  | TV_N => P_N_in
  | TV_F => P_F_in

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : triangle_three_vertices. -/
theorem triangle_three_vertices (v : TriangleVertex) : v = TV_I ∨ v = TV_N ∨ v = TV_F := by
  cases v <;> simp

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : triangle_in_domain. -/
theorem triangle_in_domain (v : TriangleVertex) :
    ∃ p : FanoPoint, triangle_to_fano v = p ∧ (p = P_I_in ∨ p = P_N_in ∨ p = P_F_in) := by
  cases v <;> simp [triangle_to_fano]

/-! ## Part 4: the Map -/

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : map_compose. -/
def map_compose : FanoPoint → FanoPoint
  | P_I_in => P_I_out
  | P_N_in => P_N_out
  | P_F_in => P_F_out
  | P_Map => P_Map
  | P_I_out => P_I_in
  | P_N_out => P_N_in
  | P_F_out => P_F_in

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : map_involution. -/
theorem map_involution (p : FanoPoint) : map_compose (map_compose p) = p := by cases p <;> rfl

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : map_fixed_point. -/
theorem map_fixed_point : map_compose P_Map = P_Map := rfl

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : map_self_adjoint.
Identical statement to `map_involution` ("self-adjoint" means involution here). The genuine
self-adjointness statement is `mapMatrix_isHermitian`. -/
theorem map_self_adjoint (p : FanoPoint) : map_compose (map_compose p) = p := map_involution p

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : map_domain_to_codomain. -/
theorem map_domain_to_codomain :
    map_compose P_I_in = P_I_out ∧ map_compose P_N_in = P_N_out ∧
      map_compose P_F_in = P_F_out := ⟨rfl, rfl, rfl⟩

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : map_codomain_to_domain. -/
theorem map_codomain_to_domain :
    map_compose P_I_out = P_I_in ∧ map_compose P_N_out = P_N_in ∧
      map_compose P_F_out = P_F_in := ⟨rfl, rfl, rfl⟩

/-- `map_compose` as a permutation (it is an involution). -/
def mapPerm : Equiv.Perm FanoPoint := Function.Involutive.toPerm map_compose map_involution

/-- The permutation matrix of `map_compose` over `ℝ`. -/
def mapMatrix : Matrix FanoPoint FanoPoint ℝ := fun i j => if map_compose i = j then 1 else 0

/-- The precise sense of "the Map is self-adjoint": its permutation matrix is Hermitian
(equivalently symmetric), because `map_compose` is an involution. -/
theorem mapMatrix_isHermitian : mapMatrix.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, mapMatrix, star_trivial]
  have : map_compose j = i ↔ map_compose i = j := by
    constructor
    · rintro rfl; exact map_involution j
    · rintro rfl; exact map_involution i
  simp only [this]

/-! ## Part 5: the square -/

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : SquareVertex. -/
inductive SquareVertex : Type
  | SV_FF | SV_IF | SV_FN | SV_IN
  deriving DecidableEq, Fintype, Repr

open SquareVertex

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : square_four_vertices. -/
theorem square_four_vertices (v : SquareVertex) :
    v = SV_FF ∨ v = SV_IF ∨ v = SV_FN ∨ v = SV_IN := by
  cases v <;> simp

/-- The square's vertices are `ZMod 2 × ZMod 2` (`SV_IF = (1,0)`, `SV_FN = (0,1)`). -/
def squareEquiv : SquareVertex ≃ ZMod 2 × ZMod 2 where
  toFun
    | SV_FF => (0, 0)
    | SV_IF => (1, 0)
    | SV_FN => (0, 1)
    | SV_IN => (1, 1)
  invFun x := if x.1 = 0 then (if x.2 = 0 then SV_FF else SV_FN)
    else (if x.2 = 0 then SV_IF else SV_IN)
  left_inv v := by cases v <;> decide
  right_inv x := by
    obtain ⟨a, b⟩ := x
    fin_cases a <;> fin_cases b <;> rfl

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : triangle_plus_map_is_four. (A list length.) -/
theorem triangle_plus_map_is_four :
    let domain_pts := [P_I_in, P_N_in, P_F_in, P_Map]
    domain_pts.length = 4 := rfl

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : square_diagonal_start. -/
def square_diagonal_start : SquareVertex := SV_FF
/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : square_diagonal_end. -/
def square_diagonal_end : SquareVertex := SV_IN

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : square_diagonal_is_map. (Unfolds the two
definitions; nothing about a diagonal or the Map is stated.) -/
theorem square_diagonal_is_map :
    square_diagonal_start = SV_FF ∧ square_diagonal_end = SV_IN := ⟨rfl, rfl⟩

/-! ## Part 6: the seven lines -/

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : FanoLine. -/
abbrev FanoLine : Type := FanoPoint × FanoPoint × FanoPoint

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : fano_line_1. -/
def fano_line_1 : FanoLine := (P_I_in, P_N_in, P_Map)
/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : fano_line_2. -/
def fano_line_2 : FanoLine := (P_I_in, P_F_in, P_N_out)
/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : fano_line_3. -/
def fano_line_3 : FanoLine := (P_I_in, P_I_out, P_F_out)
/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : fano_line_4. -/
def fano_line_4 : FanoLine := (P_N_in, P_F_in, P_I_out)
/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : fano_line_5. -/
def fano_line_5 : FanoLine := (P_N_in, P_N_out, P_F_out)
/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : fano_line_6. -/
def fano_line_6 : FanoLine := (P_Map, P_F_in, P_F_out)
/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : fano_line_7. -/
def fano_line_7 : FanoLine := (P_Map, P_N_out, P_I_out)

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : all_fano_lines. -/
def all_fano_lines : List FanoLine :=
  [fano_line_1, fano_line_2, fano_line_3, fano_line_4, fano_line_5, fano_line_6, fano_line_7]

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : fano_has_seven_lines. (A list length.) -/
theorem fano_has_seven_lines : all_fano_lines.length = 7 := rfl

/-- Index type for the seven lines. -/
inductive Line7 : Type
  | L1 | L2 | L3 | L4 | L5 | L6 | L7
  deriving DecidableEq, Fintype, Repr

open Line7

/-- The triple of the indexed line. -/
def Line7.triple : Line7 → FanoLine
  | L1 => fano_line_1
  | L2 => fano_line_2
  | L3 => fano_line_3
  | L4 => fano_line_4
  | L5 => fano_line_5
  | L6 => fano_line_6
  | L7 => fano_line_7

/-- A point is on a line iff it is one of the three entries of its triple. -/
def OnLine (l : Line7) (p : FanoPoint) : Prop :=
  p = l.triple.1 ∨ p = l.triple.2.1 ∨ p = l.triple.2.2

instance (l : Line7) (p : FanoPoint) : Decidable (OnLine l p) := by
  unfold OnLine; infer_instance

instance : Membership FanoPoint Line7 := ⟨OnLine⟩

instance (p : FanoPoint) (l : Line7) : Decidable (p ∈ l) :=
  inferInstanceAs (Decidable (OnLine l p))

theorem all_fano_lines_eq : all_fano_lines = (List.map Line7.triple
    [L1, L2, L3, L4, L5, L6, L7]) := rfl

/-! ## The identification with PG(2,2) = `ℙ (ZMod 2) (Fin 3 → ZMod 2)` -/

open scoped LinearAlgebra.Projectivization
open Projectivization

/-- Homogeneous coordinates of the points. -/
def vec : FanoPoint → Fin 3 → ZMod 2
  | P_I_in => ![0, 0, 1]
  | P_N_in => ![0, 1, 0]
  | P_Map => ![0, 1, 1]
  | P_F_in => ![1, 0, 0]
  | P_N_out => ![1, 0, 1]
  | P_I_out => ![1, 1, 0]
  | P_F_out => ![1, 1, 1]

/-- Dual coordinates (normal vectors) of the lines. -/
def lvec : Line7 → Fin 3 → ZMod 2
  | L1 => ![1, 0, 0]
  | L2 => ![0, 1, 0]
  | L3 => ![1, 1, 0]
  | L4 => ![0, 0, 1]
  | L5 => ![1, 0, 1]
  | L6 => ![0, 1, 1]
  | L7 => ![1, 1, 1]

theorem vec_ne_zero (p : FanoPoint) : vec p ≠ 0 := by cases p <;> decide
theorem lvec_ne_zero (l : Line7) : lvec l ≠ 0 := by cases l <;> decide

/-- Incidence is orthogonality of coordinates. -/
theorem mem_iff_dot (p : FanoPoint) (l : Line7) : p ∈ l ↔ vec p ⬝ᵥ lvec l = 0 := by
  revert p l; decide

private theorem eq_of_smul_eq {v w : Fin 3 → ZMod 2} (hv : v ≠ 0) (h : ∃ a : ZMod 2, a • w = v) :
    w = v := by
  obtain ⟨a, rfl⟩ := h
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl
  · simp at hv
  · simp

private theorem all_vec (v : Fin 3 → ZMod 2) (hv : v ≠ 0) : ∃ p, vec p = v := by
  revert v; decide

private theorem all_lvec (v : Fin 3 → ZMod 2) (hv : v ≠ 0) : ∃ l, lvec l = v := by
  revert v; decide

private theorem vec_injective : Function.Injective vec := by decide
private theorem lvec_injective : Function.Injective lvec := by decide

/-- The point of PG(2,2) with coordinates `vec p`. -/
noncomputable def toPG (p : FanoPoint) : ℙ (ZMod 2) (Fin 3 → ZMod 2) := mk _ (vec p) (vec_ne_zero p)

/-- The line of PG(2,2) (in mathlib's self-dual model) with dual coordinates `lvec l`. -/
noncomputable def toPGLine (l : Line7) : ℙ (ZMod 2) (Fin 3 → ZMod 2) :=
  mk _ (lvec l) (lvec_ne_zero l)

theorem toPG_bijective : Function.Bijective toPG := by
  refine ⟨fun p q h => vec_injective ?_, fun x => ?_⟩
  · exact (eq_of_smul_eq (vec_ne_zero p)
      ((mk_eq_mk_iff' _ _ _ (vec_ne_zero p) (vec_ne_zero q)).mp h)).symm
  · induction x using Projectivization.ind with
    | h v hv =>
      obtain ⟨p, rfl⟩ := all_vec v hv
      exact ⟨p, rfl⟩

theorem toPGLine_bijective : Function.Bijective toPGLine := by
  refine ⟨fun p q h => lvec_injective ?_, fun x => ?_⟩
  · exact (eq_of_smul_eq (lvec_ne_zero p)
      ((mk_eq_mk_iff' _ _ _ (lvec_ne_zero p) (lvec_ne_zero q)).mp h)).symm
  · induction x using Projectivization.ind with
    | h v hv =>
      obtain ⟨p, rfl⟩ := all_lvec v hv
      exact ⟨p, rfl⟩

/-- The seven points are the points of PG(2,2). -/
noncomputable def pointEquiv : FanoPoint ≃ ℙ (ZMod 2) (Fin 3 → ZMod 2) :=
  Equiv.ofBijective toPG toPG_bijective

/-- The seven lines are the lines of PG(2,2). -/
noncomputable def lineEquiv : Line7 ≃ ℙ (ZMod 2) (Fin 3 → ZMod 2) :=
  Equiv.ofBijective toPGLine toPGLine_bijective

/-- The two equivalences preserve incidence: the Rocq Fano plane IS PG(2,2) with mathlib's
incidence structure `Configuration.ofField` (orthogonality). -/
theorem mem_iff_PG (p : FanoPoint) (l : Line7) : p ∈ l ↔ pointEquiv p ∈ lineEquiv l := by
  rw [mem_iff_dot, Configuration.ofField.mem_iff]
  exact (orthogonal_mk (vec_ne_zero p) (lvec_ne_zero l)).symm

/-! ## The mathlib projective-plane instance -/

private theorem exists_meet : ∀ l₁ l₂ : Line7, l₁ ≠ l₂ → ∃ p : FanoPoint, p ∈ l₁ ∧ p ∈ l₂ := by
  decide

private theorem exists_join : ∀ p₁ p₂ : FanoPoint, p₁ ≠ p₂ → ∃ l : Line7, p₁ ∈ l ∧ p₂ ∈ l := by
  decide

private theorem eq_or_eq' : ∀ (p₁ p₂ : FanoPoint) (l₁ l₂ : Line7),
    p₁ ∈ l₁ → p₂ ∈ l₁ → p₁ ∈ l₂ → p₂ ∈ l₂ → p₁ = p₂ ∨ l₁ = l₂ := by
  decide

/-- The seven Rocq lines form a projective plane in the sense of mathlib. -/
noncomputable instance instProjectivePlane : Configuration.ProjectivePlane FanoPoint Line7 where
  exists_point := by decide
  exists_line := by decide
  eq_or_eq := fun h1 h2 h3 h4 => eq_or_eq' _ _ _ _ h1 h2 h3 h4
  mkPoint h := Classical.choose (exists_meet _ _ h)
  mkPoint_ax h := Classical.choose_spec (exists_meet _ _ h)
  mkLine h := Classical.choose (exists_join _ _ h)
  mkLine_ax h := Classical.choose_spec (exists_join _ _ h)
  exists_config := ⟨P_I_out, P_I_in, P_N_in, L6, L1, L2, by decide⟩

/-- The Fano plane has order 2 (three points per line). -/
theorem order_eq_two : Configuration.ProjectivePlane.order FanoPoint Line7 = 2 := by
  have h := Configuration.ProjectivePlane.pointCount_eq FanoPoint L1
  have h3 : Configuration.pointCount FanoPoint L1 = 3 := by
    rw [Configuration.pointCount, Nat.card_eq_fintype_card]; rfl
  omega

/-! ## Part 7: the "polarity" -/

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : fano_polar_line. -/
def fano_polar_line : FanoPoint → FanoLine
  | P_I_in => fano_line_1
  | P_N_in => fano_line_4
  | P_F_in => fano_line_6
  | P_Map => fano_line_7
  | P_I_out => fano_line_3
  | P_N_out => fano_line_5
  | P_F_out => fano_line_2

/-- `fano_polar_line` with values in the line index type. -/
def polarIdx : FanoPoint → Line7
  | P_I_in => L1
  | P_N_in => L4
  | P_F_in => L6
  | P_Map => L7
  | P_I_out => L3
  | P_N_out => L5
  | P_F_out => L2

theorem polarIdx_triple (p : FanoPoint) : (polarIdx p).triple = fano_polar_line p := by
  cases p <;> rfl

/-- FINDING: `fano_polar_line` is not a polarity: `I_in` lies on the polar of `F_out` but
`F_out` does not lie on the polar of `I_in`. -/
theorem fano_polar_not_polarity : ¬ ∀ p q : FanoPoint, p ∈ polarIdx q ↔ q ∈ polarIdx p := by
  intro h
  exact absurd ((h P_I_in P_F_out).mp (by decide)) (by decide)

/-- The standard (orthogonal) polarity of PG(2,2): `p ↦` the line whose dual coordinates are
the coordinates of `p`. -/
def stdPolar : FanoPoint → Line7
  | P_I_in => L4
  | P_N_in => L2
  | P_Map => L6
  | P_F_in => L1
  | P_N_out => L5
  | P_I_out => L3
  | P_F_out => L7

theorem stdPolar_lvec (p : FanoPoint) : lvec (stdPolar p) = vec p := by cases p <;> rfl

/-- `stdPolar` is a genuine polarity: incidence-symmetric and bijective. -/
theorem stdPolar_symm (p q : FanoPoint) : p ∈ stdPolar q ↔ q ∈ stdPolar p := by
  revert p q; decide

theorem stdPolar_bijective : Function.Bijective stdPolar := by decide

/-- Absolute points of the standard polarity: exactly the points of `fano_line_7`. -/
theorem stdPolar_absolute (p : FanoPoint) : p ∈ stdPolar p ↔ p ∈ L7 := by
  revert p; decide

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : domain_poles_contain_map.
As stated in Rocq: three definitional unfoldings of lines 1, 6, 7 (it never mentions the
polarity). The claim in its comment is false; see `domain_poles_contain_map_false`. -/
theorem domain_poles_contain_map :
    fano_line_1 = (P_I_in, P_N_in, P_Map) ∧ fano_line_6 = (P_Map, P_F_in, P_F_out) ∧
      fano_line_7 = (P_Map, P_N_out, P_I_out) := ⟨rfl, rfl, rfl⟩

/-- FINDING: "domain points map to (polar) lines containing the Map" is false: the polar line
of `N_in` is line 4 `{N_in, F_in, I_out}`, which does not contain `P_Map`. -/
theorem domain_poles_contain_map_false :
    ¬ ∀ v : TriangleVertex, P_Map ∈ polarIdx (triangle_to_fano v) := by
  intro h; exact absurd (h TV_N) (by decide)

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : map_is_self_conjugate.
(Unfoldings; the incidence fact is `map_on_own_polar`.) -/
theorem map_is_self_conjugate :
    fano_polar_line P_Map = fano_line_7 ∧ fano_line_7 = (P_Map, P_N_out, P_I_out) := ⟨rfl, rfl⟩

/-- `P_Map` lies on its own polar line. -/
theorem map_on_own_polar : P_Map ∈ polarIdx P_Map := by decide

/-- Under `fano_polar_line`, every point except `F_out` lies on its own polar line — six
"absolute points", impossible for a polarity of PG(2,2). -/
theorem polar_self_incident (p : FanoPoint) : p ∈ polarIdx p ↔ p ≠ P_F_out := by
  revert p; decide

/-- FINDING: `map_compose` is not a collineation: the image of line 2 is not a line. -/
theorem map_compose_not_collineation :
    ¬ ∃ l : Line7, ∀ p : FanoPoint, p ∈ L2 → map_compose p ∈ l := by
  decide

/-! ## Part 8: triangle + incircle -/

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : triangle_and_incircle. -/
def triangle_and_incircle : List FanoPoint := [P_I_in, P_N_in, P_F_in, P_Map]

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : four_key_points. (A list length.) -/
theorem four_key_points : triangle_and_incircle.length = 4 := rfl

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : square_vertex_to_fano. -/
def square_vertex_to_fano : SquareVertex → FanoPoint
  | SV_FF => P_F_in
  | SV_IF => P_I_in
  | SV_FN => P_N_in
  | SV_IN => P_Map

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : square_maps_to_triangle_and_incircle. -/
theorem square_maps_to_triangle_and_incircle (v : SquareVertex) :
    ∃ p : FanoPoint, square_vertex_to_fano v = p ∧
      (p = P_F_in ∨ p = P_I_in ∨ p = P_N_in ∨ p = P_Map) := by
  cases v <;> simp [square_vertex_to_fano]

/-! ## Part 9: the master record -/

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : FanoSelfAdjointStructure. -/
structure FanoSelfAdjointStructure : Prop where
  seven_points : ∀ p : FanoPoint, p = P_I_in ∨ p = P_N_in ∨ p = P_F_in ∨ p = P_Map ∨
    p = P_I_out ∨ p = P_N_out ∨ p = P_F_out
  three_domain : ∃ d1 d2 d3 : FanoPoint, d1 = P_I_in ∧ d2 = P_N_in ∧ d3 = P_F_in
  one_map : ∃ m : FanoPoint, m = P_Map
  three_codomain : ∃ c1 c2 c3 : FanoPoint, c1 = P_I_out ∧ c2 = P_N_out ∧ c3 = P_F_out
  map_on_diagonal : map_compose P_Map = P_Map
  self_adjoint : ∀ p : FanoPoint, map_compose (map_compose p) = p
  seven_lines : all_fano_lines.length = 7
  map_self_conjugate_check : fano_polar_line P_Map = fano_line_7

/-- ORACLE: spectral-theory/FanoSelfAdjoint.v : fano_is_self_adjoint_operator.
A conjunction of finite checks (several fields trivially true); see the module header. -/
theorem fano_is_self_adjoint_operator : FanoSelfAdjointStructure :=
  ⟨fano_has_seven_points, ⟨_, _, _, rfl, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, _, _, rfl, rfl, rfl⟩,
    map_fixed_point, map_involution, fano_has_seven_lines, rfl⟩

/-- Honest master statement: the Rocq Fano data is a projective plane of order 2, isomorphic
with incidence to PG(2,2), and the Map's permutation matrix is Hermitian. -/
theorem fano_honest :
    Configuration.ProjectivePlane.order FanoPoint Line7 = 2 ∧
    (∀ p l, p ∈ l ↔ pointEquiv p ∈ lineEquiv l) ∧ mapMatrix.IsHermitian :=
  ⟨order_eq_two, mem_iff_PG, mapMatrix_isHermitian⟩

end TDLean.Spectral.FanoSelfAdjoint
