/-
  TDLean.Geometry.SymbolTables -- the `{I, N, F}` tables of `geometry-metric/`, and the two
  inconsistent files.

  ORACLE: geometry-metric/metricpole.v, geometry-metric/triadic_geometry.v,
          geometry-metric/metricwalk.v, geometry-metric/AffineTransformBetweenSpaces.v,
          geometry-metric/Manifold.v

  Four files of `geometry-metric/` use one table on three symbols: `I` is a unit, `N ∘ N = I`, and
  `F` absorbs (`metricpole.v : field_op`, `triadic_geometry.v : op`, `metricwalk.v`,
  `AffineTransformBetweenSpaces.v : compose_phase`). It is the multiplication of `SignType`
  (`I ↦ 1`, `N ↦ −1`, `F ↦ 0`): `sym3MulEquiv`. Nothing metric or geometric is in it.

  **Two of the files are inconsistent.**
  * `metricpole.v:111 equator_is_attractor` (Admitted; banner "ZERO Admitted") states
    `field_op I N = I`, but `field_op I N = N`: it unfolds to `N_s = I_s`, so `discriminate`
    derives `False`. Three more Admitted statements of the file contain it as a conjunct. True:
    the fixed points of `tensor_step = (· ∘ N)` are exactly `{F}` (`tensor_step_fixed_iff`).
  * `triadic_geometry.v:56 A1_self_identity` (Admitted): `∀ s, op s s = s`, false at `Inverse`
    (`op Inverse Inverse = Identity`). True: `op s s = s ↔ s ≠ Inverse`.

  Also: `AffineTransformBetweenSpaces.v` never proves that `compose_affine` acts as composition, and
  it does not: `{keep, flip, drop}` acting on a bit is not closed under composition
  (`flip ∘ drop` is the constant `B1`), so `apply_compose` holds exactly off the pair `(N, F)`.
  `Manifold.v:195 Axiom tower_covers` is provable (`tower_covers`).
-/
import Mathlib.Data.Sign.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TDLean.Geometry.SymbolTables

/-- ORACLE: metricpole.v : Sym3 (= metricwalk.v's `Sym3`, triadic_geometry.v's `Symbol`,
  AffineTransformBetweenSpaces.v's `Phase`). -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Repr, Fintype

open Sym3

/-- ORACLE: metricpole.v : field_op (= triadic_geometry.v : op, metricwalk.v,
  AffineTransformBetweenSpaces.v : compose_phase), verbatim. -/
def fieldOp : Sym3 → Sym3 → Sym3
  | I, x => x
  | x, I => x
  | N, N => I
  | F, _ => F
  | _, F => F

/-- The table as `SignType`. -/
def toSign : Sym3 → SignType
  | I => 1
  | N => -1
  | F => 0

def ofSign : SignType → Sym3
  | .pos => I
  | .neg => N
  | .zero => F

/-- **The `{I, N, F}` table is `SignType` under multiplication** (absent in Rocq, which never
  proves associativity of any of its four copies). -/
def sym3MulEquiv : Sym3 ≃ SignType where
  toFun := toSign
  invFun := ofSign
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

theorem toSign_mul (a b : Sym3) : toSign (fieldOp a b) = toSign a * toSign b := by
  cases a <;> cases b <;> rfl

theorem fieldOp_assoc (a b c : Sym3) : fieldOp (fieldOp a b) c = fieldOp a (fieldOp b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem fieldOp_comm (a b : Sym3) : fieldOp a b = fieldOp b a := by
  cases a <;> cases b <;> rfl

/-! ## `metricpole.v` -/

/-- ORACLE: metricpole.v : tensor_step. -/
def tensorStep (s : Sym3) : Sym3 := fieldOp s N

/-- ORACLE: metricpole.v : equator_is_attractor -- Admitted there, and **false**:
  `tensor_step I = N`. The Rocq file's context is inconsistent. The same false equation is a
  conjunct of `tensor_determines_attractor`, `complete_sphere_structure` and
  `MetricPoleAttractorTheorem` (all Admitted). -/
theorem equator_is_attractor_false : tensorStep I ≠ I := by decide

/-- The true version: the only fixed point of `tensor_step` is the pole `F`; it swaps `I, N`. -/
theorem tensor_step_fixed_iff (s : Sym3) : tensorStep s = s ↔ s = F := by
  cases s <;> decide

/-! ## `triadic_geometry.v` -/

/-- ORACLE: triadic_geometry.v : A1_self_identity -- Admitted there, and **false** at
  `Inverse = N`. The Rocq file's context is inconsistent; `all_axioms` rests on it. -/
theorem A1_self_identity_false : ¬ ∀ s : Sym3, fieldOp s s = s := fun h => absurd (h N) (by decide)

/-- The true version: idempotent exactly off `N`. -/
theorem A1_self_identity_iff (s : Sym3) : fieldOp s s = s ↔ s ≠ N := by
  cases s <;> decide

/-! ## `metricwalk.v` -/

/-- ORACLE: metricwalk.v : walk_is_the_metric -- the honest content: `N` is the only symbol that
  is not idempotent, so `N ∘ N = I` determines the walk. -/
theorem metricwalk_unique (w : Sym3) : fieldOp w w ≠ w ↔ w = N := by
  cases w <;> decide

/-! ## `AffineTransformBetweenSpaces.v` -/

/-- ORACLE: AffineTransformBetweenSpaces.v : Bit. -/
inductive Bit | B0 | B1
  deriving DecidableEq, Repr

/-- ORACLE: AffineTransformBetweenSpaces.v : TPoint. -/
structure TPoint where
  rank : ℕ
  axis : Bit
  deriving DecidableEq

/-- ORACLE: AffineTransformBetweenSpaces.v : Affine. -/
structure Affine where
  coef : ℕ
  offset : ℕ
  phase : Sym3

/-- ORACLE: AffineTransformBetweenSpaces.v : phase_act -- keep / flip / drop to `B0`. -/
def phaseAct : Sym3 → Bit → Bit
  | I, x => x
  | N, .B0 => .B1
  | N, .B1 => .B0
  | F, _ => .B0

/-- ORACLE: AffineTransformBetweenSpaces.v : apply_affine. -/
def applyAffine (T : Affine) (p : TPoint) : TPoint :=
  ⟨T.coef * p.rank + T.offset, phaseAct T.phase p.axis⟩

/-- ORACLE: AffineTransformBetweenSpaces.v : compose_affine. -/
def composeAffine (T S : Affine) : Affine :=
  ⟨T.coef * S.coef, T.coef * S.offset + T.offset, fieldOp T.phase S.phase⟩

/-- ORACLE: AffineTransformBetweenSpaces.v : compose_affine -- **not** composition: never proved
  in Rocq, and false at `T = (1, 0, N)`, `S = (1, 0, F)`: flip after drop is the constant `B1`,
  while `compose_phase N F = F` drops to `B0`. -/
theorem compose_affine_not_composition :
    applyAffine (composeAffine ⟨1, 0, N⟩ ⟨1, 0, F⟩) ⟨0, .B0⟩ ≠
      applyAffine ⟨1, 0, N⟩ (applyAffine ⟨1, 0, F⟩ ⟨0, .B0⟩) := by decide

/-- The true version: `compose_affine` acts as composition for every pair of phases except
  `(N, F)`. -/
theorem apply_compose (T S : Affine) (h : ¬ (T.phase = N ∧ S.phase = F)) (p : TPoint) :
    applyAffine (composeAffine T S) p = applyAffine T (applyAffine S p) := by
  obtain ⟨a, b, φ⟩ := T
  obtain ⟨c, d, ψ⟩ := S
  obtain ⟨r, x⟩ := p
  simp only [applyAffine, composeAffine, TPoint.mk.injEq]
  refine ⟨by ring, ?_⟩
  cases φ <;> cases ψ <;> cases x <;> simp_all [fieldOp, phaseAct]

/-! ## `Manifold.v` -/

/-- ORACLE: Manifold.v : tower_chart -- the four charts `(lo, hi]`. -/
def towerChart : Fin 4 → ℚ × ℚ
  | 0 => (0, 1 / 4)
  | 1 => (1 / 4, 1 / 3)
  | 2 => (1 / 3, 1 / 2)
  | 3 => (1 / 2, 1)

/-- ORACLE: Manifold.v : tower_covers -- an `Axiom` there ("needs decidable rational comparison");
  proved: every depth `d ∈ (0, 1]` lies in some chart. -/
theorem tower_covers (d : ℚ) (h0 : 0 < d) (h1 : d ≤ 1) :
    ∃ i : Fin 4, (towerChart i).1 < d ∧ d ≤ (towerChart i).2 := by
  rcases le_or_gt d (1 / 4) with h | h
  · exact ⟨0, h0, h⟩
  rcases le_or_gt d (1 / 3) with h' | h'
  · exact ⟨1, h, h'⟩
  rcases le_or_gt d (1 / 2) with h'' | h''
  · exact ⟨2, h', h''⟩
  · exact ⟨3, h'', h1⟩

/-- The charts are pairwise disjoint: the "atlas" is a partition of `(0, 1]`, not an atlas of
  overlapping open sets. -/
theorem towerChart_disjoint (i j : Fin 4) (d : ℚ)
    (hi : (towerChart i).1 < d ∧ d ≤ (towerChart i).2)
    (hj : (towerChart j).1 < d ∧ d ≤ (towerChart j).2) : i = j := by
  fin_cases i <;> fin_cases j <;> simp only [towerChart] at hi hj <;> norm_num at hi hj <;>
    first | rfl | (exfalso; linarith [hi.1, hi.2, hj.1, hj.2])

end TDLean.Geometry.SymbolTables
