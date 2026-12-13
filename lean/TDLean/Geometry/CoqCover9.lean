/-
  TDLean.Geometry.CoqCover9 -- the unnamed results of `geometry-metric/ManifoldCompleteness.v`,
  `geometry-metric/QuotientRemainderGeometry.v` and
  `geometry-metric/ForcedGeometryAtEachLevel.v` (phase 2 of the Coq migration).

  * `ManifoldCompleteness.v`: a four-valued trust classification of rational depths, and
    four statements about the `FormalSystem` tower of `packages/Stratum/TowerConstruction.v`
    (in Lean: `Spectral.EigenSystem`). That tower is constant after one step
    (`Millennium.TowerCollapse`): its kernel is empty from level 1 on, so
    `CAUZE_ZONE_IS_INFORMATIVE` / `TOWER_ASCENSION` have content only at level 0, and the
    limit's empty kernel holds by definition (`kernel _ := False`).
  * `QuotientRemainderGeometry.v`: Euclidean division on ℕ (`a = (a/b)·b + a mod b`,
    `a mod b < b`, divisibility iff zero remainder), ported.
  * `ForcedGeometryAtEachLevel.v`: step sizes `M/N < 1/1` for a record with `N > M > 0`, and
    `(0 + 90)/2 = 45`; ported.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import TDLean.Spectral.EigenSystem
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Rat

namespace TDLean.Geometry.CoqCover9

/-! ### `ManifoldCompleteness.v` -/

namespace MC

/-- `packages/GHS/Triple.v : Depth`. -/
structure Depth where
  val : ℚ
  pos : 0 < val
  le1 : val ≤ 1

inductive TrustLevel | high | medium | low | causeZone deriving DecidableEq

/-- `ManifoldCompleteness.v : classify`. -/
def classify (d obs : Depth) : TrustLevel :=
  if d.val < obs.val then .causeZone
  else if d.val < 1 / 2 then .low
  else if d.val < 1 then .medium
  else .high

/-- ORACLE: geometry-metric/ManifoldCompleteness.v : classify_cause_zone -/
theorem classify_cause_zone (d obs : Depth) (h : d.val < obs.val) : classify d obs = .causeZone :=
  if_pos h

/-- ORACLE: geometry-metric/ManifoldCompleteness.v : classify_effect_zone_not_cause -/
theorem classify_effect_zone_not_cause (d obs : Depth) (h : obs.val ≤ d.val) :
    classify d obs ≠ .causeZone := by
  unfold classify
  rw [if_neg (not_lt.2 h)]
  split_ifs <;> decide

/-- The `Triple` argument only supplies its observer depth; stated for every depth.
  ORACLE: geometry-metric/ManifoldCompleteness.v : CLASSIFY_EXHAUSTIVE -/
theorem CLASSIFY_EXHAUSTIVE (obs d : Depth) :
    classify d obs = .causeZone ∨
      (classify d obs = .low ∨ classify d obs = .medium ∨ classify d obs = .high) := by
  cases classify d obs <;> simp

open TDLean.Spectral.EigenSystem

/-- ORACLE: geometry-metric/ManifoldCompleteness.v : CAUZE_ZONE_IS_INFORMATIVE -/
theorem CAUZE_ZONE_IS_INFORMATIVE (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).kernel p) :
    (tower F0 (n + 1)).domain p := Or.inr h

/-- ORACLE: geometry-metric/ManifoldCompleteness.v : TOWER_ASCENSION -/
theorem TOWER_ASCENSION (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).kernel p) :
    (tower F0 (n + 1)).domain p ∧ ¬ (tower F0 (n + 1)).kernel p :=
  ⟨Or.inr h, tower_kernel_succ F0 n p⟩

/-- ORACLE: geometry-metric/ManifoldCompleteness.v : LIMIT_EMPTY_KERNEL -/
theorem LIMIT_EMPTY_KERNEL (F0 : FormalSystem) (p : ℕ) : ¬ (tower_limit F0).kernel p := id

/-- ORACLE: geometry-metric/ManifoldCompleteness.v : LIMIT_SUBSUMES_ALL_LEVELS -/
theorem LIMIT_SUBSUMES_ALL_LEVELS (F0 : FormalSystem) (n p : ℕ) (h : (tower F0 n).domain p) :
    (tower_limit F0).domain p := ⟨n, h⟩

end MC

/-! ### `QuotientRemainderGeometry.v` -/

namespace QR

/-- ORACLE: geometry-metric/QuotientRemainderGeometry.v : reconstruct_dividend perpendicular_decomposition -/
theorem reconstruct_dividend (a b : ℕ) (_h : b > 0) : a / b * b + a % b = a := Nat.div_add_mod' a b

/-- ORACLE: geometry-metric/QuotientRemainderGeometry.v : remainder_bounded vertical_below_b -/
theorem remainder_bounded (a b : ℕ) (h : b > 0) : a % b < b := Nat.mod_lt a h

/-- ORACLE: geometry-metric/QuotientRemainderGeometry.v : horizontal_is_multiple -/
theorem horizontal_is_multiple (a b : ℕ) (_h : b > 0) : ∃ k, a / b * b = k * b := ⟨a / b, rfl⟩

/-- ORACLE: geometry-metric/QuotientRemainderGeometry.v : exact_iff_zero_remainder -/
theorem exact_iff_zero_remainder (a b : ℕ) (_h : b > 0) : a % b = 0 ↔ ∃ k, a = k * b := by
  constructor
  · intro h0; exact ⟨a / b, by have := Nat.div_add_mod' a b; omega⟩
  · rintro ⟨k, rfl⟩; exact Nat.mul_mod_left k b

/-- `QuotientRemainderGeometry.v : Imag_Residual`. -/
structure ImagResidual where
  num : ℕ
  den : ℕ
  bound : num < den

def gaussianDiv (a b : ℕ) (hb : b > 0) : ℕ × ImagResidual := (a / b, ⟨a % b, b, Nat.mod_lt a hb⟩)

/-- ORACLE: geometry-metric/QuotientRemainderGeometry.v : gaussian_division_complete -/
theorem gaussian_division_complete (a b : ℕ) (hb : b > 0) :
    (gaussianDiv a b hb).1 * b + (gaussianDiv a b hb).2.num = a ∧
      (gaussianDiv a b hb).2.num < (gaussianDiv a b hb).2.den :=
  ⟨Nat.div_add_mod' a b, Nat.mod_lt a hb⟩

end QR

/-! ### `ForcedGeometryAtEachLevel.v` -/

namespace FG

structure Level where
  levelId : ℕ
  N : ℕ
  M : ℕ
  N_pos : N > 0
  M_pos : M > 0
  asym : N > M

structure StepSize where
  num : ℕ
  den : ℕ
  den_pos : den > 0

def yStep (_L : Level) : StepSize := ⟨1, 1, Nat.one_pos⟩
def xStep (L : Level) : StepSize := ⟨L.M, L.N, L.N_pos⟩
def gStep (_L : Level) : StepSize := ⟨1, 1, Nat.one_pos⟩
def bisectorAngle (a b : ℕ) : ℕ := (a + b) / 2

/-- ORACLE: geometry-metric/ForcedGeometryAtEachLevel.v : x_step_sub_unit_at_every_level -/
theorem x_step_sub_unit_at_every_level (L : Level) : (xStep L).num < (xStep L).den := L.asym

/-- ORACLE: geometry-metric/ForcedGeometryAtEachLevel.v : y_step_is_unit -/
theorem y_step_is_unit (L : Level) : (yStep L).num = 1 ∧ (yStep L).den = 1 := ⟨rfl, rfl⟩

/-- ORACLE: geometry-metric/ForcedGeometryAtEachLevel.v : x_less_than_y_at_every_level -/
theorem x_less_than_y_at_every_level (L : Level) :
    (xStep L).num * (yStep L).den < (yStep L).num * (xStep L).den := by
  simp only [xStep, yStep, Nat.mul_one, Nat.one_mul]; exact L.asym

/-- ORACLE: geometry-metric/ForcedGeometryAtEachLevel.v : bisector_of_0_90 -/
theorem bisector_of_0_90 : bisectorAngle 0 90 = 45 := rfl

/-- ORACLE: geometry-metric/ForcedGeometryAtEachLevel.v : tower_geometry_forced -/
theorem tower_geometry_forced (T : ℕ → Level) (k : ℕ) :
    let L := T k
    (yStep L).num = 1 ∧ (yStep L).den = 1 ∧ (xStep L).num < (xStep L).den ∧
      bisectorAngle 0 90 = 45 := ⟨rfl, rfl, (T k).asym, rfl⟩

/-- ORACLE: geometry-metric/ForcedGeometryAtEachLevel.v : same_shape_different_scale -/
theorem same_shape_different_scale (L1 L2 : Level) :
    (yStep L1).num = (yStep L2).num ∧ (yStep L1).den = (yStep L2).den ∧
      (xStep L1).num < (xStep L1).den ∧ (xStep L2).num < (xStep L2).den :=
  ⟨rfl, rfl, L1.asym, L2.asym⟩

/-- ORACLE: geometry-metric/ForcedGeometryAtEachLevel.v : geometry_forced_at_every_level -/
theorem geometry_forced_at_every_level (T : ℕ → Level) (k : ℕ) :
    (yStep (T k)).num = 1 ∧ (yStep (T k)).den = 1 ∧ (xStep (T k)).num < (xStep (T k)).den ∧
      (gStep (T k)).num = 1 ∧ (gStep (T k)).den = 1 ∧ bisectorAngle 0 90 = 45 ∧
      (T k).N > (T k).M :=
  ⟨rfl, rfl, (T k).asym, rfl, rfl, rfl, (T k).asym⟩

end FG

end TDLean.Geometry.CoqCover9
