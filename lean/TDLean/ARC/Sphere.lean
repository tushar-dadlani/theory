/-
  TDLean.ARC.Sphere -- `arc-agi/ArcSphereProjection.v`: "ARC tasks are projections of
  curvature sections of the unit sphere onto the infinite plane".

  ORACLE: arc-agi/ArcSphereProjection.v

  WHAT THE ROCQ FILE PROVES. No sphere, projection or curvature is defined. The content is
  (1) a three-letter table `phase_op`, (2) a colour-parity tag on cells, (3) two literal
  tables of pair counts from an external run (846 pairs, 124 solved) with their sums, and
  (4) the swap `antipodal` of two letters. The master theorem `ARC_IS_SPHERE_PROJECTION`
  is the conjunction of these literal checks.

  HERE.
  * `phase_op` is multiplication on `{0, ±1}` (`phaseOp_eq_mul`, with `I = 1`, `N = −1`,
    `F = 0`); associativity is absent in Rocq (`phaseOp_assoc`). This is the sign table of
    `Symbols.Triangle.Sym3` again.
  * "Output = antipodal of input" (Part 5) and "output = p ∘ p" (`formula_total`) are two
    different maps that disagree at `I` (`antipodal_ne_square`), and `antipodal` is not a
    homomorphism of `phase_op` (`antipodal_not_hom`).
  * "Solver is sound: never over-reports" (`sound`) compares two literal tables; it says
    nothing about a solver (`counts`).
-/
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.ARC.Sphere

/-- ORACLE: arc-agi/ArcSphereProjection.v : Phase -/
inductive Phase
  | N | I | F
  deriving DecidableEq, Repr, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Phase :=
  ⟨Phase.enumList, fun x => List.mem_of_getElem? (Phase.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: arc-agi/ArcSphereProjection.v : phase_op -/
def phaseOp : Phase → Phase → Phase
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

/-- `I = 1`, `N = −1`, `F = 0`.
  ORACLE: arc-agi/ArcSphereProjection.v -- auxiliary to this port -/
def Phase.toInt : Phase → Int
  | .I => 1 | .N => -1 | .F => 0

/-- `phase_op` is multiplication on `{0, ±1}`.
  ORACLE: arc-agi/ArcSphereProjection.v : N_N_is_I, I_I_is_I, F_absorbs, phase_op_comm -/
theorem phaseOp_eq_mul : ∀ a b : Phase, (phaseOp a b).toInt = a.toInt * b.toInt := by decide

/-- ORACLE: arc-agi/ArcSphereProjection.v -- auxiliary to this port -/
theorem toInt_injective : Function.Injective Phase.toInt := by decide

/-- ORACLE: arc-agi/ArcSphereProjection.v : phase_op_comm -/
theorem phaseOp_comm : ∀ a b, phaseOp a b = phaseOp b a := by decide

/-- Absent in Rocq. ORACLE: arc-agi/ArcSphereProjection.v : phase_op -/
theorem phaseOp_assoc : ∀ a b c, phaseOp (phaseOp a b) c = phaseOp a (phaseOp b c) := by decide

/-- ORACLE: arc-agi/ArcSphereProjection.v : Cell -/
structure Cell where
  row : Nat
  col : Nat
  color : Nat

/-- ORACLE: arc-agi/ArcSphereProjection.v : cell_phase -/
def cellPhase (c : Cell) : Phase :=
  if c.color = 0 then .F else if c.color % 2 = 0 then .I else .N

/-- ORACLE: arc-agi/ArcSphereProjection.v : sphere_self_composes_to_diagonal, formula_total,
  plane_is_F, output_is_diagonal_or_plane -/
theorem self_compose (c : Cell) :
    (c.color ≠ 0 → phaseOp (cellPhase c) (cellPhase c) = .I) ∧
    (c.color = 0 → cellPhase c = .F) := by
  unfold cellPhase
  constructor
  · intro h; simp only [h, if_false]; split_ifs <;> rfl
  · intro h; simp [h]

/-- ORACLE: arc-agi/ArcSphereProjection.v : antipodal -/
def antipodal : Phase → Phase
  | .N => .I | .I => .N | .F => .F

/-- ORACLE: arc-agi/ArcSphereProjection.v : antipodal_involution, antipodal_fixed_iff_plane -/
theorem antipodal_facts :
    (∀ p, antipodal (antipodal p) = p) ∧ ∀ p, antipodal p = p ↔ p = .F := by decide

/-- The two descriptions of "the output" disagree: `antipodal I = N` but `I ∘ I = I`.
  ORACLE: arc-agi/ArcSphereProjection.v : near_maps_to_diagonal, output_is_diagonal_or_plane -/
theorem antipodal_ne_square : antipodal .I ≠ phaseOp .I .I := by decide

/-- ORACLE: arc-agi/ArcSphereProjection.v : antipodal, N_N_is_I -/
theorem antipodal_not_hom : antipodal (phaseOp .N .N) ≠ phaseOp (antipodal .N) (antipodal .N) := by
  decide

/-- The literal tables (transition-type and rule-type counts of an external run): the
  sums and "soundness" are comparisons of literals.
  ORACLE: arc-agi/ArcSphereProjection.v : counts_sum, solved_sum, sound, coverage_14pct,
  rule_counts_sum, pair_count, pair_solved, rule_count -/
theorem counts :
    let pairCount := [238, 176, 139, 79, 59, 52, 45, 37, 16, 5]
    let pairSolved := [23, 16, 15, 28, 7, 3, 10, 9, 12, 1]
    pairCount.sum = 846 ∧ pairSolved.sum = 124 ∧
    (List.zipWith (fun a b => decide (a ≤ b)) pairSolved pairCount).all id ∧ 124 * 100 / 846 = 14 ∧
    [71, 48, 5, 132, 6].sum = 262 := by
  decide

/-- ORACLE: arc-agi/ArcSphereProjection.v : involutory_closure -/
theorem involutory_closure (f : ℕ → ℕ) (hf : ∀ x, f (f x) = x) (a b : ℕ) (h : f a = b) :
    f b = a := h ▸ hf a

/-- ORACLE: arc-agi/ArcSphereProjection.v : rank_map_exists -/
theorem rank_map_exists (k : ℕ) :
    ∃ g : ℕ → ℕ, (∀ i j, i < k → j < k → g i = g j → i = j) ∧ ∀ i, i < k → 0 < g i :=
  ⟨fun i => i + 1, fun _ _ _ _ h => Nat.succ.inj h, fun i _ => Nat.succ_pos i⟩

end TDLean.ARC.Sphere
