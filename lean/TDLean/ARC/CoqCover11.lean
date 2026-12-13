/-
  TDLean.ARC.CoqCover11 -- the unnamed results of `arc-agi/ARC2_GeometricTransforms.v` and
  `arc-agi/ARC2_GeometricBenchmark.v` (phase 2, fork A).

  Honest summary. The remaining GeometricTransforms results are the accumulator-reverse
  lemmas (ported; `rev_aux` is Lean's `List.reverseAux`), the six `*_nil` evaluations, the
  application table of `apply_geometric`, and Boolean tables the file writes by hand:
  `family_phase` (a phase label in `{I, N, F}`), `family_to_gunit` (a label in an
  8-constructor type), and `is_involution`. The tables are ported and checked; the labels
  carry no algebra (`Geometry.d4_not_comm`, `Geometry.mul_sqrt_i_not_involutive` refute the
  Gaussian reading). The `is_involution` table agrees with the actual transforms on a generic
  2×2 grid for every geometric family (`isInvolution_semantic`), but it omits the
  anti-transpose, which is an involution too (`Geometry.antiTranspose_involutive`), and
  `transpose` is an involution only on rectangular grids with a column
  (`Grid.transpose_transpose_false` at `[[]]`). The GeometricBenchmark rows are parse checks
  and four concrete evaluations.
-/
import TDLean.ARC.Geometry
import TDLean.ARC.GeometryBench

namespace TDLean.ARC.CoqCover11

open TDLean.ARC TDLean.ARC.Geometry

/-! ## `ARC2_GeometricTransforms.v` -/

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : rev_aux -/
def revAux {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: rs, acc => revAux rs (x :: acc)

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : list_rev -/
def listRev {α : Type} (xs : List α) : List α := revAux xs []

/-- Auxiliary to this port. -/
theorem revAux_eq {α : Type} : ∀ (xs acc : List α), revAux xs acc = xs.reverse ++ acc
  | [], _ => rfl
  | x :: rs, acc => by rw [revAux, revAux_eq rs, List.reverse_cons, List.append_assoc]; rfl

/-- The accumulator lemmas and `list_rev = rev`.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : rev_aux_app list_rev_eq_rev list_rev_involution_clean list_rev_length -/
theorem listRev_facts {α : Type} (xs acc : List α) :
    revAux xs acc = revAux xs [] ++ acc ∧ listRev xs = xs.reverse ∧
    listRev (listRev xs) = xs ∧ (listRev xs).length = xs.length := by
  have h : listRev xs = xs.reverse := by rw [listRev, revAux_eq, List.append_nil]
  refine ⟨by rw [revAux_eq, revAux_eq, List.append_nil], h, ?_, ?_⟩
  · rw [h, listRev, revAux_eq, List.append_nil, List.reverse_reverse]
  · rw [h, List.length_reverse]

/-- `flip_h` is Rocq's `map list_rev`. Auxiliary to this port. -/
theorem flipH_eq_map_listRev (g : Grid) : flipH g = g.map listRev := by
  simp only [flipH]
  exact List.map_congr_left (fun r _ => (listRev_facts r []).2.1.symm)

/-- The empty grid is fixed by every transform.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : flip_h_nil flip_v_nil rotate_180_nil rotate_90_nil rotate_270_nil -/
theorem transforms_nil :
    flipH [] = [] ∧ flipV [] = [] ∧ rotate180 [] = [] ∧ rotate90 [] = [] ∧
    rotate270 [] = [] := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : Sym3 -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : family_phase -/
def familyPhase : NRuleFamily → Sym3
  | .preserve => .I
  | .recolorOnly | .countDelta | .flipH | .flipV | .rotate90 | .rotate180 | .rotate270
  | .transpose => .N
  | .sizeFilter | .unknown => .F

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : family_phase_total geometric_families_are_N_phase -/
theorem familyPhase_table :
    (∀ f, familyPhase f = .I ∨ familyPhase f = .N ∨ familyPhase f = .F) ∧
    familyPhase .flipH = .N ∧ familyPhase .flipV = .N ∧ familyPhase .rotate90 = .N ∧
    familyPhase .rotate180 = .N ∧ familyPhase .rotate270 = .N ∧ familyPhase .transpose = .N :=
  ⟨fun f => by cases f <;> decide, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : detect_geometric_flip_h -/
theorem detectGeometric_flipH (g : Grid) :
    detectGeometric g (flipH g) = if gridEqb (flipH g) g then .preserve else .flipH := by
  unfold detectGeometric
  cases gridEqb (flipH g) g
  · rw [gridEqb_refl]; rfl
  · rfl

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : apply_preserve_id apply_flip_h apply_flip_v apply_rotate_180 -/
theorem applyGeometric_table (g : Grid) :
    applyGeometric .preserve g = some g ∧ applyGeometric .flipH g = some (flipH g) ∧
    applyGeometric .flipV g = some (flipV g) ∧
    applyGeometric .rotate180 g = some (rotate180 g) := ⟨rfl, rfl, rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : GUnit -/
inductive GUnit | one | i | negOne | negI | conj | negConj | diagSwap | antiDiag
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : family_to_gunit -/
def familyToGunit : NRuleFamily → GUnit
  | .preserve => .one
  | .rotate90 => .i
  | .rotate180 => .negOne
  | .rotate270 => .negI
  | .flipH => .conj
  | .flipV => .negConj
  | .transpose => .diagSwap
  | _ => .antiDiag

/-- The label map is total (it lands in an 8-constructor type; the four non-geometric families
  are sent to the placeholder `antiDiag`).
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : family_to_gunit_total -/
theorem familyToGunit_total (f : NRuleFamily) :
    familyToGunit f = .one ∨ familyToGunit f = .i ∨ familyToGunit f = .negOne ∨
    familyToGunit f = .negI ∨ familyToGunit f = .conj ∨ familyToGunit f = .negConj ∨
    familyToGunit f = .diagSwap ∨ familyToGunit f = .antiDiag := by
  cases f <;> decide

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : is_involution -/
def isInvolution : NRuleFamily → Bool
  | .preserve | .flipH | .flipV | .rotate180 | .transpose => true
  | _ => false

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : flip_h_is_involution flip_v_is_involution rotate_180_is_involution rotate_90_is_not_involution -/
theorem isInvolution_table :
    isInvolution .flipH = true ∧ isInvolution .flipV = true ∧ isInvolution .rotate180 = true ∧
    isInvolution .rotate90 = false := ⟨rfl, rfl, rfl, rfl⟩

/-- The hand-written table matches the transforms: on the generic 2×2 grid, applying a
  geometric family twice returns the grid exactly when `is_involution` says so.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : is_involution -/
theorem isInvolution_semantic :
    ∀ f ∈ [NRuleFamily.preserve, .flipH, .flipV, .rotate90, .rotate180, .rotate270, .transpose],
      isInvolution f =
        ((applyGeometric f [[1, 2], [3, 4]]).bind (applyGeometric f) == some [[1, 2], [3, 4]]) := by
  decide

/-- The master theorem, restated.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : GEOMETRIC_TRANSFORMS_OK -/
theorem geometric_transforms_ok :
    (∀ g, detectGeometric g g = .preserve) ∧ (∀ g, flipH (flipH g) = g) ∧
    (∀ g, flipV (flipV g) = g) ∧ (∀ g, rotate180 (rotate180 g) = g) ∧
    (∀ gi go, detectGeometric gi go = .preserve ∨ detectGeometric gi go = .flipH ∨
      detectGeometric gi go = .flipV ∨ detectGeometric gi go = .rotate180 ∨
      detectGeometric gi go = .transpose ∨ detectGeometric gi go = .rotate90 ∨
      detectGeometric gi go = .rotate270 ∨ detectGeometric gi go = .unknown) ∧
    (∀ f, familyPhase f = .I ∨ familyPhase f = .N ∨ familyPhase f = .F) ∧
    familyPhase .flipH = .N ∧ familyPhase .flipV = .N ∧ familyPhase .rotate90 = .N ∧
    familyPhase .rotate180 = .N ∧ familyPhase .rotate270 = .N ∧ familyPhase .transpose = .N ∧
    (∀ gi go, deriveFunction gi go gi = go) ∧
    (∀ gd g, g ≠ gd → flipH gd ≠ gd → deriveFunction gd (flipH gd) g = flipH g) ∧
    (∀ u : GUnit, u = .one ∨ u = .i ∨ u = .negOne ∨ u = .negI ∨ u = .conj ∨ u = .negConj ∨
      u = .diagSwap ∨ u = .antiDiag) ∧
    (isInvolution .preserve = true ∧ isInvolution .flipH = true ∧ isInvolution .flipV = true ∧
      isInvolution .rotate180 = true ∧ isInvolution .transpose = true) := by
  refine ⟨detectGeometric_self, flipH_flipH, flipV_flipV, rotate180_rotate180, ?_,
    familyPhase_table.1, rfl, rfl, rfl, rfl, rfl, rfl, deriveFunction_demo,
    fun gd g h1 h2 => deriveFunction_flipH gd g h1 h2, fun u => by cases u <;> decide,
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  intro gi go
  unfold detectGeometric
  split
  · exact Or.inl rfl
  split
  · exact Or.inr (Or.inl rfl)
  split
  · exact Or.inr (Or.inr (Or.inl rfl))
  split
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  split
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  split
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  split
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-! ## `ARC2_GeometricBenchmark.v` -/

section Bench
open TDLean.ARC.GeometryBench

/-- All eight tasks parse.
  ORACLE: arc-agi/ARC2_GeometricBenchmark.v : taskG1_parses taskG2_parses taskG3_parses taskG4_parses taskG5_parses taskG6_parses taskG7_parses taskG8_parses -/
theorem tasks_parse : ∀ p ∈ tasks, ∃ t, parseTask p.1 = some t := by
  have h : ∀ p ∈ tasks, (parseTask p.1).isSome = true := by decide
  intro p hp
  exact Option.isSome_iff_exists.1 (h p hp)

/-- The four concrete involution / quarter-turn checks.
  ORACLE: arc-agi/ARC2_GeometricBenchmark.v : flip_h_involution_taskG1 flip_v_involution_taskG2 rotate_180_involution_taskG3 rotate_90_quarter_cycle_taskG6 -/
theorem bench_involutions :
    flipH (flipH [[1, 2, 3], [4, 5, 6]]) = [[1, 2, 3], [4, 5, 6]] ∧
    flipV (flipV [[1, 2], [3, 4], [5, 6]]) = [[1, 2], [3, 4], [5, 6]] ∧
    rotate180 (rotate180 [[1, 2, 3], [4, 5, 6]]) = [[1, 2, 3], [4, 5, 6]] ∧
    rotate180 [[1, 2, 3], [4, 5, 6]] = rotate90 (rotate90 [[1, 2, 3], [4, 5, 6]]) := by
  decide

end Bench

end TDLean.ARC.CoqCover11
