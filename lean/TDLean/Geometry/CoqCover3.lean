/-
  TDLean.Geometry.CoqCover3 -- the unnamed results of `geometry-metric/PythagoreanTriangle.v`
  and `geometry-metric/InverseDistance.v` (phase 2 of the Coq migration).

  * `PythagoreanTriangle.v`: every unnamed statement is arithmetic on the literals
    `3, 4, 5, 2, 6` (`3·3 + 4·4 = 5·5`, `gcd 3 4 = 1`, "area" `3·4/2 = 6`, ...); one TABLE
    theorem. `six_is_perfect` is `1 + 2 + 3 = 6 ∧ 6 = 1·2·3`, not a statement about divisors.
    The genuine results of the file (`no_smaller_pythagorean_triple`, the classification) are
    already in `Geometry.Euclid`.
  * `InverseDistance.v`: `2i` and `2i + 1` "encode" `I` and `N`; everything is elementary
    arithmetic of these two numbers (`(2i+1)² − (2i)² = 4i + 1`, recovery `i = (g − 1)/4`),
    ported. The headline `INVERSE_DISTANCE_CLOSES_PVSNP` is `(2i+1) − 2i = 1` plus that
    recovery formula: it has no connection to P vs NP (the file's `var_conflict_gap_sq` is the
    constant `0`).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.Basic

namespace TDLean.Geometry.CoqCover3

/-! ### `PythagoreanTriangle.v` -/

namespace PT

def c90 : ℕ := 3
def c45 : ℕ := 2
def c0 : ℕ := 5
def diagOps : ℕ := c45 * c45
def doubleDiag : ℕ := 2 * c45
def succPrim : ℕ := c90 + 1
def cHypLeg : ℕ := 4
def triangleAreaDoubled : ℕ := 3 * 4

/-- All unnamed statements of `PythagoreanTriangle.v` (literal arithmetic).
  ORACLE: geometry-metric/PythagoreanTriangle.v : sum_relation diag_ops_is_four double_diag_is_four succ_prim_is_four fourth_number_unique pythagorean_3_4_5 pythagorean_axis_counts pythagorean_from_diagonal pythagorean_from_double_diag gcd_3_4 gcd_4_5 gcd_3_5 triple_345_primitive area_is_c45_times_c90 area_doubled_is_12 area_is_6 area_equals_primorial area_is_factorial_of_primitives six_is_perfect first_natural_pythagorean_triangle -/
theorem pythagorean_triangle_table :
    c0 = c90 + c45 ∧ diagOps = 4 ∧ doubleDiag = 4 ∧ succPrim = 4 ∧
    (diagOps = doubleDiag ∧ doubleDiag = succPrim) ∧
    3 * 3 + 4 * 4 = 5 * 5 ∧ c90 * c90 + cHypLeg * cHypLeg = c0 * c0 ∧
    c90 * c90 + (c45 * c45) * (c45 * c45) = c0 * c0 ∧
    c90 * c90 + (2 * c45) * (2 * c45) = c0 * c0 ∧
    Nat.gcd 3 4 = 1 ∧ Nat.gcd 4 5 = 1 ∧ Nat.gcd 3 5 = 1 ∧
    (Nat.gcd 3 4 = 1 ∧ Nat.gcd 4 5 = 1 ∧ Nat.gcd 3 5 = 1) ∧
    triangleAreaDoubled = 2 * (c45 * c90) ∧ triangleAreaDoubled = 12 ∧
    triangleAreaDoubled / 2 = 6 ∧ triangleAreaDoubled / 2 = c90 * c45 * (c90 - c45) ∧
    6 = 1 * 2 * 3 ∧ (1 + 2 + 3 = 6 ∧ 6 = 1 * (1 + 1) * (1 + 1 + 1)) ∧
    (let leg1 := c90; let leg2 := c45 * c45; let hyp := c0
     leg1 * leg1 + leg2 * leg2 = hyp * hyp ∧ Nat.gcd leg1 leg2 = 1 ∧ Nat.gcd leg2 hyp = 1 ∧
     Nat.gcd leg1 hyp = 1 ∧ hyp = c0 ∧ c0 = c90 + c45 ∧ leg1 * leg2 / 2 = c45 * c90) := by
  decide

end PT

/-! ### `InverseDistance.v` -/

namespace ID

def encodeI (i : ℕ) : ℕ := 2 * i
def encodeN (i : ℕ) : ℕ := 2 * i + 1
def phaseGap (i : ℕ) : ℕ := encodeN i - encodeI i
def phaseGapSq (i : ℕ) : ℕ := phaseGap i * phaseGap i
def posGapSq (a b : ℕ) : ℕ := if a ≤ b then (b - a) * (b - a) else (a - b) * (a - b)
def diffSq (i : ℕ) : ℕ := encodeN i * encodeN i - encodeI i * encodeI i
def IsPerfectSq (n : ℕ) : Prop := ∃ k, k * k = n
def recover (g : ℕ) : ℕ := (g - 1) / 4
def pythagSumSq (i : ℕ) : ℕ := encodeI i * encodeI i + encodeN i * encodeN i
def invPythagGapSq (i : ℕ) : ℕ := encodeN i * encodeN i - encodeI i * encodeI i

/-- ORACLE: geometry-metric/InverseDistance.v : phase_gap_is_one perp_distance_is_unit -/
theorem phase_gap_is_one (i : ℕ) : phaseGap i = 1 := by
  unfold phaseGap encodeN encodeI; omega

/-- ORACLE: geometry-metric/InverseDistance.v : phase_gap_sq_is_one gap_is_gaussian_unit -/
theorem phase_gap_sq_is_one (i : ℕ) : phaseGapSq i = 1 := by
  rw [phaseGapSq, phase_gap_is_one]

/-- ORACLE: geometry-metric/InverseDistance.v : gap_sq_symmetric -/
theorem gap_sq_symmetric (a b : ℕ) : posGapSq a b = posGapSq b a := by
  unfold posGapSq
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp only [h1, h2, ↓reduceIte]
  · have : a = b := Nat.le_antisymm h1 h2
    subst this; rfl
  · exact absurd (Nat.le_of_not_le h1) h2

/-- ORACLE: geometry-metric/InverseDistance.v : gap_sq_zero_iff_equal -/
theorem gap_sq_zero_iff_equal (a b : ℕ) : posGapSq a b = 0 ↔ a = b := by
  unfold posGapSq
  by_cases hab : a ≤ b
  · rw [if_pos hab]
    constructor
    · intro h; rcases Nat.mul_eq_zero.1 h with h | h <;> omega
    · intro h; rw [h, Nat.sub_self, Nat.mul_zero]
  · rw [if_neg hab]
    constructor
    · intro h; rcases Nat.mul_eq_zero.1 h with h | h <;> omega
    · intro h; rw [h, Nat.sub_self, Nat.mul_zero]

theorem diffSq_eq (i : ℕ) : diffSq i = 4 * i + 1 := by
  unfold diffSq encodeN encodeI
  have : (2 * i + 1) * (2 * i + 1) = 2 * i * (2 * i) + (4 * i + 1) := by ring
  omega

/-- ORACLE: geometry-metric/InverseDistance.v : diff_sq_base -/
theorem diff_sq_base : diffSq 0 = 1 := by decide

/-- ORACLE: geometry-metric/InverseDistance.v : diff_sq_odd -/
theorem diff_sq_odd (i : ℕ) : diffSq i % 2 = 1 := by rw [diffSq_eq]; omega

/-- ORACLE: geometry-metric/InverseDistance.v : diff_sq_perfect_iff -/
theorem diff_sq_perfect_iff (i : ℕ) : IsPerfectSq (diffSq i) ↔ ∃ k, k * k = 4 * i + 1 := by
  rw [IsPerfectSq, diffSq_eq]

/-- ORACLE: geometry-metric/InverseDistance.v : diff_sq_0_perfect -/
theorem diff_sq_0_perfect : IsPerfectSq (diffSq 0) := ⟨1, by decide⟩

/-- ORACLE: geometry-metric/InverseDistance.v : diff_sq_2_perfect -/
theorem diff_sq_2_perfect : IsPerfectSq (diffSq 2) := ⟨3, by decide⟩

theorem recover_diffSq (i : ℕ) : recover (diffSq i) = i := by
  rw [diffSq_eq, recover]; omega

/-- ORACLE: geometry-metric/InverseDistance.v : full_recovery -/
theorem full_recovery (i : ℕ) :
    let g := diffSq i; let i' := recover g; encodeI i' = encodeI i ∧ encodeN i' = encodeN i := by
  show encodeI (recover (diffSq i)) = encodeI i ∧ encodeN (recover (diffSq i)) = encodeN i
  rw [recover_diffSq]; exact ⟨rfl, rfl⟩

/-- ORACLE: geometry-metric/InverseDistance.v : gap_sq_lossless -/
theorem gap_sq_lossless (i : ℕ) :
    recover (diffSq i) = i ∧ encodeI (recover (diffSq i)) = 2 * i ∧
      encodeN (recover (diffSq i)) = 2 * i + 1 := by
  rw [recover_diffSq]; exact ⟨rfl, rfl, rfl⟩

/-- ORACLE: geometry-metric/InverseDistance.v : pythag_sum_formula -/
theorem pythag_sum_formula (i : ℕ) : pythagSumSq i = 8 * i * i + 4 * i + 1 := by
  unfold pythagSumSq encodeI encodeN; ring

/-- ORACLE: geometry-metric/InverseDistance.v : inv_pythag_eq_diff_sq -/
theorem inv_pythag_eq_diff_sq (i : ℕ) : invPythagGapSq i = diffSq i := rfl

/-- ORACLE: geometry-metric/InverseDistance.v : inverse_pythag_recovers_i -/
theorem inverse_pythag_recovers_i (i : ℕ) : recover (invPythagGapSq i) = i := recover_diffSq i

/-- ORACLE: geometry-metric/InverseDistance.v : inverse_distance_closes_tower -/
theorem inverse_distance_closes_tower :
    (∀ i, encodeN i - encodeI i = 1) ∧ (∀ i, phaseGapSq i = 1) ∧
    (∀ i, diffSq i = 4 * i + 1) ∧ (∀ i, diffSq i % 2 = 1) ∧ (∀ i, recover (diffSq i) = i) ∧
    (∀ i, encodeI (recover (diffSq i)) = 2 * i ∧ encodeN (recover (diffSq i)) = 2 * i + 1) ∧
    (∀ i, recover (invPythagGapSq i) = i) :=
  ⟨phase_gap_is_one, phase_gap_sq_is_one, diffSq_eq, diff_sq_odd, recover_diffSq,
    fun i => (gap_sq_lossless i).2, inverse_pythag_recovers_i⟩

/-- ORACLE: geometry-metric/InverseDistance.v : equidistant_from_diagonal -/
theorem equidistant_from_diagonal (i j : ℕ) :
    encodeN i - encodeI i = encodeN j - encodeI j :=
  (phase_gap_is_one i).trans (phase_gap_is_one j).symm

/-- The "P vs NP" headline: `(2i+1) − 2i = 1` and `(g − 1)/4` inverts `g = 4i + 1`.
  ORACLE: geometry-metric/InverseDistance.v : INVERSE_DISTANCE_CLOSES_PVSNP -/
theorem INVERSE_DISTANCE_CLOSES_PVSNP :
    (∀ i, encodeN i - encodeI i = 1) ∧
    (∀ i j, encodeN i - encodeI i = encodeN j - encodeI j) ∧
    (∀ i, phaseGap i * phaseGap i = 1) ∧ (∀ i, recover (diffSq i) = i) ∧
    (∀ i, encodeI (recover (diffSq i)) = encodeI i ∧ encodeN (recover (diffSq i)) = encodeN i) :=
  ⟨phase_gap_is_one, equidistant_from_diagonal, phase_gap_sq_is_one, recover_diffSq,
    fun i => by rw [recover_diffSq]; exact ⟨rfl, rfl⟩⟩

end ID

end TDLean.Geometry.CoqCover3
