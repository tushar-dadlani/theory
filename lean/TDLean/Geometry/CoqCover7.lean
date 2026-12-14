/-
  TDLean.Geometry.CoqCover7 -- the unnamed results of
  `geometry-metric/PythagorasOnSymbolLengths.v` and `geometry-metric/EquatorGeometry.v`
  (phase 2 of the Coq migration).

  * `PythagorasOnSymbolLengths.v`: literal arithmetic on `2, 3, 4, 5, 13` (one TABLE theorem)
    and a few general ℕ facts (`gauss_norm_sq` symmetric, `m² + n²` is the Euclid
    hypotenuse, `3² + 4² = h² → h = 5`), ported. "Symbol inference" in the names is the
    choice `m = 2, n = 1` in Euclid's formula.
  * `EquatorGeometry.v`: the lines `y = x`, `y = −x` over ℝ, a two-element phase table, the
    Fubini–Study factor `1/(1 + r²)²` at `r² = 1`, and `sqrt(q/p)`, `(q − p)/(q + p)` for a
    "semiprime" record whose fields are only required to be `≥ 2` (no primality: a
    `Semiprime` is any pair of naturals `≥ 2`). All ported over ℝ.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime

namespace TDLean.Geometry.CoqCover7

/-! ### `PythagorasOnSymbolLengths.v` -/

namespace PS

def stepNum (_N M : ℕ) : ℕ := M
def stepDen (N _M : ℕ) : ℕ := N
def gaussNormSq (N M : ℕ) : ℕ := N * N + M * M
def IsPythagorean (a b c : ℕ) : Prop := a * a + b * b = c * c
def countPrim : ℕ := 3
def countDiag : ℕ := 2
def countRing : ℕ := 5
def diagSelfComp : ℕ := countDiag * countDiag
def pythA (m n : ℕ) : ℕ := m * m - n * n
def pythB (m n : ℕ) : ℕ := 2 * m * n
def pythC (m n : ℕ) : ℕ := m * m + n * n

/-- ORACLE: geometry-metric/PythagorasOnSymbolLengths.v : step_sub_unit -/
theorem step_sub_unit (N M : ℕ) (h : N > M) : stepNum N M < stepDen N M := h

/-- ORACLE: geometry-metric/PythagorasOnSymbolLengths.v : norm_symmetric -/
theorem norm_symmetric (N M : ℕ) : gaussNormSq N M = gaussNormSq M N := Nat.add_comm _ _

/-- ORACLE: geometry-metric/PythagorasOnSymbolLengths.v : hypotenuse_uniquely_determined -/
theorem hypotenuse_uniquely_determined (h : ℕ) (hh : 3 * 3 + 4 * 4 = h * h) : h = 5 :=
  (Nat.mul_self_inj.1 (by rw [← hh])).symm

/-- ORACLE: geometry-metric/PythagorasOnSymbolLengths.v : pyth_c_is_gauss_norm -/
theorem pyth_c_is_gauss_norm (m n : ℕ) : pythC m n = gaussNormSq m n := rfl

theorem thirteen_irreducible (a b : ℕ) (h : 13 = a * b) : a = 1 ∨ b = 1 := by
  have hd : a ∣ 13 := ⟨b, h⟩
  have key : ∀ a, a < 14 → a ∣ 13 → a = 1 ∨ a = 13 := by decide
  rcases key a (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)) hd with ha | ha
  · exact Or.inl ha
  · subst ha; right; omega

/-- ORACLE: geometry-metric/PythagorasOnSymbolLengths.v : infer_all_from_two_counts -/
theorem infer_all_from_two_counts :
    let prim := 3; let diag := 2; let ring := 5
    prim * prim + (diag * diag) * (diag * diag) = ring * ring ∧ stepNum prim diag = 2 ∧
      stepDen prim diag = 3 ∧ gaussNormSq prim diag = 13 ∧
      (13 ≥ 2 ∧ ∀ a b : ℕ, 13 = a * b → a = 1 ∨ b = 1) :=
  ⟨rfl, rfl, rfl, rfl, by decide, thirteen_irreducible⟩

/-- The literal statements of the file.
  ORACLE: geometry-metric/PythagorasOnSymbolLengths.v : diag_self_comp_is_4 pythagoras_forces_ring_count norm_1_1 norm_2_1 norm_3_2 norm_4_3 norm_4_3_perfect_sq three_four_five_from_counts triple_345_from_m2_n1 triple_345_is_symbol_inference -/
theorem symbol_lengths_table :
    diagSelfComp = 4 ∧ countPrim * countPrim + diagSelfComp * diagSelfComp = countRing * countRing ∧
    gaussNormSq 1 1 = 2 ∧ gaussNormSq 2 1 = 5 ∧ gaussNormSq 3 2 = 13 ∧ gaussNormSq 4 3 = 25 ∧
    (∃ k, k * k = gaussNormSq 4 3) ∧ IsPythagorean 3 4 5 ∧
    (pythA 2 1 = 3 ∧ pythB 2 1 = 4 ∧ pythC 2 1 = 5) ∧
    (let m := 2; let n := 1
     stepNum m n = 1 ∧ stepDen m n = 2 ∧ gaussNormSq m n = 5 ∧ pythA m n = 3 ∧ pythB m n = 4 ∧
       pythC m n = 5 ∧ IsPythagorean 3 4 5) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨5, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PS

/-! ### `EquatorGeometry.v` -/

namespace EQ

open Real

def IDiagonal (x y : ℝ) : Prop := y = x
def NDiagonal (x y : ℝ) : Prop := y = -x

/-- ORACLE: geometry-metric/EquatorGeometry.v : diagonals_orthogonal -/
theorem diagonals_orthogonal (x y1 y2 : ℝ) (h1 : IDiagonal x y1) (h2 : NDiagonal x y2)
    (hx : x ≠ 0) : (y1 / x) * (y2 / x) = -1 := by
  rw [IDiagonal] at h1; rw [NDiagonal] at h2
  rw [h1, h2, div_self hx, neg_div, div_self hx]; ring

/-- ORACLE: geometry-metric/EquatorGeometry.v : diagonals_meet_at_origin -/
theorem diagonals_meet_at_origin (x y : ℝ) (h1 : IDiagonal x y) (h2 : NDiagonal x y) :
    x = 0 ∧ y = 0 := by
  rw [IDiagonal] at h1; rw [NDiagonal] at h2
  constructor <;> linarith

inductive Phase | I | N deriving DecidableEq

def phaseComp : Phase → Phase → Phase
  | .I, .I => .I | .I, .N => .N | .N, .I => .N | .N, .N => .I

def IsInverseZero (t : Phase) : Prop :=
  ∃ a b a' b' : Phase, (a, b) ≠ (a', b') ∧ phaseComp a b = t ∧ phaseComp a' b' = t

/-- The two-element phase table.
  ORACLE: geometry-metric/EquatorGeometry.v : identity_diagonal_has_two_preimages inverse_diagonal_has_two_preimages I_is_inverse_zero N_is_inverse_zero zeros_on_two_diagonals -/
theorem phase_table :
    (phaseComp .I .I = .I ∧ phaseComp .N .N = .I ∧ Phase.I ≠ Phase.N) ∧
    (phaseComp .I .N = .N ∧ phaseComp .N .I = .N) ∧
    IsInverseZero .I ∧ IsInverseZero .N ∧ (∀ t, IsInverseZero t → t = .I ∨ t = .N) :=
  ⟨⟨rfl, rfl, by decide⟩, ⟨rfl, rfl⟩, ⟨.I, .I, .N, .N, by decide, rfl, rfl⟩,
    ⟨.I, .N, .N, .I, by decide, rfl, rfl⟩, fun t _ => by cases t <;> simp⟩

noncomputable def modSq (r : ℝ) : ℝ := r * r
noncomputable def fsConformal (r : ℝ) : ℝ := ((1 + modSq r) * (1 + modSq r))⁻¹
def OnEquator (r : ℝ) : Prop := modSq r = 1

/-- ORACLE: geometry-metric/EquatorGeometry.v : FS_on_equator_is_one_quarter -/
theorem FS_on_equator_is_one_quarter (r : ℝ) (h : OnEquator r) : fsConformal r = 4⁻¹ := by
  rw [OnEquator] at h; rw [fsConformal, h]; norm_num

/-- `EquatorGeometry.v : Semiprime` (no primality condition). -/
structure Semiprime where
  p : ℕ
  q : ℕ
  p_ge_2 : p ≥ 2
  q_ge_2 : q ≥ 2

noncomputable def spCoord (s : Semiprime) : ℝ := sqrt ((s.q : ℝ) / s.p)
def IsSquareSemiprime (s : Semiprime) : Prop := s.p = s.q
noncomputable def spHeight (s : Semiprime) : ℝ := ((s.q : ℝ) - s.p) / ((s.q : ℝ) + s.p)

/-- ORACLE: geometry-metric/EquatorGeometry.v : square_semiprime_coord -/
theorem square_semiprime_coord (s : Semiprime) (h : IsSquareSemiprime s) : spCoord s = 1 := by
  have hp : (s.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := s.p_ge_2; omega)
  rw [spCoord, ← h, div_self hp, sqrt_one]

/-- ORACLE: geometry-metric/EquatorGeometry.v : square_semiprimes_on_equator -/
theorem square_semiprimes_on_equator (s : Semiprime) (h : IsSquareSemiprime s) :
    OnEquator (spCoord s) := by
  rw [OnEquator, modSq, square_semiprime_coord s h]; norm_num

/-- ORACLE: geometry-metric/EquatorGeometry.v : FS_at_square_semiprime -/
theorem FS_at_square_semiprime (s : Semiprime) (h : IsSquareSemiprime s) :
    fsConformal (spCoord s) = 4⁻¹ :=
  FS_on_equator_is_one_quarter _ (square_semiprimes_on_equator s h)

/-- ORACLE: geometry-metric/EquatorGeometry.v : square_semiprime_height_zero -/
theorem square_semiprime_height_zero (s : Semiprime) (h : IsSquareSemiprime s) :
    spHeight s = 0 := by
  rw [spHeight, ← h]; simp

/-- ORACLE: geometry-metric/EquatorGeometry.v : general_semiprime_between_poles -/
theorem general_semiprime_between_poles (s : Semiprime) : -1 < spHeight s ∧ spHeight s < 1 := by
  have hp : (2 : ℝ) ≤ s.p := by exact_mod_cast s.p_ge_2
  have hq : (2 : ℝ) ≤ s.q := by exact_mod_cast s.q_ge_2
  have hs : (0 : ℝ) < s.q + s.p := by linarith
  rw [spHeight]
  constructor
  · rw [lt_div_iff₀ hs]; linarith
  · rw [div_lt_iff₀ hs]; linarith

/-- ORACLE: geometry-metric/EquatorGeometry.v : EQUATOR_GEOMETRY -/
theorem EQUATOR_GEOMETRY :
    (∀ t, IsInverseZero t → t = .I ∨ t = .N) ∧
    (∀ x y, IDiagonal x y → NDiagonal x y → x = 0 ∧ y = 0) ∧
    (∀ s, IsSquareSemiprime s → OnEquator (spCoord s)) ∧
    (∀ r, OnEquator r → fsConformal r = 4⁻¹) ∧
    (∀ s, -1 < spHeight s ∧ spHeight s < 1) :=
  ⟨phase_table.2.2.2.2, diagonals_meet_at_origin, square_semiprimes_on_equator,
    FS_on_equator_is_one_quarter, general_semiprime_between_poles⟩

end EQ

end TDLean.Geometry.CoqCover7
