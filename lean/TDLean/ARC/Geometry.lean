/-
  TDLean.ARC.Geometry -- `arc-agi/ARC2_GeometricTransforms.v`: detection and application of
  the geometric rule families, and the "Gaussian unit" vocabulary checked against D₄.

  ORACLE: arc-agi/ARC2_GeometricTransforms.v

  WHAT THE ROCQ FILE PROVES. The primitives (`flip_h`, `flip_v`, `transpose`, the rotations)
  and their involution laws are ported in `TDLean.ARC.Grid`. On top of them the file defines
  `detect_geometric` (seven `grid_eqb` tests in a fixed order), `apply_geometric`, and
  `derive_function`, and proves: detection is total (an 8-way case split of an `if` chain),
  `derive_function` reproduces its demo (its first line is `if g = g_in then g_out`), and it
  applies `flip_h` to a new input when the demo is a non-palindromic flip. The Gaussian and
  dihedral claims (Part 9, 10) are an enumeration of an 8-constructor type, `D4_order := 8`,
  and a hand-written Boolean table `is_involution`.

  HERE.
  * Detection is sound and complete (`detectGeometric_sound`, `detectGeometric_unknown_iff`):
    it returns a family whose transform maps the demo input to the demo output, and it
    returns `Unknown` exactly when none of the seven does. Rocq has only totality.
  * The anti-transpose (`rotate180 ∘ transpose`) is an involution (`antiTranspose_involutive`),
    refuting Part 10's comment "the other three (Rotate90, Rotate270, anti-diag swap) are
    not"; D₄ has six involutive elements counting the identity (`d4_involutions`).
  * "Transpose = multiplication by (1+i)/√2" is false: multiplication by a square root of
    `i` is never an involution (`mul_sqrt_i_not_involutive`), while the transpose is the
    reflection `z ↦ i z̄` (`swap_eq_I_mul_conj`, `I_mul_conj_involutive`).
  * "The eight elements of D₄ = the Gaussian units": D₄ is not commutative
    (`d4_not_comm`), while `ℤ[i]ˣ` is (`gaussian_units_comm`), so no such identification
    exists.
-/
import TDLean.ARC.Grid
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

namespace TDLean.ARC.Geometry

open TDLean.ARC

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : NRuleFamily -/
inductive NRuleFamily
  | preserve | recolorOnly | countDelta | sizeFilter
  | flipH | flipV | rotate90 | rotate180 | rotate270 | transpose | unknown
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : detect_geometric -/
def detectGeometric (gi go : Grid) : NRuleFamily :=
  if gridEqb go gi then .preserve
  else if gridEqb go (flipH gi) then .flipH
  else if gridEqb go (flipV gi) then .flipV
  else if gridEqb go (rotate180 gi) then .rotate180
  else if gridEqb go (transpose gi) then .transpose
  else if gridEqb go (rotate90 gi) then .rotate90
  else if gridEqb go (rotate270 gi) then .rotate270
  else .unknown

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : apply_geometric -/
def applyGeometric : NRuleFamily → Grid → Option Grid
  | .preserve, g => some g
  | .flipH, g => some (flipH g)
  | .flipV, g => some (flipV g)
  | .rotate90, g => some (rotate90 g)
  | .rotate180, g => some (rotate180 g)
  | .rotate270, g => some (rotate270 g)
  | .transpose, g => some (transpose g)
  | _, _ => none

/-- Detection is sound: a non-`Unknown` answer reproduces the demo. Absent in Rocq, which
  proves only that the answer is one of eight constructors (`detect_geometric_total`).
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : detect_geometric_total, detect_geometric_self -/
theorem detectGeometric_sound (gi go : Grid) (h : detectGeometric gi go ≠ .unknown) :
    applyGeometric (detectGeometric gi go) gi = some go := by
  unfold detectGeometric at *
  simp only [gridEqb_eq_decide] at *
  split_ifs at * with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [applyGeometric]

/-- Detection is complete: `Unknown` exactly when none of the seven transforms fits.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : detect_geometric -/
theorem detectGeometric_unknown_iff (gi go : Grid) :
    detectGeometric gi go = .unknown ↔
      go ∉ [gi, flipH gi, flipV gi, rotate180 gi, transpose gi, rotate90 gi, rotate270 gi] := by
  unfold detectGeometric
  simp only [gridEqb_eq_decide]
  split_ifs <;> simp_all

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : detect_geometric_self -/
theorem detectGeometric_self (g : Grid) : detectGeometric g g = .preserve := by
  simp [detectGeometric, gridEqb_refl]

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : derive_function -/
def deriveFunction (gi go : Grid) (g : Grid) : Grid :=
  if gridEqb g gi then go else (applyGeometric (detectGeometric gi go) g).getD g

/-- Reproducing the demo is the lookup in `derive_function`'s first line, not detection.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : derive_function_recovers_demo -/
theorem deriveFunction_demo (gi go : Grid) : deriveFunction gi go gi = go := by
  simp [deriveFunction, gridEqb_refl]

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : derive_function_flip_h_applies,
  detect_flip_h_when_not_palindrome -/
theorem deriveFunction_flipH (gd g : Grid) (hg : g ≠ gd) (hp : flipH gd ≠ gd) :
    deriveFunction gd (flipH gd) g = flipH g := by
  have h1 : gridEqb g gd = false := by simpa [gridEqb_eq_decide] using hg
  have h2 : detectGeometric gd (flipH gd) = .flipH := by
    simp [detectGeometric, gridEqb_eq_decide, hp]
  simp [deriveFunction, h1, h2, applyGeometric]

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v : derive_function_rotate_180_applies -/
theorem deriveFunction_rotate180 (gd g : Grid) (hg : g ≠ gd) (h1 : rotate180 gd ≠ gd)
    (h2 : rotate180 gd ≠ flipH gd) (h3 : rotate180 gd ≠ flipV gd) :
    deriveFunction gd (rotate180 gd) g = rotate180 g := by
  have e1 : gridEqb g gd = false := by simpa [gridEqb_eq_decide] using hg
  have e2 : detectGeometric gd (rotate180 gd) = .rotate180 := by
    simp [detectGeometric, gridEqb_eq_decide, h1, h2, h3]
  simp [deriveFunction, e1, e2, applyGeometric]

/-! ## Involutions of D₄ -/

/-- The anti-transpose (reflection in the anti-diagonal).
  ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
def antiTranspose (g : Grid) : Grid := rotate180 (transpose g)

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem isRect_flipH {w : Nat} {g : Grid} (hr : IsRect w g) : IsRect w (flipH g) := by
  intro r h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  simp [hr s hs]

/-- ORACLE: arc-agi/ARC2_GeometricTransforms.v -- auxiliary to this port -/
theorem isRect_flipV {w : Nat} {g : Grid} (hr : IsRect w g) : IsRect w (flipV g) :=
  fun r h => hr r (by simpa [flipV] using h)

/-- The anti-diagonal swap IS an involution on rectangular grids with a column. Rocq's
  Part 10 says it is not ("The other three (Rotate90, Rotate270, anti-diag swap) are not").
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : is_involution, five_involutions -/
theorem antiTranspose_involutive {w : Nat} {g : Grid} (hr : IsRect w g) (hw : 0 < w) :
    antiTranspose (antiTranspose g) = g := by
  by_cases hne : g = []
  · subst hne; rfl
  have hT := transpose_rect hne hr
  have hTne : transpose g ≠ [] := by
    rw [← List.length_pos_iff, transpose_length hne hr]; exact hw
  have hHne : flipH (transpose g) ≠ [] := by simpa [flipH] using hTne
  unfold antiTranspose rotate180
  rw [transpose_flipV hHne (isRect_flipH hT), transpose_flipH hTne hT,
    transpose_transpose hr (Or.inr hw)]
  rw [flipH_flipH, flipV_flipV]

/-- On a generic square, exactly six of the eight D₄ elements square to the identity
  (identity, both flips, the half-turn, both diagonal reflections); Rocq's table marks
  five, omitting the anti-diagonal. ORACLE: arc-agi/ARC2_GeometricTransforms.v : five_involutions -/
theorem d4_involutions :
    (d4.filter (fun f => f (f [[1, 2], [3, 4]]) == [[1, 2], [3, 4]])).length = 6 := by
  decide

/-- D₄ is not commutative: `flip_h ∘ rotate_90 ≠ rotate_90 ∘ flip_h`.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : GUnit, eight_gaussian_units -/
theorem d4_not_comm : flipH (rotate90 [[1, 2], [3, 4]]) ≠ rotate90 (flipH [[1, 2], [3, 4]]) := by
  decide

/-- The units of `ℤ[i]` commute (there are four of them: `±1, ±i`), so D₄ is not
  "the 8 elements of {±1, ±i} ∪ {their conjugate counterparts}" as a group.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : GUnit, D4_order_is_8 -/
theorem gaussian_units_comm (a b : (GaussianInt)ˣ) : a * b = b * a := mul_comm a b

/-! ## The "Gaussian unit" of the transpose -/

/-- Multiplication by any square root of `i` (such as `(1+i)/√2`) is a rotation by 45°,
  not an involution; the header's "Transpose = (1+i)/√2" is false.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : GU_diag_swap, family_to_gunit -/
theorem mul_sqrt_i_not_involutive (ω : ℂ) (hω : ω ^ 2 = Complex.I) :
    ¬ Function.Involutive (fun z : ℂ => ω * z) := by
  intro h
  have h1 := h 1
  simp only [mul_one] at h1
  have : ω ^ 2 = 1 := by rw [sq]; exact h1
  rw [hω] at this
  have := congrArg Complex.im this
  simp at this

/-- The swap `(x, y) ↦ (y, x)` of the coordinates of `z = x + iy` is `z ↦ i z̄`: a reflection,
  not a multiplication.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : GU_diag_swap -/
theorem swap_eq_I_mul_conj (x y : ℝ) :
    Complex.I * (starRingEnd ℂ) ⟨x, y⟩ = ⟨y, x⟩ := by
  apply Complex.ext <;> simp

/-- `z ↦ i z̄` is an involution, as a reflection must be.
  ORACLE: arc-agi/ARC2_GeometricTransforms.v : is_involution -/
theorem I_mul_conj_involutive : Function.Involutive (fun z : ℂ => Complex.I * (starRingEnd ℂ) z) := by
  intro z
  apply Complex.ext <;> simp

end TDLean.ARC.Geometry
