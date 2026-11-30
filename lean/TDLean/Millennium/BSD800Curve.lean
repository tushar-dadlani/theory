import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# `y² = x³ − 25x` (Cremona 800): the group law in coordinates (classical)

Mathlib's curve `E800 : y² = x³ − 25x` over `ℚ` and its affine point group. The addition and
doubling formulas, specialised (`add_ne`, `dbl`), the translates by the 2-torsion points
`T₁ = (0, 0)`, `T₂ = (5, 0)`, `T₃ = (−5, 0)` (`addT1`, `addT2`, `addT3`, Möbius in `x`), and the
explicit points `P = (−4, 6)`, `S₁ = P + T₁ = (25/4, 75/8)`, `S₁ + T₂ = (45, −300)`,
`S₁ + T₃ = (−5/9, −100/27)`.
-/

set_option linter.unusedSimpArgs false

namespace TDLean.Millennium.BSD

open WeierstrassCurve WeierstrassCurve.Affine

/-- `y² = x³ − 25x` over `ℚ`. -/
def E800 : WeierstrassCurve ℚ := ⟨0, 0, 0, -25, 0⟩

namespace E8

abbrev Pt := E800.toAffine.Point

theorem E800_Δ : E800.Δ = 1000000 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, E800]
  norm_num

theorem eqn_iff {x y : ℚ} : E800.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 25 * x := by
  rw [Affine.equation_iff]; simp only [E800]
  constructor <;> intro h <;> linear_combination h

theorem ns {x y : ℚ} (h : y ^ 2 = x ^ 3 - 25 * x) : E800.toAffine.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (by rw [E800_Δ]; norm_num)).mp (eqn_iff.mpr h)

theorem eqn_of_ns {x y : ℚ} (h : E800.toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 - 25 * x :=
  eqn_iff.mp h.1

theorem some_congr {x y x' y' : ℚ} (h : E800.toAffine.Nonsingular x y) (hx : x = x')
    (hy : y = y') : ∃ h' : E800.toAffine.Nonsingular x' y', Point.some x y h = Point.some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩

/-- Generic addition, `x₁ ≠ x₂`. -/
theorem add_ne {x₁ y₁ x₂ y₂ : ℚ} (h₁ : E800.toAffine.Nonsingular x₁ y₁)
    (h₂ : E800.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ h₃, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
      Point.some (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)
        (-((y₁ - y₂) / (x₁ - x₂) * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ - x₁) + y₁)) h₃ := by
  rw [Point.add_of_X_ne hx]
  exact some_congr _ (by simp only [addX, slope_of_X_ne hx, E800]; ring)
    (by simp only [addX, addY, negY, negAddY, slope_of_X_ne hx, E800]; ring)

/-- Doubling, `y ≠ 0`. -/
theorem dbl {x y : ℚ} (h : E800.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ h₃, Point.some x y h + Point.some x y h =
      Point.some (((3 * x ^ 2 - 25) / (2 * y)) ^ 2 - 2 * x)
        (-((3 * x ^ 2 - 25) / (2 * y) * (((3 * x ^ 2 - 25) / (2 * y)) ^ 2 - 2 * x - x) + y)) h₃ := by
  have hne : y ≠ E800.toAffine.negY x y := by
    simp only [negY, E800]; intro h'; apply hy; linear_combination h' / 2
  have hs : E800.toAffine.slope x x y y = (3 * x ^ 2 - 25) / (2 * y) := by
    rw [slope_of_Y_ne rfl hne]; simp only [negY, E800]; congr 1 <;> ring
  rw [Point.add_self_of_Y_ne hne]
  exact some_congr _ (by simp only [addX]; rw [hs]; simp only [E800]; ring)
    (by simp only [addX, addY, negY, negAddY]; rw [hs]; simp only [E800]; ring)

/-- The `x`-coordinate of a sum, `x₁ ≠ x₂`, without the slope. -/
theorem add_x {x₁ y₁ x₂ y₂ : ℚ} (h₁ : E800.toAffine.Nonsingular x₁ y₁)
    (h₂ : E800.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ y₃ h₃, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
      Point.some (((x₁ * x₂ - 25) * (x₁ + x₂) - 2 * y₁ * y₂) / (x₁ - x₂) ^ 2) y₃ h₃ := by
  obtain ⟨h₃, e⟩ := add_ne h₁ h₂ hx
  rw [e]
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have e1 := eqn_of_ns h₁
  have e2 := eqn_of_ns h₂
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := ((x₁ * x₂ - 25) * (x₁ + x₂) - 2 * y₁ * y₂) / (x₁ - x₂) ^ 2)
    (by field_simp; linear_combination e1 + e2) rfl
  exact ⟨_, h', e'⟩

/-- The `x`-coordinate of a double, `y ≠ 0`. -/
theorem dbl_x {x y : ℚ} (h : E800.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ y₃ h₃, Point.some x y h + Point.some x y h =
      Point.some ((x ^ 2 + 25) ^ 2 / (4 * (x ^ 3 - 25 * x))) y₃ h₃ := by
  obtain ⟨h₃, e⟩ := dbl h hy
  rw [e]
  have e1 := eqn_of_ns h
  have hx : x ^ 3 - 25 * x ≠ 0 := by rw [← e1]; exact pow_ne_zero 2 hy
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := (x ^ 2 + 25) ^ 2 / (4 * (x ^ 3 - 25 * x)))
    (by rw [div_pow, ← e1]; field_simp; rw [e1]; ring) rfl
  exact ⟨_, h', e'⟩

/-! ## 2-torsion -/

theorem two_tors_iff {x y : ℚ} (h : E800.toAffine.Nonsingular x y) :
    Point.some x y h + Point.some x y h = 0 ↔ y = 0 := by
  constructor
  · intro h0
    by_contra hy
    obtain ⟨h₃, e⟩ := dbl h hy
    rw [e] at h0; exact Point.some_ne_zero _ h0
  · intro hy
    apply Point.add_self_of_Y_eq
    simp only [negY, E800, hy]; ring

/-! ## The line identity: `(x₁ − e)(x₂ − e)(x₃ − e) = (ℓ(e − x₁) + y₁)²` at the roots `e` -/

theorem line_id {x₁ y₁ x₂ y₂ e : ℚ} (h₁ : y₁ ^ 2 = x₁ ^ 3 - 25 * x₁) (h₂ : y₂ ^ 2 = x₂ ^ 3 - 25 * x₂)
    (hx : x₁ ≠ x₂) (he : e ^ 3 - 25 * e = 0) :
    (x₁ - e) * (x₂ - e) * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ - e) =
      ((y₁ - y₂) / (x₁ - x₂) * (e - x₁) + y₁) ^ 2 := by
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hy₂ : y₂ = y₁ - (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) := by field_simp; ring
  generalize (y₁ - y₂) / (x₁ - x₂) = L at hy₂ ⊢
  rw [hy₂] at h₂
  have key : (x₁ - x₂) * ((x₁ - e) * (x₂ - e) * (L ^ 2 - x₁ - x₂ - e) -
      ((L * (e - x₁) + y₁) ^ 2 - (e ^ 3 - 25 * e))) = 0 := by
    linear_combination (-(e - x₂)) * h₁ + (e - x₁) * h₂
  have := (mul_eq_zero.mp key).resolve_left hd
  linear_combination this - he

/-! ## Halving: if `x, x − 5, x + 5` are squares, the point is a double -/

theorem some_eq {x y x' y' : ℚ} (h : E800.toAffine.Nonsingular x y)
    (h' : E800.toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy; rfl

theorem halve {x₀ y₀ r₁ r₂ r₃ : ℚ} (hQ : E800.toAffine.Nonsingular x₀ y₀) (h₁ : r₁ ^ 2 = x₀)
    (h₂ : r₂ ^ 2 = x₀ - 5) (h₃ : r₃ ^ 2 = x₀ + 5) (hy : r₁ * r₂ * r₃ = y₀) :
    ∃ x' y' h', Point.some x' y' h' + Point.some x' y' h' = Point.some x₀ y₀ hQ ∧ y' ≠ 0 := by
  have E1 : (r₁ + r₂) * (r₂ + r₃) = (r₁ + r₂) * (r₁ + r₃) - 5 := by linear_combination h₂ - h₁
  have E2 : (r₁ + r₃) * (r₂ + r₃) = (r₁ + r₂) * (r₁ + r₃) + 5 := by linear_combination h₃ - h₁
  have hyne : (r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃) ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · have : (5 : ℚ) = 0 := by linear_combination (r₁ - r₂) * h0 - h₁ + h₂
        norm_num at this
      · have : (5 : ℚ) = 0 := by linear_combination (r₃ - r₁) * h0 + h₁ - h₃
        norm_num at this
    · have : (10 : ℚ) = 0 := by linear_combination (r₃ - r₂) * h0 + h₂ - h₃
      norm_num at this
  have hc : ((r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃)) ^ 2 =
      ((r₁ + r₂) * (r₁ + r₃)) ^ 3 - 25 * ((r₁ + r₂) * (r₁ + r₃)) := by
    linear_combination ((r₁ + r₂) * (r₁ + r₃) * ((r₁ + r₃) * (r₂ + r₃))) * E1 +
      ((r₁ + r₂) * (r₁ + r₃) * ((r₁ + r₂) * (r₁ + r₃) - 5)) * E2
  have h' := ns hc
  refine ⟨_, _, h', ?_, hyne⟩
  obtain ⟨h₄, e⟩ := dbl h' hyne
  rw [e]
  have hL : (3 * ((r₁ + r₂) * (r₁ + r₃)) ^ 2 - 25) / (2 * ((r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃))) =
      r₁ + r₂ + r₃ := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hyne)]
    linear_combination (-((r₁ + r₂) * (r₁ + r₃)) - (r₁ + r₃) * (r₂ + r₃)) * E1 +
      (-(2 * ((r₁ + r₂) * (r₁ + r₃))) + 5) * E2
  apply some_eq
  · rw [hL]; linear_combination h₂ + h₃ - h₁
  · rw [hL, ← hy]; linear_combination (-(r₁ + r₂ + r₃)) * (h₂ + h₃ - 2 * h₁)

/-! ## Explicit points -/

def mk (x y : ℚ) (h : y ^ 2 = x ^ 3 - 25 * x) : Pt := Point.some x y (ns h)

/-- `T₁ = (0, 0)`. -/
def T1 : Pt := mk 0 0 (by norm_num)
/-- `T₂ = (5, 0)`. -/
def T2 : Pt := mk 5 0 (by norm_num)
/-- `T₃ = (−5, 0)`. -/
def T3 : Pt := mk (-5) 0 (by norm_num)
/-- **`P = (−4, 6)`**, the generator. -/
def P : Pt := mk (-4) 6 (by norm_num)
/-- `S₁ = P + T₁ = (25/4, 75/8)`. -/
def S1 : Pt := mk (25 / 4) (75 / 8) (by norm_num)
/-- `S₂ = S₁ + T₂ = (45, −300)`. -/
def S2 : Pt := mk 45 (-300) (by norm_num)
/-- `S₃ = S₁ + T₃ = (−5/9, −100/27)`. -/
def S3 : Pt := mk (-5 / 9) (-100 / 27) (by norm_num)

theorem tors_of_y0 {x : ℚ} (h : E800.toAffine.Nonsingular x 0) : Point.some x 0 h + Point.some x 0 h = 0 :=
  (two_tors_iff h).mpr rfl

theorem T1_T1 : T1 + T1 = 0 := tors_of_y0 _
theorem T2_T2 : T2 + T2 = 0 := tors_of_y0 _
theorem T3_T3 : T3 + T3 = 0 := tors_of_y0 _

theorem S1_T1 : S1 + T1 = P := by
  obtain ⟨h, e⟩ := add_ne (ns (x := 25 / 4) (y := 75 / 8) (by norm_num))
    (ns (x := 0) (y := 0) (by norm_num)) (by norm_num)
  simp only [S1, T1, P, mk]; rw [e]; apply some_eq <;> norm_num

theorem S1_T2 : S1 + T2 = S2 := by
  obtain ⟨h, e⟩ := add_ne (ns (x := 25 / 4) (y := 75 / 8) (by norm_num))
    (ns (x := 5) (y := 0) (by norm_num)) (by norm_num)
  simp only [S1, T2, S2, mk]; rw [e]; apply some_eq <;> norm_num

theorem S1_T3 : S1 + T3 = S3 := by
  obtain ⟨h, e⟩ := add_ne (ns (x := 25 / 4) (y := 75 / 8) (by norm_num))
    (ns (x := -5) (y := 0) (by norm_num)) (by norm_num)
  simp only [S1, T3, S3, mk]; rw [e]; apply some_eq <;> norm_num

/-! ## Translation by 2-torsion (Möbius in `x`) -/

theorem addT1 {x y : ℚ} (h : E800.toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ y' h', Point.some x y h + T1 = Point.some (-25 / x) y' h' := by
  obtain ⟨y₃, h₃, e⟩ := add_x h (ns (x := 0) (y := 0) (by norm_num)) hx
  simp only [T1, mk]; rw [e]
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := -25 / x) (by simp only [sub_zero, add_zero, mul_zero, sub_neg_eq_add, mul_neg]; field_simp; ring) rfl
  exact ⟨_, h', e'⟩

theorem addT2 {x y : ℚ} (h : E800.toAffine.Nonsingular x y) (hx : x ≠ 5) :
    ∃ y' h', Point.some x y h + T2 = Point.some (5 * (x + 5) / (x - 5)) y' h' := by
  obtain ⟨y₃, h₃, e⟩ := add_x h (ns (x := 5) (y := 0) (by norm_num)) hx
  have hx' : x - 5 ≠ 0 := sub_ne_zero.mpr hx
  simp only [T2, mk]; rw [e]
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := 5 * (x + 5) / (x - 5)) (by simp only [sub_zero, add_zero, mul_zero, sub_neg_eq_add, mul_neg]; field_simp; ring) rfl
  exact ⟨_, h', e'⟩

theorem addT3 {x y : ℚ} (h : E800.toAffine.Nonsingular x y) (hx : x ≠ -5) :
    ∃ y' h', Point.some x y h + T3 = Point.some (-5 * (x - 5) / (x + 5)) y' h' := by
  obtain ⟨y₃, h₃, e⟩ := add_x h (ns (x := -5) (y := 0) (by norm_num)) hx
  have hx' : x + 5 ≠ 0 := by intro h0; apply hx; linear_combination h0
  simp only [T3, mk]; rw [e]
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := -5 * (x - 5) / (x + 5)) (by simp only [sub_zero, add_zero, mul_zero, sub_neg_eq_add, mul_neg]; field_simp; ring) rfl
  exact ⟨_, h', e'⟩

end E8

end TDLean.Millennium.BSD
