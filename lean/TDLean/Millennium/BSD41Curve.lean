import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# `y² = x³ − 1681x` (congruent number `41`): the group law in coordinates (classical)

Mathlib's curve `E41 : y² = x³ − 1681x` over `ℚ` and its affine point group. The addition and
doubling formulas, specialised (`add_ne`, `dbl`, `add_x`, `dbl_x`), the translates by the 2-torsion
points `T₁ = (0, 0)`, `T₂ = (41, 0)`, `T₃ = (−41, 0)` (`addT1`, `addT2`, `addT3`, Möbius in `x`),
the explicit points `P₁ = (−9, 120)`, `P₂ = (841, 24360)`, `S_A = (1681/9, 67240/27) = ±(P₁ + T₁)`,
`S_C = (42025/64, 8598315/512) = ±((P₁ − P₂) + T₁)`, and the sign-ambiguity layer `PM`.
-/

set_option linter.unusedSimpArgs false

namespace TDLean.Millennium.BSD

open WeierstrassCurve WeierstrassCurve.Affine

/-- `y² = x³ − 1681x` over `ℚ`. -/
def E41 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1681, 0⟩

namespace Q41

abbrev Pt := E41.toAffine.Point

theorem E41_Δ : E41.Δ = 304006671424 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, E41]
  norm_num

theorem eqn_iff {x y : ℚ} : E41.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 1681 * x := by
  rw [Affine.equation_iff]; simp only [E41]
  constructor <;> intro h <;> linear_combination h

theorem ns {x y : ℚ} (h : y ^ 2 = x ^ 3 - 1681 * x) : E41.toAffine.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (by rw [E41_Δ]; norm_num)).mp (eqn_iff.mpr h)

theorem eqn_of_ns {x y : ℚ} (h : E41.toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 - 1681 * x :=
  eqn_iff.mp h.1

theorem some_congr {x y x' y' : ℚ} (h : E41.toAffine.Nonsingular x y) (hx : x = x')
    (hy : y = y') : ∃ h' : E41.toAffine.Nonsingular x' y', Point.some x y h = Point.some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩

theorem some_eq {x y x' y' : ℚ} (h : E41.toAffine.Nonsingular x y)
    (h' : E41.toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy; rfl

/-- Generic addition, `x₁ ≠ x₂`. -/
theorem add_ne {x₁ y₁ x₂ y₂ : ℚ} (h₁ : E41.toAffine.Nonsingular x₁ y₁)
    (h₂ : E41.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ h₃, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
      Point.some (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)
        (-((y₁ - y₂) / (x₁ - x₂) * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ - x₁) + y₁)) h₃ := by
  rw [Point.add_of_X_ne hx]
  exact some_congr _ (by simp only [addX, slope_of_X_ne hx, E41]; ring)
    (by simp only [addX, addY, negY, negAddY, slope_of_X_ne hx, E41]; ring)

/-- Doubling, `y ≠ 0`. -/
theorem dbl {x y : ℚ} (h : E41.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ h₃, Point.some x y h + Point.some x y h =
      Point.some (((3 * x ^ 2 - 1681) / (2 * y)) ^ 2 - 2 * x)
        (-((3 * x ^ 2 - 1681) / (2 * y) * (((3 * x ^ 2 - 1681) / (2 * y)) ^ 2 - 2 * x - x) + y))
        h₃ := by
  have hne : y ≠ E41.toAffine.negY x y := by
    simp only [negY, E41]; intro h'; apply hy; linear_combination h' / 2
  have hs : E41.toAffine.slope x x y y = (3 * x ^ 2 - 1681) / (2 * y) := by
    rw [slope_of_Y_ne rfl hne]; simp only [negY, E41]; congr 1 <;> ring
  rw [Point.add_self_of_Y_ne hne]
  exact some_congr _ (by simp only [addX]; rw [hs]; simp only [E41]; ring)
    (by simp only [addX, addY, negY, negAddY]; rw [hs]; simp only [E41]; ring)

/-- The `x`-coordinate of a sum, `x₁ ≠ x₂`, without the slope. -/
theorem add_x {x₁ y₁ x₂ y₂ : ℚ} (h₁ : E41.toAffine.Nonsingular x₁ y₁)
    (h₂ : E41.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ y₃ h₃, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
      Point.some (((x₁ * x₂ - 1681) * (x₁ + x₂) - 2 * y₁ * y₂) / (x₁ - x₂) ^ 2) y₃ h₃ := by
  obtain ⟨h₃, e⟩ := add_ne h₁ h₂ hx
  rw [e]
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have e1 := eqn_of_ns h₁
  have e2 := eqn_of_ns h₂
  obtain ⟨h', e'⟩ := some_congr h₃
    (x' := ((x₁ * x₂ - 1681) * (x₁ + x₂) - 2 * y₁ * y₂) / (x₁ - x₂) ^ 2)
    (by field_simp; linear_combination e1 + e2) rfl
  exact ⟨_, h', e'⟩

/-- The `x`-coordinate of a double, `y ≠ 0`. -/
theorem dbl_x {x y : ℚ} (h : E41.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ y₃ h₃, Point.some x y h + Point.some x y h =
      Point.some ((x ^ 2 + 1681) ^ 2 / (4 * (x ^ 3 - 1681 * x))) y₃ h₃ := by
  obtain ⟨h₃, e⟩ := dbl h hy
  rw [e]
  have e1 := eqn_of_ns h
  have hx : x ^ 3 - 1681 * x ≠ 0 := by rw [← e1]; exact pow_ne_zero 2 hy
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := (x ^ 2 + 1681) ^ 2 / (4 * (x ^ 3 - 1681 * x)))
    (by rw [div_pow, ← e1]; field_simp; rw [e1]; ring) rfl
  exact ⟨_, h', e'⟩

/-! ## 2-torsion -/

theorem two_tors_iff {x y : ℚ} (h : E41.toAffine.Nonsingular x y) :
    Point.some x y h + Point.some x y h = 0 ↔ y = 0 := by
  constructor
  · intro h0
    by_contra hy
    obtain ⟨h₃, e⟩ := dbl h hy
    rw [e] at h0; exact Point.some_ne_zero _ h0
  · intro hy
    apply Point.add_self_of_Y_eq
    simp only [negY, E41, hy]; ring

theorem tors_of_y0 {x : ℚ} (h : E41.toAffine.Nonsingular x 0) :
    Point.some x 0 h + Point.some x 0 h = 0 :=
  (two_tors_iff h).mpr rfl

/-! ## Explicit points -/

def mk (x y : ℚ) (h : y ^ 2 = x ^ 3 - 1681 * x) : Pt := Point.some x y (ns h)

/-- `T₁ = (0, 0)`. -/
def T1 : Pt := mk 0 0 (by norm_num)
/-- `T₂ = (41, 0)`. -/
def T2 : Pt := mk 41 0 (by norm_num)
/-- `T₃ = (−41, 0)`. -/
def T3 : Pt := mk (-41) 0 (by norm_num)
/-- **`P₁ = (−9, 120)`**. -/
def P1 : Pt := mk (-9) 120 (by norm_num)
/-- **`P₂ = (841, 24360)`**. -/
def P2 : Pt := mk 841 24360 (by norm_num)
/-- `S_A = (1681/9, 67240/27) = ±(P₁ + T₁)`. -/
def SA : Pt := mk (1681 / 9) (67240 / 27) (by norm_num)
/-- `S_C = (42025/64, 8598315/512) = ±((P₁ − P₂) + T₁)`. -/
def SC : Pt := mk (42025 / 64) (8598315 / 512) (by norm_num)

theorem T1_T1 : T1 + T1 = 0 := tors_of_y0 _
theorem T2_T2 : T2 + T2 = 0 := tors_of_y0 _
theorem T3_T3 : T3 + T3 = 0 := tors_of_y0 _

/-! ## Translation by 2-torsion (Möbius in `x`) -/

theorem addT1 {x y : ℚ} (h : E41.toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ y' h', Point.some x y h + T1 = Point.some (-1681 / x) y' h' := by
  obtain ⟨y₃, h₃, e⟩ := add_x h (ns (x := 0) (y := 0) (by norm_num)) hx
  simp only [T1, mk]; rw [e]
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := -1681 / x)
    (by simp only [sub_zero, add_zero, mul_zero, sub_neg_eq_add, mul_neg]; field_simp; ring) rfl
  exact ⟨_, h', e'⟩

theorem addT2 {x y : ℚ} (h : E41.toAffine.Nonsingular x y) (hx : x ≠ 41) :
    ∃ y' h', Point.some x y h + T2 = Point.some (41 * (x + 41) / (x - 41)) y' h' := by
  obtain ⟨y₃, h₃, e⟩ := add_x h (ns (x := 41) (y := 0) (by norm_num)) hx
  have hx' : x - 41 ≠ 0 := sub_ne_zero.mpr hx
  simp only [T2, mk]; rw [e]
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := 41 * (x + 41) / (x - 41))
    (by simp only [sub_zero, add_zero, mul_zero, sub_neg_eq_add, mul_neg]; field_simp; ring) rfl
  exact ⟨_, h', e'⟩

theorem addT3 {x y : ℚ} (h : E41.toAffine.Nonsingular x y) (hx : x ≠ -41) :
    ∃ y' h', Point.some x y h + T3 = Point.some (-41 * (x - 41) / (x + 41)) y' h' := by
  obtain ⟨y₃, h₃, e⟩ := add_x h (ns (x := -41) (y := 0) (by norm_num)) hx
  have hx' : x + 41 ≠ 0 := by intro h0; apply hx; linear_combination h0
  simp only [T3, mk]; rw [e]
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := -41 * (x - 41) / (x + 41))
    (by simp only [sub_zero, add_zero, mul_zero, sub_neg_eq_add, mul_neg]; field_simp; ring) rfl
  exact ⟨_, h', e'⟩

/-! ## Points up to sign -/

/-- `R = ±S`. -/
def PM (R S : Pt) : Prop := R = S ∨ R = -S

theorem pm_refl (R : Pt) : PM R R := Or.inl rfl

theorem pm_symm {R S : Pt} (h : PM R S) : PM S R := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

theorem pm_trans {R S U : Pt} (h1 : PM R S) (h2 : PM S U) : PM R U := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)

theorem pm_dbl {R S : Pt} (h : PM R S) : PM (R + R) (S + S) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_add _ _).symm

theorem pm_neg {R S : Pt} (h : PM R S) : PM R (-S) := by
  rcases h with rfl | rfl
  · exact Or.inr (neg_neg _).symm
  · exact Or.inl rfl

theorem neg_some' {x y : ℚ} (h : E41.toAffine.Nonsingular x y) :
    ∃ h', -(Point.some x y h) = Point.some x (-y) h' := by
  rw [Point.neg_some]
  exact some_congr _ rfl (by simp [negY, E41])

/-- A point is determined by `x` up to sign. -/
theorem pm_of_x {x y x₀ y₀ : ℚ} (h : E41.toAffine.Nonsingular x y)
    (h₀ : E41.toAffine.Nonsingular x₀ y₀) (hx : x = x₀) :
    PM (Point.some x y h) (Point.some x₀ y₀ h₀) := by
  have e := eqn_of_ns h
  have : y ^ 2 = y₀ ^ 2 := by rw [e, eqn_of_ns h₀, hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with hy | hy
  · exact Or.inl (some_eq _ _ hx hy)
  · right
    obtain ⟨h', e'⟩ := neg_some' h₀
    rw [e']; exact some_eq _ _ hx hy

/-! ## `S_A`, `S_C` -/

theorem SA_pm : PM SA (P1 + T1) := by
  obtain ⟨y', h', e'⟩ := addT1 (ns (x := -9) (y := 120) (by norm_num)) (by norm_num)
  simp only [P1, mk]; rw [e']
  simp only [SA, mk]
  exact pm_of_x _ _ (by norm_num)

/-- `x(P₁ − P₂) = −64/25`. -/
theorem P1mP2_x : ∃ y h, P1 + -P2 = Point.some (-64 / 25) y h := by
  obtain ⟨h', e'⟩ := neg_some' (ns (x := 841) (y := 24360) (by norm_num))
  simp only [P1, P2, mk]; rw [e']
  obtain ⟨y₃, h₃, e⟩ := add_x (ns (x := -9) (y := 120) (by norm_num)) h' (by norm_num)
  rw [e]
  obtain ⟨h'', e''⟩ := some_congr h₃ (x' := -64 / 25) (by norm_num) rfl
  exact ⟨_, h'', e''⟩

theorem SC_pm : PM SC ((P1 + -P2) + T1) := by
  obtain ⟨y, h, e⟩ := P1mP2_x
  rw [e]
  obtain ⟨y', h', e'⟩ := addT1 h (by norm_num)
  rw [e']
  simp only [SC, mk]
  exact pm_of_x _ _ (by norm_num)

end Q41

end TDLean.Millennium.BSD
