import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# `y² = x³ − 17x` (conductor `9248`): the group law in coordinates (classical)

Mathlib's curve `E17 : y² = x³ − 17x` over `ℚ` and its affine point group. Only one 2-torsion
point is rational, `T = (0, 0)` (`x² = 17` has no rational root).

* the addition and doubling formulas (`add_ne`, `dbl`, `add_x`, `dbl_x`), the translate by `T`
  (`addT`: `x ↦ −17/x`) and the line identity (`line_id`, over any field, at any root `e` of
  `e³ = 17e`; used at `e = 0` over `ℚ` and at `e = √17` over `ℝ`);
* **`halve`**: if `x₀ = r²` and `x₀ − √17 = (c + e√17)²` (i.e. `c² + 17e² = r²`, `2ce = −1`),
  then `(x₀, y₀)` is a double: with the sign of `r` fixed by `r(c² − 17e²) = y₀`, the half is
  `X = 2c(r + c)`, `Y = 2cX`;
* **`dbl_data`**: conversely the `x`-coordinate of a double `2W` is such an `x₀`
  (`r = (x_W² + 17)/(2y_W)`, `c = (x_W² − 17)/(2y_W)`, `e = −x_W/y_W`);
* explicit points `P₁ = (−1, 4)`, `P₂ = (−4, 2)` (the generators), `S₂ = P₂ − P₁ = (9, 24)` and
  the translates `P₁ + T = (17, 68)`, `P₂ + T = (17/4, 17/8)`, `S₂ + T = (−17/9, 136/27)`,
  `P₁ + P₂ = (49/9, −224/27)`, `2P₁ = (81/16, 423/64)`, `2P₁ − P₂ = (−4/25, −206/125)`,
  `T + P₁ + P₂ = (−153/49, −1632/343)`.
-/

set_option linter.unusedSimpArgs false

namespace TDLean.Millennium.BSD

open WeierstrassCurve WeierstrassCurve.Affine

/-- `y² = x³ − 17x` over `ℚ`. -/
def E17 : WeierstrassCurve ℚ := ⟨0, 0, 0, -17, 0⟩

namespace Q17

abbrev Pt := E17.toAffine.Point

theorem E17_Δ : E17.Δ = 314432 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, E17]
  norm_num

theorem eqn_iff {x y : ℚ} : E17.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 17 * x := by
  rw [Affine.equation_iff]; simp only [E17]
  constructor <;> intro h <;> linear_combination h

theorem ns {x y : ℚ} (h : y ^ 2 = x ^ 3 - 17 * x) : E17.toAffine.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (by rw [E17_Δ]; norm_num)).mp (eqn_iff.mpr h)

theorem eqn_of_ns {x y : ℚ} (h : E17.toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 - 17 * x :=
  eqn_iff.mp h.1

theorem some_congr {x y x' y' : ℚ} (h : E17.toAffine.Nonsingular x y) (hx : x = x')
    (hy : y = y') : ∃ h' : E17.toAffine.Nonsingular x' y', Point.some x y h = Point.some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩

theorem some_eq {x y x' y' : ℚ} (h : E17.toAffine.Nonsingular x y)
    (h' : E17.toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy; rfl

/-- Generic addition, `x₁ ≠ x₂`. -/
theorem add_ne {x₁ y₁ x₂ y₂ : ℚ} (h₁ : E17.toAffine.Nonsingular x₁ y₁)
    (h₂ : E17.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ h₃, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
      Point.some (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)
        (-((y₁ - y₂) / (x₁ - x₂) * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ - x₁) + y₁)) h₃ := by
  rw [Point.add_of_X_ne hx]
  exact some_congr _ (by simp only [addX, slope_of_X_ne hx, E17]; ring)
    (by simp only [addX, addY, negY, negAddY, slope_of_X_ne hx, E17]; ring)

/-- Doubling, `y ≠ 0`. -/
theorem dbl {x y : ℚ} (h : E17.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ h₃, Point.some x y h + Point.some x y h =
      Point.some (((3 * x ^ 2 - 17) / (2 * y)) ^ 2 - 2 * x)
        (-((3 * x ^ 2 - 17) / (2 * y) * (((3 * x ^ 2 - 17) / (2 * y)) ^ 2 - 2 * x - x) + y)) h₃ := by
  have hne : y ≠ E17.toAffine.negY x y := by
    simp only [negY, E17]; intro h'; apply hy; linear_combination h' / 2
  have hs : E17.toAffine.slope x x y y = (3 * x ^ 2 - 17) / (2 * y) := by
    rw [slope_of_Y_ne rfl hne]; simp only [negY, E17]; congr 1 <;> ring
  rw [Point.add_self_of_Y_ne hne]
  exact some_congr _ (by simp only [addX]; rw [hs]; simp only [E17]; ring)
    (by simp only [addX, addY, negY, negAddY]; rw [hs]; simp only [E17]; ring)

/-- The `x`-coordinate of a sum, `x₁ ≠ x₂`, without the slope. -/
theorem add_x {x₁ y₁ x₂ y₂ : ℚ} (h₁ : E17.toAffine.Nonsingular x₁ y₁)
    (h₂ : E17.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ y₃ h₃, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
      Point.some (((x₁ * x₂ - 17) * (x₁ + x₂) - 2 * y₁ * y₂) / (x₁ - x₂) ^ 2) y₃ h₃ := by
  obtain ⟨h₃, e⟩ := add_ne h₁ h₂ hx
  rw [e]
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have e1 := eqn_of_ns h₁
  have e2 := eqn_of_ns h₂
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := ((x₁ * x₂ - 17) * (x₁ + x₂) - 2 * y₁ * y₂) / (x₁ - x₂) ^ 2)
    (by field_simp; linear_combination e1 + e2) rfl
  exact ⟨_, h', e'⟩

/-- The `x`-coordinate of a double, `y ≠ 0`. -/
theorem dbl_x {x y : ℚ} (h : E17.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ y₃ h₃, Point.some x y h + Point.some x y h =
      Point.some ((x ^ 2 + 17) ^ 2 / (4 * (x ^ 3 - 17 * x))) y₃ h₃ := by
  obtain ⟨h₃, e⟩ := dbl h hy
  rw [e]
  have e1 := eqn_of_ns h
  have hx : x ^ 3 - 17 * x ≠ 0 := by rw [← e1]; exact pow_ne_zero 2 hy
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := (x ^ 2 + 17) ^ 2 / (4 * (x ^ 3 - 17 * x)))
    (by rw [div_pow, ← e1]; field_simp; rw [e1]; ring) rfl
  exact ⟨_, h', e'⟩

/-! ## 2-torsion -/

theorem two_tors_iff {x y : ℚ} (h : E17.toAffine.Nonsingular x y) :
    Point.some x y h + Point.some x y h = 0 ↔ y = 0 := by
  constructor
  · intro h0
    by_contra hy
    obtain ⟨h₃, e⟩ := dbl h hy
    rw [e] at h0; exact Point.some_ne_zero _ h0
  · intro hy
    apply Point.add_self_of_Y_eq
    simp only [negY, E17, hy]; ring

/-! ## The line identity: `(x₁ − e)(x₂ − e)(x₃ − e) = (ℓ(e − x₁) + y₁)²` at the roots `e` -/

theorem line_id {F : Type*} [Field F] {x₁ y₁ x₂ y₂ e : F} (h₁ : y₁ ^ 2 = x₁ ^ 3 - 17 * x₁)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 - 17 * x₂) (hx : x₁ ≠ x₂) (he : e ^ 3 - 17 * e = 0) :
    (x₁ - e) * (x₂ - e) * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ - e) =
      ((y₁ - y₂) / (x₁ - x₂) * (e - x₁) + y₁) ^ 2 := by
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hy₂ : y₂ = y₁ - (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) := by field_simp; ring
  generalize (y₁ - y₂) / (x₁ - x₂) = L at hy₂ ⊢
  rw [hy₂] at h₂
  have key : (x₁ - x₂) * ((x₁ - e) * (x₂ - e) * (L ^ 2 - x₁ - x₂ - e) -
      ((L * (e - x₁) + y₁) ^ 2 - (e ^ 3 - 17 * e))) = 0 := by
    linear_combination (-(e - x₂)) * h₁ + (e - x₁) * h₂
  have := (mul_eq_zero.mp key).resolve_left hd
  linear_combination this - he

/-! ## Halving -/

/-- **Halving.** If `x₀ = u²` with `u² = c² + 17e²`, `2ce = −1` and `u(c² − 17e²) = y₀`, then
`(x₀, y₀) = 2(X, Y)` with `X = 2c(u + c)`, `Y = 2cX ≠ 0` (given `X ≠ 0`). -/
theorem halve_of {x₀ y₀ u c e : ℚ} (hQ : E17.toAffine.Nonsingular x₀ y₀) (hu : u ^ 2 = x₀)
    (hc : u ^ 2 = c ^ 2 + 17 * e ^ 2) (hce : 2 * c * e = -1) (hy : u * (c ^ 2 - 17 * e ^ 2) = y₀)
    (hX : 2 * c * (u + c) ≠ 0) :
    ∃ x' y' h', Point.some x' y' h' + Point.some x' y' h' = Point.some x₀ y₀ hQ ∧ y' ≠ 0 := by
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hce
  have key : 4 * c ^ 2 * (u ^ 2 - c ^ 2) - 17 = 0 := by
    linear_combination (4 * c ^ 2) * hc + 17 * (2 * c * e - 1) * hce
  have hcurve : (2 * c * (2 * c * (u + c))) ^ 2 =
      (2 * c * (u + c)) ^ 3 - 17 * (2 * c * (u + c)) := by
    linear_combination (-2 * c * (u + c)) * key
  have hY : 2 * c * (2 * c * (u + c)) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hX
  have h' := ns hcurve
  refine ⟨_, _, h', ?_, hY⟩
  obtain ⟨h₄, eq⟩ := dbl h' hY
  rw [eq]
  have hL : (3 * (2 * c * (u + c)) ^ 2 - 17) / (2 * (2 * c * (2 * c * (u + c)))) = u + 2 * c := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hY)]
    linear_combination key
  apply some_eq
  · rw [hL]; linear_combination hu
  · rw [hL, ← hy]; linear_combination (-u) * hc

/-- **Halving**, sign-free: `x₀ = r²`, `c² + 17e² = x₀`, `2ce = −1`. -/
theorem halve {x₀ y₀ r c e : ℚ} (hQ : E17.toAffine.Nonsingular x₀ y₀) (hr : r ^ 2 = x₀)
    (hc : c ^ 2 + 17 * e ^ 2 = x₀) (hce : 2 * c * e = -1) :
    ∃ x' y' h', Point.some x' y' h' + Point.some x' y' h' = Point.some x₀ y₀ hQ ∧ y' ≠ 0 := by
  have e0 := eqn_of_ns hQ
  have hsq : (r * (c ^ 2 - 17 * e ^ 2)) ^ 2 = y₀ ^ 2 := by
    rw [e0, ← hr]
    have : (c ^ 2 - 17 * e ^ 2) ^ 2 = (c ^ 2 + 17 * e ^ 2) ^ 2 - 17 * (2 * c * e) ^ 2 := by ring
    rw [mul_pow, this, hce, hc, ← hr]; ring
  have hX : ∀ u : ℚ, u ^ 2 = c ^ 2 + 17 * e ^ 2 → 2 * c * (u + c) ≠ 0 := by
    intro u hu h0
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at hce
    have huc : u + c = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exfalso; exact mul_ne_zero two_ne_zero hc0 h
      · exact h
    have : u = -c := by linear_combination huc
    rw [this] at hu
    have he : e ^ 2 = 0 := by linear_combination -hu / 17
    have : e = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp he
    rw [this] at hce; norm_num at hce
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact halve_of hQ hr (by rw [hr, hc]) hce h (hX r (by rw [hr, hc]))
  · exact halve_of hQ (u := -r) (by rw [neg_sq, hr]) (by rw [neg_sq, hr, hc]) hce
      (by linear_combination -h) (hX (-r) (by rw [neg_sq, hr, hc]))

/-- **The `x`-coordinate of a double** is `r² = c² + 17e²` with `2ce = −1`. -/
theorem dbl_data {x y : ℚ} (h : E17.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x₀ y₀ h₀, Point.some x y h + Point.some x y h = Point.some x₀ y₀ h₀ ∧
      ∃ r c e : ℚ, r ^ 2 = x₀ ∧ c ^ 2 + 17 * e ^ 2 = x₀ ∧ 2 * c * e = -1 := by
  obtain ⟨y₃, h₃, eq⟩ := dbl_x h hy
  refine ⟨_, _, h₃, eq, (x ^ 2 + 17) / (2 * y), (x ^ 2 - 17) / (2 * y), -x / y, ?_, ?_, ?_⟩
  · rw [div_pow, ← eqn_of_ns h]; field_simp; ring
  · rw [← eqn_of_ns h]; field_simp; ring
  · field_simp; linear_combination eqn_of_ns h

/-! ## Explicit points -/

def mk (x y : ℚ) (h : y ^ 2 = x ^ 3 - 17 * x) : Pt := Point.some x y (ns h)

/-- `T = (0, 0)`. -/
def T : Pt := mk 0 0 (by norm_num)
/-- **`P₁ = (−1, 4)`**. -/
def P1 : Pt := mk (-1) 4 (by norm_num)
/-- **`P₂ = (−4, 2)`**. -/
def P2 : Pt := mk (-4) 2 (by norm_num)
/-- `S₂ = P₂ − P₁ = (9, 24)`. -/
def S2 : Pt := mk 9 24 (by norm_num)
/-- `P₁ + T = (17, 68)`. -/
def P1T : Pt := mk 17 68 (by norm_num)
/-- `P₂ + T = (17/4, 17/8)`. -/
def P2T : Pt := mk (17 / 4) (17 / 8) (by norm_num)
/-- `S₂ + T = (−17/9, 136/27)`. -/
def S2T : Pt := mk (-17 / 9) (136 / 27) (by norm_num)
/-- `P₁ + P₂ = (49/9, −224/27)`. -/
def P12 : Pt := mk (49 / 9) (-224 / 27) (by norm_num)
/-- `2P₁ = (81/16, 423/64)`. -/
def D1 : Pt := mk (81 / 16) (423 / 64) (by norm_num)
/-- `2P₁ − P₂ = (−4/25, −206/125)`. -/
def D1m2 : Pt := mk (-4 / 25) (-206 / 125) (by norm_num)
/-- `T + P₁ + P₂ = (−153/49, −1632/343)`. -/
def P12T : Pt := mk (-153 / 49) (-1632 / 343) (by norm_num)

theorem tors_of_y0 {x : ℚ} (h : E17.toAffine.Nonsingular x 0) :
    Point.some x 0 h + Point.some x 0 h = 0 :=
  (two_tors_iff h).mpr rfl

theorem T_T : T + T = 0 := tors_of_y0 _

/-! ## Translation by `T` (`x ↦ −17/x`) -/

theorem addT {x y : ℚ} (h : E17.toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ y' h', Point.some x y h + T = Point.some (-17 / x) y' h' := by
  obtain ⟨y₃, h₃, e⟩ := add_x h (ns (x := 0) (y := 0) (by norm_num)) hx
  simp only [T, mk]; rw [e]
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := -17 / x) (by
    simp only [sub_zero, add_zero, mul_zero, sub_neg_eq_add, mul_neg]; field_simp; ring) rfl
  exact ⟨_, h', e'⟩

/-! ## The relations between the explicit points -/

theorem P1_T : P1 + T = P1T := by
  obtain ⟨h, e⟩ := add_ne (ns (x := -1) (y := 4) (by norm_num))
    (ns (x := 0) (y := 0) (by norm_num)) (by norm_num)
  simp only [P1, T, P1T, mk]; rw [e]; apply some_eq <;> norm_num

theorem P2_T : P2 + T = P2T := by
  obtain ⟨h, e⟩ := add_ne (ns (x := -4) (y := 2) (by norm_num))
    (ns (x := 0) (y := 0) (by norm_num)) (by norm_num)
  simp only [P2, T, P2T, mk]; rw [e]; apply some_eq <;> norm_num

theorem S2_T : S2 + T = S2T := by
  obtain ⟨h, e⟩ := add_ne (ns (x := 9) (y := 24) (by norm_num))
    (ns (x := 0) (y := 0) (by norm_num)) (by norm_num)
  simp only [S2, T, S2T, mk]; rw [e]; apply some_eq <;> norm_num

theorem S2_P1 : S2 + P1 = P2 := by
  obtain ⟨h, e⟩ := add_ne (ns (x := 9) (y := 24) (by norm_num))
    (ns (x := -1) (y := 4) (by norm_num)) (by norm_num)
  simp only [S2, P1, P2, mk]; rw [e]; apply some_eq <;> norm_num

theorem S2_P1T : S2 + P1T = P2T := by
  obtain ⟨h, e⟩ := add_ne (ns (x := 9) (y := 24) (by norm_num))
    (ns (x := 17) (y := 68) (by norm_num)) (by norm_num)
  simp only [S2, P1T, P2T, mk]; rw [e]; apply some_eq <;> norm_num

theorem P1_P2 : P1 + P2 = P12 := by
  obtain ⟨h, e⟩ := add_ne (ns (x := -1) (y := 4) (by norm_num))
    (ns (x := -4) (y := 2) (by norm_num)) (by norm_num)
  simp only [P1, P2, P12, mk]; rw [e]; apply some_eq <;> norm_num

theorem P1_P1 : P1 + P1 = D1 := by
  obtain ⟨h, e⟩ := dbl (ns (x := -1) (y := 4) (by norm_num)) (by norm_num)
  simp only [P1, D1, mk]; rw [e]; apply some_eq <;> norm_num

theorem D1m2_P2 : D1m2 + P2 = D1 := by
  obtain ⟨h, e⟩ := add_ne (ns (x := -4 / 25) (y := -206 / 125) (by norm_num))
    (ns (x := -4) (y := 2) (by norm_num)) (by norm_num)
  simp only [D1m2, P2, D1, mk]; rw [e]; apply some_eq <;> norm_num

theorem P12_T : P12 + T = P12T := by
  obtain ⟨h, e⟩ := add_ne (ns (x := 49 / 9) (y := -224 / 27) (by norm_num))
    (ns (x := 0) (y := 0) (by norm_num)) (by norm_num)
  simp only [P12, T, P12T, mk]; rw [e]; apply some_eq <;> norm_num

end Q17

end TDLean.Millennium.BSD
