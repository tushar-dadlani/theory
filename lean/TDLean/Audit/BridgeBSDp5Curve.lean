import TDLean.Audit.BridgeBSDpRank
import Mathlib.Tactic.FieldSimp

/-!
# `E_p : y² = x³ − p²x`: the group law in coordinates, uniform in `p` (classical)

For mathlib's `Ep p : y² = x³ − p²x` over `ℚ` (`BridgeBSDpRank.Ep`, `p > 0`) and its point group:
the addition and doubling formulas (`add_ne`, `dbl`, `add_x`, `dbl_x`), 2-torsion
(`two_tors_iff`), the line identity `(x₁ − e)(x₂ − e)(x₃ − e) = (ℓ(e − x₁) + y₁)²` at the roots
`e ∈ {0, ±p}` (`line_id`, the Kummer map is a homomorphism), **halving** (`halve`: if `x`,
`x − p`, `x + p` are squares, the point is a double), the 2-torsion points `T₁ = (0, 0)`,
`T₂ = (p, 0)`, `T₃ = (−p, 0)` and the translates by them (`addT1`–`addT3`, Möbius in `x`).

Classical (mathlib's `ℚ` and point group).
-/

set_option linter.unusedSimpArgs false

namespace TDLean.Audit.BridgeBSDp5

open WeierstrassCurve WeierstrassCurve.Affine
open TDLean.Audit.BridgeBSDpRank (Ep Ep_disc)

variable {p : ℕ}

abbrev Pt (p : ℕ) := (Ep p).toAffine.Point

theorem eqn_iff {x y : ℚ} : (Ep p).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x := by
  rw [Affine.equation_iff]; simp only [Ep]
  constructor <;> intro h <;> linear_combination h

theorem Ep_Δ_ne (hp : 0 < p) : (Ep p).Δ ≠ 0 := by
  rw [Ep_disc]
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  positivity

theorem ns (hp : 0 < p) {x y : ℚ} (h : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x) :
    (Ep p).toAffine.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (Ep_Δ_ne hp)).mp (eqn_iff.mpr h)

theorem eqn_of_ns {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x :=
  eqn_iff.mp h.1

theorem some_congr {x y x' y' : ℚ} (h : (Ep p).toAffine.Nonsingular x y) (hx : x = x')
    (hy : y = y') : ∃ h' : (Ep p).toAffine.Nonsingular x' y',
      Point.some x y h = Point.some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩

theorem some_eq {x y x' y' : ℚ} (h : (Ep p).toAffine.Nonsingular x y)
    (h' : (Ep p).toAffine.Nonsingular x' y') (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy; rfl

/-- Generic addition, `x₁ ≠ x₂`. -/
theorem add_ne {x₁ y₁ x₂ y₂ : ℚ} (h₁ : (Ep p).toAffine.Nonsingular x₁ y₁)
    (h₂ : (Ep p).toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ h₃, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
      Point.some (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂)
        (-((y₁ - y₂) / (x₁ - x₂) * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ - x₁) + y₁)) h₃ := by
  rw [Point.add_of_X_ne hx]
  exact some_congr _ (by simp only [addX, slope_of_X_ne hx, Ep]; ring)
    (by simp only [addX, addY, negY, negAddY, slope_of_X_ne hx, Ep]; ring)

/-- Doubling, `y ≠ 0`. -/
theorem dbl {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ h₃, Point.some x y h + Point.some x y h =
      Point.some (((3 * x ^ 2 - (p : ℚ) ^ 2) / (2 * y)) ^ 2 - 2 * x)
        (-((3 * x ^ 2 - (p : ℚ) ^ 2) / (2 * y) *
          (((3 * x ^ 2 - (p : ℚ) ^ 2) / (2 * y)) ^ 2 - 2 * x - x) + y)) h₃ := by
  have hne : y ≠ (Ep p).toAffine.negY x y := by
    simp only [negY, Ep]; intro h'; apply hy; linear_combination h' / 2
  have hs : (Ep p).toAffine.slope x x y y = (3 * x ^ 2 - (p : ℚ) ^ 2) / (2 * y) := by
    rw [slope_of_Y_ne rfl hne]; simp only [negY, Ep]; congr 1 <;> ring
  rw [Point.add_self_of_Y_ne hne]
  exact some_congr _ (by simp only [addX]; rw [hs]; simp only [Ep]; ring)
    (by simp only [addX, addY, negY, negAddY]; rw [hs]; simp only [Ep]; ring)

/-- The `x`-coordinate of a sum, `x₁ ≠ x₂`, without the slope. -/
theorem add_x {x₁ y₁ x₂ y₂ : ℚ} (h₁ : (Ep p).toAffine.Nonsingular x₁ y₁)
    (h₂ : (Ep p).toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ y₃ h₃, Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
      Point.some (((x₁ * x₂ - (p : ℚ) ^ 2) * (x₁ + x₂) - 2 * y₁ * y₂) / (x₁ - x₂) ^ 2) y₃ h₃ := by
  obtain ⟨h₃, e⟩ := add_ne h₁ h₂ hx
  rw [e]
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have e1 := eqn_of_ns h₁
  have e2 := eqn_of_ns h₂
  obtain ⟨h', e'⟩ := some_congr h₃
    (x' := ((x₁ * x₂ - (p : ℚ) ^ 2) * (x₁ + x₂) - 2 * y₁ * y₂) / (x₁ - x₂) ^ 2)
    (by field_simp; linear_combination e1 + e2) rfl
  exact ⟨_, h', e'⟩

/-- The `x`-coordinate of a double, `y ≠ 0`. -/
theorem dbl_x {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ y₃ h₃, Point.some x y h + Point.some x y h =
      Point.some ((x ^ 2 + (p : ℚ) ^ 2) ^ 2 / (4 * y ^ 2)) y₃ h₃ := by
  obtain ⟨h₃, e⟩ := dbl h hy
  rw [e]
  have e1 := eqn_of_ns h
  have k1 : ((3 * x ^ 2 - (p : ℚ) ^ 2) / (2 * y)) ^ 2 - 2 * x =
      ((3 * x ^ 2 - (p : ℚ) ^ 2) ^ 2 - 8 * x * y ^ 2) / (4 * y ^ 2) := by
    field_simp; ring
  have k2 : (3 * x ^ 2 - (p : ℚ) ^ 2) ^ 2 - 8 * x * y ^ 2 = (x ^ 2 + (p : ℚ) ^ 2) ^ 2 := by
    rw [e1]; ring
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := (x ^ 2 + (p : ℚ) ^ 2) ^ 2 / (4 * y ^ 2))
    (by rw [k1, k2]) rfl
  exact ⟨_, h', e'⟩

/-! ## 2-torsion -/

theorem two_tors_iff {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) :
    Point.some x y h + Point.some x y h = 0 ↔ y = 0 := by
  constructor
  · intro h0
    by_contra hy
    obtain ⟨h₃, e⟩ := dbl h hy
    rw [e] at h0; exact Point.some_ne_zero _ h0
  · intro hy
    apply Point.add_self_of_Y_eq
    simp only [negY, Ep, hy]; ring

/-! ## The line identity at the roots `e` -/

theorem line_id {x₁ y₁ x₂ y₂ e : ℚ} (h₁ : y₁ ^ 2 = x₁ ^ 3 - (p : ℚ) ^ 2 * x₁)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 - (p : ℚ) ^ 2 * x₂)
    (hx : x₁ ≠ x₂) (he : e ^ 3 - (p : ℚ) ^ 2 * e = 0) :
    (x₁ - e) * (x₂ - e) * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ - e) =
      ((y₁ - y₂) / (x₁ - x₂) * (e - x₁) + y₁) ^ 2 := by
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hy₂ : y₂ = y₁ - (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) := by field_simp; ring
  generalize (y₁ - y₂) / (x₁ - x₂) = L at hy₂ ⊢
  rw [hy₂] at h₂
  have key : (x₁ - x₂) * ((x₁ - e) * (x₂ - e) * (L ^ 2 - x₁ - x₂ - e) -
      ((L * (e - x₁) + y₁) ^ 2 - (e ^ 3 - (p : ℚ) ^ 2 * e))) = 0 := by
    linear_combination (-(e - x₂)) * h₁ + (e - x₁) * h₂
  have := (mul_eq_zero.mp key).resolve_left hd
  linear_combination this - he

/-- **Kummer**: if `(x₁ − e)(x₂ − e)` is a nonzero square, so is `x(R₁ + R₂) − e`. -/
theorem kummer {x₁ y₁ x₂ y₂ e s : ℚ} (h₁ : (Ep p).toAffine.Nonsingular x₁ y₁)
    (h₂ : (Ep p).toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) (he : e ^ 3 - (p : ℚ) ^ 2 * e = 0)
    (hs : (x₁ - e) * (x₂ - e) = s ^ 2) (hs0 : s ≠ 0) :
    ∃ r, (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) - e = r ^ 2 := by
  have h := line_id (eqn_of_ns h₁) (eqn_of_ns h₂) hx he
  rw [hs] at h
  refine ⟨((y₁ - y₂) / (x₁ - x₂) * (e - x₁) + y₁) / s, ?_⟩
  generalize (y₁ - y₂) / (x₁ - x₂) = L at h ⊢
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hs0)]
  linear_combination h

/-! ## Halving -/

theorem halve (hp : 0 < p) {x₀ y₀ r₁ r₂ r₃ : ℚ} (hQ : (Ep p).toAffine.Nonsingular x₀ y₀)
    (h₁ : r₁ ^ 2 = x₀) (h₂ : r₂ ^ 2 = x₀ - p) (h₃ : r₃ ^ 2 = x₀ + p) (hy : r₁ * r₂ * r₃ = y₀) :
    ∃ x' y' h', Point.some x' y' h' + Point.some x' y' h' = Point.some x₀ y₀ hQ ∧ y' ≠ 0 := by
  have hP : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have E1 : (r₁ + r₂) * (r₂ + r₃) = (r₁ + r₂) * (r₁ + r₃) - p := by linear_combination h₂ - h₁
  have E2 : (r₁ + r₃) * (r₂ + r₃) = (r₁ + r₂) * (r₁ + r₃) + p := by linear_combination h₃ - h₁
  have hyne : (r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃) ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact hP (by linear_combination (r₁ - r₂) * h0 - h₁ + h₂)
      · exact hP (by linear_combination (r₃ - r₁) * h0 + h₁ - h₃)
    · exact hP (by linear_combination ((r₃ - r₂) * h0 + h₂ - h₃) / 2)
  have hc : ((r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃)) ^ 2 =
      ((r₁ + r₂) * (r₁ + r₃)) ^ 3 - (p : ℚ) ^ 2 * ((r₁ + r₂) * (r₁ + r₃)) := by
    linear_combination ((r₁ + r₂) * (r₁ + r₃) * ((r₁ + r₃) * (r₂ + r₃))) * E1 +
      ((r₁ + r₂) * (r₁ + r₃) * ((r₁ + r₂) * (r₁ + r₃) - p)) * E2
  have h' := ns hp hc
  refine ⟨_, _, h', ?_, hyne⟩
  obtain ⟨h₄, e⟩ := dbl h' hyne
  rw [e]
  have hL : (3 * ((r₁ + r₂) * (r₁ + r₃)) ^ 2 - (p : ℚ) ^ 2) /
      (2 * ((r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃))) = r₁ + r₂ + r₃ := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hyne)]
    linear_combination (-((r₁ + r₂) * (r₁ + r₃)) - (r₁ + r₃) * (r₂ + r₃)) * E1 +
      (-(2 * ((r₁ + r₂) * (r₁ + r₃))) + p) * E2
  apply some_eq
  · rw [hL]; linear_combination h₂ + h₃ - h₁
  · rw [hL, ← hy]; linear_combination (-(r₁ + r₂ + r₃)) * (h₂ + h₃ - 2 * h₁)

/-! ## The 2-torsion points -/

/-- `T₁ = (0, 0)`, `T₂ = (p, 0)`, `T₃ = (−p, 0)` (`T 0 = 0`). -/
noncomputable def T (hp : 0 < p) : ℕ → Pt p
  | 1 => Point.some 0 0 (ns hp (by ring))
  | 2 => Point.some (p : ℚ) 0 (ns hp (by ring))
  | 3 => Point.some (-(p : ℚ)) 0 (ns hp (by ring))
  | _ => 0

theorem tors_of_y0 {x : ℚ} (h : (Ep p).toAffine.Nonsingular x 0) :
    Point.some x 0 h + Point.some x 0 h = 0 :=
  (two_tors_iff h).mpr rfl

theorem T_tors (hp : 0 < p) (k : ℕ) : T hp k + T hp k = 0 := by
  match k with
  | 0 => exact add_zero 0
  | 1 => exact tors_of_y0 _
  | 2 => exact tors_of_y0 _
  | 3 => exact tors_of_y0 _
  | k + 4 => exact add_zero 0

/-- Every 2-torsion affine point is some `Tₖ`. -/
theorem y0_T (hp : 0 < p) {x : ℚ} (h : (Ep p).toAffine.Nonsingular x 0) :
    ∃ k, k < 4 ∧ Point.some x 0 h = T hp k := by
  have e := eqn_of_ns h
  have : x * (x - p) * (x + p) = 0 := by linear_combination -e
  rcases mul_eq_zero.mp this with h0 | h0
  · rcases mul_eq_zero.mp h0 with h0 | h0
    · exact ⟨1, by decide, some_eq _ _ h0 rfl⟩
    · exact ⟨2, by decide, some_eq _ _ (by linear_combination h0) rfl⟩
  · exact ⟨3, by decide, some_eq _ _ (by linear_combination h0) rfl⟩

/-! ## Translation by 2-torsion -/

theorem addT1 (hp : 0 < p) {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ y' h', Point.some x y h + T hp 1 = Point.some (-(p : ℚ) ^ 2 / x) y' h' := by
  obtain ⟨y₃, h₃, e⟩ := add_x h (ns hp (x := 0) (y := 0) (by ring)) hx
  simp only [T]; rw [e]
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := -(p : ℚ) ^ 2 / x) (by simp only [sub_zero, add_zero, mul_zero, sub_neg_eq_add, mul_neg]; field_simp; try ring) rfl
  exact ⟨_, h', e'⟩

theorem addT2 (hp : 0 < p) {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) (hx : x ≠ p) :
    ∃ y' h', Point.some x y h + T hp 2 = Point.some (p * (x + p) / (x - p)) y' h' := by
  obtain ⟨y₃, h₃, e⟩ := add_x h (ns hp (x := (p : ℚ)) (y := 0) (by ring)) hx
  have hx' : x - p ≠ 0 := sub_ne_zero.mpr hx
  simp only [T]; rw [e]
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := p * (x + p) / (x - p)) (by simp only [sub_zero, add_zero, mul_zero, sub_neg_eq_add, mul_neg]; field_simp; try ring) rfl
  exact ⟨_, h', e'⟩

theorem addT3 (hp : 0 < p) {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) (hx : x ≠ -p) :
    ∃ y' h', Point.some x y h + T hp 3 = Point.some (-p * (x - p) / (x + p)) y' h' := by
  obtain ⟨y₃, h₃, e⟩ := add_x h (ns hp (x := -(p : ℚ)) (y := 0) (by ring)) hx
  have hx' : x + p ≠ 0 := by intro h0; apply hx; linear_combination h0
  simp only [T]; rw [e]
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := -p * (x - p) / (x + p)) (by simp only [sub_zero, add_zero, mul_zero, sub_neg_eq_add, mul_neg]; field_simp; try ring) rfl
  exact ⟨_, h', e'⟩

end TDLean.Audit.BridgeBSDp5
