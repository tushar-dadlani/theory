import TDLean.Millennium.BSD17Curve
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.Prime

/-!
# `y² = x³ − 17x`: the second descent map through `ℚ(√17)` (classical)

A point `(x₀, y₀)` with `x₀ = r²` is a double exactly when `x₀ − √17` is a square in `ℚ(√17)`
(`Q17.halve`, `Q17.dbl_data`); writing `x₀ − √17 = (c + e√17)²` this is the pair of rational
equations `c² + 17e² = x₀`, `2ce = −1`. The class of `x₀ − √17` modulo squares is `1` or `2`
(`BSD17Step.zclass`, from `Q17.wclass`); here:

* `lin_indep`: `a + b√17 = 0` forces `a = b = 0` (`√17` is irrational);
* `InK`: the elements `a + b√17` of `ℝ`, closed under products and inverses;
* `no_sq17`, `no_sq2`, `no_sq34`: `17, 2, 34` are not rational squares;
* **`third_sq`**: if `x₁ − √17 = 2γ₁²`, `x₂ − √17 = 2γ₂²` (`γᵢ ∈ ℚ(√17)`), then the third point
  `x₃` of the line through `(x₁, y₁)`, `(x₂, y₂)` has `x₃ − √17 = γ₃²` (the line identity at
  `e = √17`: `(x₁ − √17)(x₂ − √17)(x₃ − √17)` is a square);
* `zdata1`, `zdata2`: from `w w' = 17`, `w + w' = 2x₀` (`w = x₀ + y₀/r`, the isogeny coordinate)
  and `w = 2c²` resp. `w = c²`, the explicit `x₀ − √17 = γ²` resp. `2γ²`.
-/

namespace TDLean.Millennium.BSD.Q17

open Real

theorem s17_sq : (√17 : ℝ) ^ 2 = 17 := Real.sq_sqrt (by norm_num)

theorem irr17 : Irrational (√17 : ℝ) := by
  have := Nat.Prime.irrational_sqrt (p := 17) (by norm_num)
  simpa using this

theorem rat_sq_ne {n : ℕ} (h : Irrational (√(n : ℝ))) (c : ℚ) : c ^ 2 ≠ n := by
  intro hc
  apply h
  refine ⟨|c|, ?_⟩
  have : ((c ^ 2 : ℚ) : ℝ) = (n : ℝ) := by exact_mod_cast hc
  push_cast at this
  rw [← this, Real.sqrt_sq_eq_abs]; push_cast; rfl

theorem no_sq17 (c : ℚ) : c ^ 2 ≠ 17 := by
  have := rat_sq_ne (n := 17) (by simpa using irr17) c
  exact_mod_cast this

theorem no_sq2 (c : ℚ) : c ^ 2 ≠ 2 := by
  have := rat_sq_ne (n := 2) (by simpa using irrational_sqrt_two) c
  exact_mod_cast this

theorem no_sq34 (c : ℚ) : c ^ 2 ≠ 34 := by
  have h : Irrational (√((34 : ℕ) : ℝ)) := by
    rw [irrational_sqrt_natCast_iff]
    rintro ⟨r, hr⟩
    have : r ≤ 6 := by nlinarith
    interval_cases r <;> omega
  have := rat_sq_ne h c
  exact_mod_cast this

theorem lin_indep {a b : ℚ} (h : (a : ℝ) + b * √17 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨h, rfl⟩
  · exfalso
    apply irr17
    refine ⟨-a / b, ?_⟩
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linear_combination -h

/-- The elements of `ℚ(√17) ⊂ ℝ`. -/
def InK (z : ℝ) : Prop := ∃ a b : ℚ, z = a + b * √17

theorem InK_rat (a : ℚ) : InK a := ⟨a, 0, by simp⟩

theorem InK_mul {z w : ℝ} (hz : InK z) (hw : InK w) : InK (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  refine ⟨a * c + 17 * b * d, a * d + b * c, ?_⟩
  push_cast
  linear_combination (b * d : ℝ) * s17_sq

theorem InK_add {z w : ℝ} (hz : InK z) (hw : InK w) : InK (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem InK_inv {z : ℝ} (hz : InK z) (h0 : z ≠ 0) : InK z⁻¹ := by
  obtain ⟨a, b, rfl⟩ := hz
  have hN : a ^ 2 - 17 * b ^ 2 ≠ 0 := by
    intro hN
    by_cases hb : b = 0
    · subst hb
      have : a = 0 := by simpa using hN
      subst this; simp at h0
    · apply no_sq17 (a / b)
      field_simp; linear_combination hN
  have hN' : ((a : ℝ) ^ 2 - 17 * (b : ℝ) ^ 2) ≠ 0 := by exact_mod_cast hN
  refine ⟨a / (a ^ 2 - 17 * b ^ 2), -b / (a ^ 2 - 17 * b ^ 2), ?_⟩
  apply inv_eq_of_mul_eq_one_right
  push_cast
  calc _ = ((a : ℝ) ^ 2 - (b : ℝ) ^ 2 * √17 ^ 2) / ((a : ℝ) ^ 2 - 17 * (b : ℝ) ^ 2) := by ring
    _ = 1 := by
      rw [s17_sq, show (a : ℝ) ^ 2 - (b : ℝ) ^ 2 * 17 = (a : ℝ) ^ 2 - 17 * (b : ℝ) ^ 2 by ring]
      exact div_self hN'

/-- **The third point of a line through two points of class `2` has class `1`.** -/
theorem third_sq {x₁ y₁ x₂ y₂ c₁ e₁ c₂ e₂ : ℚ} (h₁ : y₁ ^ 2 = x₁ ^ 3 - 17 * x₁)
    (h₂ : y₂ ^ 2 = x₂ ^ 3 - 17 * x₂) (hx : x₁ ≠ x₂)
    (hc₁ : 2 * (c₁ ^ 2 + 17 * e₁ ^ 2) = x₁) (he₁ : 4 * c₁ * e₁ = -1)
    (hc₂ : 2 * (c₂ ^ 2 + 17 * e₂ ^ 2) = x₂) (he₂ : 4 * c₂ * e₂ = -1) :
    ∃ c e : ℚ, c ^ 2 + 17 * e ^ 2 = ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ ∧ 2 * c * e = -1 := by
  set L : ℚ := (y₁ - y₂) / (x₁ - x₂) with hL
  set s : ℝ := √17
  have hs : s ^ 2 = 17 := s17_sq
  have h₁' : (y₁ : ℝ) ^ 2 = (x₁ : ℝ) ^ 3 - 17 * x₁ := by exact_mod_cast h₁
  have h₂' : (y₂ : ℝ) ^ 2 = (x₂ : ℝ) ^ 3 - 17 * x₂ := by exact_mod_cast h₂
  have hx' : (x₁ : ℝ) ≠ x₂ := by exact_mod_cast hx
  have he : s ^ 3 - 17 * s = 0 := by linear_combination s * hs
  have line := line_id h₁' h₂' hx' he
  have hL' : ((y₁ : ℝ) - y₂) / ((x₁ : ℝ) - x₂) = (L : ℝ) := by rw [hL]; push_cast; rfl
  rw [hL'] at line
  -- `xᵢ − √17 = 2γᵢ²`
  have g₁ : (x₁ : ℝ) - s = 2 * ((c₁ : ℝ) + e₁ * s) ^ 2 := by
    have a : 2 * ((c₁ : ℝ) ^ 2 + 17 * (e₁ : ℝ) ^ 2) = x₁ := by exact_mod_cast hc₁
    have b : 4 * (c₁ : ℝ) * e₁ = -1 := by exact_mod_cast he₁
    linear_combination -a - s * b - 2 * (e₁ : ℝ) ^ 2 * hs
  have g₂ : (x₂ : ℝ) - s = 2 * ((c₂ : ℝ) + e₂ * s) ^ 2 := by
    have a : 2 * ((c₂ : ℝ) ^ 2 + 17 * (e₂ : ℝ) ^ 2) = x₂ := by exact_mod_cast hc₂
    have b : 4 * (c₂ : ℝ) * e₂ = -1 := by exact_mod_cast he₂
    linear_combination -a - s * b - 2 * (e₂ : ℝ) ^ 2 * hs
  have nz : ∀ x : ℚ, (x : ℝ) - s ≠ 0 := by
    intro x h0
    have := (lin_indep (a := x) (b := -1) (by push_cast; linear_combination h0)).2
    norm_num at this
  have γ₁0 : ((c₁ : ℝ) + e₁ * s) ≠ 0 := by
    intro h0; apply nz x₁; rw [g₁, h0]; ring
  have γ₂0 : ((c₂ : ℝ) + e₂ * s) ≠ 0 := by
    intro h0; apply nz x₂; rw [g₂, h0]; ring
  set σ : ℝ := (L : ℝ) * (s - x₁) + y₁ with hσ
  set γ : ℝ := σ * (2 * ((c₁ : ℝ) + e₁ * s) * ((c₂ : ℝ) + e₂ * s))⁻¹ with hγ
  have hD : 2 * ((c₁ : ℝ) + e₁ * s) * ((c₂ : ℝ) + e₂ * s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero γ₁0) γ₂0
  have line' : (2 * ((c₁ : ℝ) + e₁ * s) * ((c₂ : ℝ) + e₂ * s)) ^ 2 *
      (((L ^ 2 - x₁ - x₂ : ℚ) : ℝ) - s) = σ ^ 2 := by
    rw [g₁, g₂] at line; push_cast; linear_combination line
  have hγsq : γ ^ 2 = ((L ^ 2 - x₁ - x₂ : ℚ) : ℝ) - s := by
    rw [hγ, mul_pow, inv_pow, ← line']
    have hD2 : (2 * ((c₁ : ℝ) + e₁ * s) * ((c₂ : ℝ) + e₂ * s)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
    generalize (2 * ((c₁ : ℝ) + e₁ * s) * ((c₂ : ℝ) + e₂ * s)) ^ 2 = D at hD2 ⊢
    field_simp
  have hK : InK γ := by
    apply InK_mul
    · refine ⟨y₁ - L * x₁, L, ?_⟩
      rw [hσ]; push_cast; ring
    · apply InK_inv
      · apply InK_mul
        · apply InK_mul (InK_rat 2)
          exact ⟨c₁, e₁, rfl⟩
        · exact ⟨c₂, e₂, rfl⟩
      · exact mul_ne_zero (mul_ne_zero two_ne_zero γ₁0) γ₂0
  obtain ⟨a, b, hab⟩ := hK
  rw [hab] at hγsq
  have := lin_indep (a := a ^ 2 + 17 * b ^ 2 - (L ^ 2 - x₁ - x₂)) (b := 2 * a * b + 1)
    (by push_cast; push_cast at hγsq; linear_combination hγsq - b ^ 2 * hs)
  refine ⟨a, b, ?_, ?_⟩
  · linear_combination this.1
  · linear_combination this.2

/-! ## The square-class data from the isogeny coordinate `w` -/

theorem zdata1 {x₀ w w' c : ℚ} (hww : w * w' = 17) (hs : w + w' = 2 * x₀) (hw : w = 2 * c ^ 2) :
    ∃ c e : ℚ, c ^ 2 + 17 * e ^ 2 = x₀ ∧ 2 * c * e = -1 := by
  have hc : c ≠ 0 := by rintro rfl; rw [hw] at hww; norm_num at hww
  refine ⟨c, -1 / (2 * c), ?_, ?_⟩
  · have hw' : w' = 17 / (2 * c ^ 2) := by
      rw [eq_div_iff (by positivity), ← hw, mul_comm]; exact hww
    have : x₀ = (w + w') / 2 := by linear_combination -hs / 2
    rw [this, hw, hw']; field_simp
  · field_simp

theorem zdata2 {x₀ w w' c : ℚ} (hww : w * w' = 17) (hs : w + w' = 2 * x₀) (hw : w = c ^ 2) :
    ∃ c e : ℚ, 2 * (c ^ 2 + 17 * e ^ 2) = x₀ ∧ 4 * c * e = -1 := by
  have hc : c ≠ 0 := by rintro rfl; rw [hw] at hww; norm_num at hww
  refine ⟨c / 2, -1 / (2 * c), ?_, ?_⟩
  · have hw' : w' = 17 / c ^ 2 := by
      rw [eq_div_iff (by positivity), ← hw, mul_comm]; exact hww
    have : x₀ = (w + w') / 2 := by linear_combination -hs / 2
    rw [this, hw, hw']; field_simp
  · field_simp; ring

end TDLean.Millennium.BSD.Q17
