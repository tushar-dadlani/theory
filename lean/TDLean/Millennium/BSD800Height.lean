import TDLean.Millennium.BSD800Curve
import TDLean.Millennium.BSD800Arith

/-!
# `y² = x³ − 25x`: naive heights (classical)

`ht x = max(|num x|, den x)`. For a rational point `R = (x, y)` with `H = ht x`:

* **`ht_add_le`**: adding a fixed point `S = (α/δ², β/δ³)` (with `x ≠ x_S`) gives
  `ht x(R + S) ≤ K H²` for any `K ≥ (|α| + 25δ²)(δ² + |α|) + 10|β|δ, (δ² + |α|)²`;
* **`ht_dbl_ge`**: if `5 ∤ num x` and `y ≠ 0`, then `H⁴ ≤ 4 ht x(2R)`, and `5 ∤ num x(2R)`.
-/

namespace TDLean.Millennium.BSD.E8

open WeierstrassCurve WeierstrassCurve.Affine

def ht (x : ℚ) : ℕ := max x.num.natAbs x.den

theorem ht_cast (x : ℚ) : (ht x : ℤ) = max |x.num| (x.den : ℤ) := by
  simp only [ht, Nat.cast_max, Int.natCast_natAbs]

theorem x_eq (x : ℚ) : x = (x.num : ℚ) / ((x.den : ℤ) : ℚ) := by
  push_cast; exact (Rat.num_div_den x).symm

theorem ht_le_of {N D : ℤ} (hD : 0 < D) {B : ℤ} (hN : |N| ≤ B) (hDB : D ≤ B) :
    (ht ((N : ℚ) / D) : ℤ) ≤ B := by
  rw [ht_cast]
  obtain ⟨h1, h2⟩ := num_den_le (N := N) hD
  exact max_le (h1.trans hN) (h2.trans hDB)

/-- **Height of `R + S`** for a fixed `S = (α/δ², β/δ³)`. -/
theorem ht_add_le {x y xs ys : ℚ} (h : y ^ 2 = x ^ 3 - 25 * x) (hx : x ≠ xs) {α δ β K : ℤ}
    (hδ : 0 < δ) (hxs : xs = α / δ ^ 2) (hys : ys = β / δ ^ 3)
    (hK1 : (|α| + 25 * δ ^ 2) * (δ ^ 2 + |α|) + 10 * |β| * δ ≤ K) (hK2 : (δ ^ 2 + |α|) ^ 2 ≤ K) :
    (ht (((x * xs - 25) * (x + xs) - 2 * y * ys) / (x - xs) ^ 2) : ℤ) ≤ K * (ht x : ℤ) ^ 2 := by
  obtain ⟨c, hc1, hc2⟩ := int_coords h
  have hxpq := x_eq x
  set p := x.num
  set q : ℤ := (x.den : ℤ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast x.den_pos
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hδ0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hy : y = c / q ^ 2 := by rw [hc1, hqdef]; push_cast; field_simp
  set N := (p * α - 25 * q * δ ^ 2) * (p * δ ^ 2 + α * q) - 2 * c * β * δ with hN
  set E := p * δ ^ 2 - α * q with hE
  have hE0 : E ≠ 0 := by
    intro h0; apply hx
    rw [hxpq, hxs, div_eq_div_iff hq0 (pow_ne_zero 2 hδ0)]
    have : ((p * δ ^ 2 : ℤ) : ℚ) = ((α * q : ℤ) : ℚ) := by rw [sub_eq_zero.mp h0]
    push_cast at this; linear_combination this
  have hD : 0 < E ^ 2 := by positivity
  have hxE : (x - xs) * (q * δ ^ 2) = E := by
    rw [hxpq, hxs, hE]; push_cast; field_simp
  have heq : ((x * xs - 25) * (x + xs) - 2 * y * ys) / (x - xs) ^ 2 = (N : ℚ) / ((E ^ 2 : ℤ) : ℚ) := by
    have hxs0 : x - xs ≠ 0 := sub_ne_zero.mpr hx
    rw [div_eq_div_iff (pow_ne_zero 2 hxs0) (by exact_mod_cast pow_ne_zero 2 hE0)]
    have hxq : (p : ℚ) = x * q := by rw [hxpq]; field_simp
    push_cast; rw [← hxE, hN]; push_cast; rw [hxq, hys, hy, hxs]; field_simp
  rw [heq]
  -- the bounds
  set H := max |p| q with hH
  have hpH : |p| ≤ H := le_max_left _ _
  have hqH : q ≤ H := le_max_right _ _
  have hH0 : 0 ≤ H := (abs_nonneg p).trans hpH
  have hcb : |c| ≤ 5 * H ^ 2 := c_bound hq hc2
  have e1 : |p * α - 25 * q * δ ^ 2| ≤ (|α| + 25 * δ ^ 2) * H := by
    calc |p * α - 25 * q * δ ^ 2| ≤ |p * α| + |25 * q * δ ^ 2| := abs_sub _ _
      _ = |p| * |α| + 25 * q * δ ^ 2 := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 25 * q * δ ^ 2)]
      _ ≤ H * |α| + 25 * H * δ ^ 2 := by
          have := pow_nonneg hδ.le 2
          nlinarith [abs_nonneg α]
      _ = (|α| + 25 * δ ^ 2) * H := by ring
  have e2 : |p * δ ^ 2 + α * q| ≤ (δ ^ 2 + |α|) * H := by
    calc |p * δ ^ 2 + α * q| ≤ |p * δ ^ 2| + |α * q| := abs_add_le _ _
      _ = |p| * δ ^ 2 + |α| * q := by
          rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg (pow_nonneg hδ.le 2)]
      _ ≤ H * δ ^ 2 + |α| * H := by
          have := pow_nonneg hδ.le 2
          nlinarith [abs_nonneg α]
      _ = (δ ^ 2 + |α|) * H := by ring
  have e3 : |2 * c * β * δ| ≤ 10 * |β| * δ * H ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hδ]
    calc |2| * |c| * |β| * δ = |c| * (2 * |β| * δ) := by norm_num; ring
      _ ≤ 5 * H ^ 2 * (2 * |β| * δ) := mul_le_mul_of_nonneg_right hcb (by positivity)
      _ = 10 * |β| * δ * H ^ 2 := by ring
  have hNb : |N| ≤ K * H ^ 2 := by
    calc |N| ≤ |p * α - 25 * q * δ ^ 2| * |p * δ ^ 2 + α * q| + |2 * c * β * δ| := by
          rw [hN, ← abs_mul]; exact abs_sub _ _
      _ ≤ (|α| + 25 * δ ^ 2) * H * ((δ ^ 2 + |α|) * H) + 10 * |β| * δ * H ^ 2 := by
          gcongr
      _ = ((|α| + 25 * δ ^ 2) * (δ ^ 2 + |α|) + 10 * |β| * δ) * H ^ 2 := by ring
      _ ≤ K * H ^ 2 := by gcongr
  have hDb : E ^ 2 ≤ K * H ^ 2 := by
    have : |E| ≤ (δ ^ 2 + |α|) * H := by
      calc |E| ≤ |p * δ ^ 2| + |α * q| := by rw [hE]; exact abs_sub _ _
        _ = |p| * δ ^ 2 + |α| * q := by
            rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg (pow_nonneg hδ.le 2)]
        _ ≤ H * δ ^ 2 + |α| * H := by
            have := pow_nonneg hδ.le 2
            nlinarith [abs_nonneg α]
        _ = (δ ^ 2 + |α|) * H := by ring
    calc E ^ 2 = |E| ^ 2 := (sq_abs E).symm
      _ ≤ ((δ ^ 2 + |α|) * H) ^ 2 := by gcongr
      _ = (δ ^ 2 + |α|) ^ 2 * H ^ 2 := by ring
      _ ≤ K * H ^ 2 := by gcongr
  have := ht_le_of hD hNb hDb
  rw [ht_cast x]; exact this

/-- **Height of `2R`**, `5 ∤ num x`. -/
theorem ht_dbl_ge {x : ℚ} (hx3 : x ^ 3 - 25 * x ≠ 0) (h5 : ¬ (5 : ℤ) ∣ x.num) :
    (ht x : ℤ) ^ 4 ≤ 4 * (ht ((x ^ 2 + 25) ^ 2 / (4 * (x ^ 3 - 25 * x))) : ℤ) ∧
      ¬ (5 : ℤ) ∣ ((x ^ 2 + 25) ^ 2 / (4 * (x ^ 3 - 25 * x))).num := by
  have hxpq := x_eq x
  set p := x.num
  set q : ℤ := (x.den : ℤ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast x.den_pos
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hp : p ≠ 0 := by
    intro h0; apply hx3; rw [hxpq, h0]; simp
  have hM : p ^ 2 - 25 * q ^ 2 ≠ 0 := by
    intro h0; apply hx3
    have : ((p ^ 2 - 25 * q ^ 2 : ℤ) : ℚ) = 0 := by rw [h0]; simp
    push_cast at this
    rw [hxpq]; field_simp; linear_combination (p : ℚ) * this
  have heq : (x ^ 2 + 25) ^ 2 / (4 * (x ^ 3 - 25 * x)) =
      (((p ^ 2 + 25 * q ^ 2) ^ 2 : ℤ) : ℚ) / ((4 * p * q * (p ^ 2 - 25 * q ^ 2) : ℤ) : ℚ) := by
    have hD : ((4 * p * q * (p ^ 2 - 25 * q ^ 2) : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) hq.ne') hM
    rw [div_eq_div_iff (by simpa using hx3) hD, hxpq]
    push_cast; field_simp
  obtain ⟨h1, h2⟩ := dbl_num hq (num_den_cop x) h5 hp hM
  rw [← heq] at h1 h2
  refine ⟨?_, h2⟩
  have hnum : |((x ^ 2 + 25) ^ 2 / (4 * (x ^ 3 - 25 * x))).num| ≤
      (ht ((x ^ 2 + 25) ^ 2 / (4 * (x ^ 3 - 25 * x))) : ℤ) := by
    rw [ht_cast]; exact le_max_left _ _
  have hH : (ht x : ℤ) ^ 2 ≤ p ^ 2 + 25 * q ^ 2 := by
    rw [ht_cast]
    rcases le_total |p| q with hpq | hpq
    · rw [max_eq_right hpq]; nlinarith [sq_nonneg p]
    · rw [max_eq_left hpq, sq_abs]; nlinarith [sq_nonneg q]
  have h0 : (0 : ℤ) ≤ (ht x : ℤ) ^ 2 := by positivity
  calc (ht x : ℤ) ^ 4 = ((ht x : ℤ) ^ 2) ^ 2 := by ring
    _ ≤ (p ^ 2 + 25 * q ^ 2) ^ 2 := pow_le_pow_left₀ h0 hH 2
    _ ≤ _ := h1.trans (by linarith)

end TDLean.Millennium.BSD.E8
