import TDLean.Millennium.BSD17Height
import TDLean.Millennium.BSD17Quad
import TDLean.Millennium.BSD17Descent

/-!
# `y² = x³ − 17x`: the descent step (classical)

`Good R :⇔ ∃ a b, 2R = aP₁ + bP₂` for `P₁ = (−1, 4)`, `P₂ = (−4, 2)`; `Good` is closed under
sums and negatives (`good_add`, `good_neg`), so `Good (R + S)` and `Good S` give `Good R`.

* `good_small`: every point of height `≤ 184` is good (the kernel enumeration
  `CF17.small_pos`, `CF17.small_neg`);
* `to_square` (first descent map, `x mod ℚ*²` in `{±1, ±17}`): some `R + S₁`,
  `S₁ ∈ {0, T, P₁, P₁ + T}`, has `x = r²` (by `x ↦ −17/x` and the line identity at `e = 0`);
* `zclass` (second descent map, `w = x + y/r mod ℚ*²` in `{1, 2, 17, 34}`): if `x₀ = r²`, then
  `x₀ − √17` is `γ²` or `2γ²` for some `γ ∈ ℚ(√17)`;
* `tstar`: one of the halves `R'`, `R' + T` of `2R'` has `17 ∤ num x`;
* **`good_step`**: if `ht x(R) ≥ 185` and all points of smaller height are good, so is `R`.
  With `R + S₁ = R₀`, `x(R₀) = r²`: either `x₀ − √17 = γ²` and `R₀ = 2R'` (`halve`), or
  `x₀ − √17 = 2γ²` and then `R₀ + S₂ = 2R'` (`S₂ = P₂ − P₁ = (9, 24)` has `9 − √17 = 2γ₂²`; the
  line identity at `√17`, `third_sq`). With `S ∈ {S₁, S₁ + S₂}`, `R + S = 2R''`,
  `17 ∤ num x(R'')`, and `ht(R'')⁴ ≤ 4 ht(R + S) ≤ 4 · 8500 ht(R)² < ht(R)⁴`.
-/

set_option linter.unusedSimpArgs false

namespace TDLean.Millennium.BSD.Q17

open WeierstrassCurve WeierstrassCurve.Affine

/-- `2R ∈ ℤP₁ + ℤP₂`. -/
def Good (R : Pt) : Prop := ∃ a b : ℤ, R + R = a • P1 + b • P2

theorem good_zero : Good 0 := ⟨0, 0, by simp⟩

theorem good_of_tors {R : Pt} (h : R + R = 0) : Good R := ⟨0, 0, by simp [h]⟩

theorem good_add {A B : Pt} (hA : Good A) (hB : Good B) : Good (A + B) := by
  obtain ⟨a, b, h⟩ := hA
  obtain ⟨a', b', h'⟩ := hB
  refine ⟨a + a', b + b', ?_⟩
  rw [add_add_add_comm, h, h', add_zsmul, add_zsmul]; abel

theorem good_neg {A : Pt} (hA : Good A) : Good (-A) := by
  obtain ⟨a, b, h⟩ := hA
  refine ⟨-a, -b, ?_⟩
  rw [← neg_add, h, neg_zsmul, neg_zsmul]; abel

theorem good_of_add {R S : Pt} (h : Good (R + S)) (hS : Good S) : Good R := by
  have := good_add h (good_neg hS)
  rwa [add_neg_cancel_right] at this

theorem add_tors_twice {R T' : Pt} (hT : T' + T' = 0) : (R + T') + (R + T') = R + R := by
  rw [add_add_add_comm, hT, add_zero]

theorem good_P1 : Good P1 := ⟨2, 0, by rw [two_zsmul]; simp⟩
theorem good_P2 : Good P2 := ⟨0, 2, by rw [two_zsmul]; simp⟩
theorem good_T : Good T := good_of_tors T_T
theorem good_P1T : Good P1T := by rw [← P1_T]; exact good_add good_P1 good_T
theorem good_P2T : Good P2T := by rw [← P2_T]; exact good_add good_P2 good_T
theorem good_S2 : Good S2 := good_of_add (by rw [S2_P1]; exact good_P2) good_P1
theorem good_S2T : Good S2T := by rw [← S2_T]; exact good_add good_S2 good_T
theorem good_P12 : Good P12 := by rw [← P1_P2]; exact good_add good_P1 good_P2
theorem good_P12T : Good P12T := by rw [← P12_T]; exact good_add good_P12 good_T
theorem good_D1 : Good D1 := by rw [← P1_P1]; exact good_add good_P1 good_P1
theorem good_D1m2 : Good D1m2 := good_of_add (by rw [D1m2_P2]; exact good_D1) good_P2

theorem neg_some' {x y : ℚ} (h : E17.toAffine.Nonsingular x y) :
    ∃ h', -(Point.some x y h) = Point.some x (-y) h' := by
  rw [Point.neg_some]
  exact some_congr _ rfl (by simp [negY, E17])

/-- A point is determined by `x` up to sign. -/
theorem pm_of_x {x y x₀ y₀ : ℚ} (h : E17.toAffine.Nonsingular x y) (h₀ : y₀ ^ 2 = x₀ ^ 3 - 17 * x₀)
    (hx : x = x₀) : Point.some x y h = mk x₀ y₀ h₀ ∨ Point.some x y h = -(mk x₀ y₀ h₀) := by
  have e := eqn_of_ns h
  have : y ^ 2 = y₀ ^ 2 := by rw [e, h₀, hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with hy | hy
  · exact Or.inl (some_eq _ _ hx hy)
  · right
    obtain ⟨h', e'⟩ := neg_some' (ns h₀)
    simp only [mk]; rw [e']; exact some_eq _ _ hx hy

theorem good_of_x {x y x₀ y₀ : ℚ} (h : E17.toAffine.Nonsingular x y)
    (h₀ : y₀ ^ 2 = x₀ ^ 3 - 17 * x₀) (hG : Good (mk x₀ y₀ h₀)) (hx : x = x₀) :
    Good (Point.some x y h) := by
  rcases pm_of_x h h₀ hx with e | e <;> rw [e]
  · exact hG
  · exact good_neg hG

theorem y_ne_of_dbl {x y x' y' : ℚ} (h : E17.toAffine.Nonsingular x y) (hy : y ≠ 0)
    (h' : E17.toAffine.Nonsingular x' y')
    (e : Point.some x y h + Point.some x y h = Point.some x' y' h' + Point.some x' y' h') : y' ≠ 0 := by
  intro h0
  subst h0
  rw [tors_of_y0] at e
  exact hy ((two_tors_iff h).mp e)

theorem x_ne_of_y {x y : ℚ} (h : y ^ 2 = x ^ 3 - 17 * x) (hy : y ≠ 0) (c : ℚ)
    (hc : c ^ 3 - 17 * c = 0) : x ≠ c := by
  rintro rfl; rw [hc] at h; exact hy (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h)

theorem not17_q {p q : ℤ} (hpq : IsCoprime p q) (hp : (17 : ℤ) ∣ p) : ¬ (17 : ℤ) ∣ q := by
  intro hq
  obtain ⟨a, b, hab⟩ := hpq
  have : (17 : ℤ) ∣ a * p + b * q := dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hq _)
  rw [hab] at this; norm_num at this

/-- **`T*`**: one of the two halves `R`, `R + T` of `2R` has `17 ∤ num x`. -/
theorem tstar {x y : ℚ} (h : E17.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x'' y'' h'', Point.some x y h + Point.some x y h =
      Point.some x'' y'' h'' + Point.some x'' y'' h'' ∧ y'' ≠ 0 ∧ ¬ (17 : ℤ) ∣ x''.num := by
  have e := eqn_of_ns h
  have hxpq := x_eq x
  set p := x.num
  set q : ℤ := (x.den : ℤ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast x.den_pos
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hcop : IsCoprime p q := num_den_cop x
  by_cases h17 : (17 : ℤ) ∣ p
  swap
  · exact ⟨x, y, h, rfl, hy, h17⟩
  have h17q := not17_q hcop h17
  obtain ⟨p1, hp1⟩ := h17
  have hx0 : x ≠ 0 := x_ne_of_y e hy 0 (by norm_num)
  have hp10 : p1 ≠ 0 := by intro h0; apply hx0; rw [hxpq, hp1, h0]; simp
  have hp10' : (p1 : ℚ) ≠ 0 := by exact_mod_cast hp10
  obtain ⟨y', h', e'⟩ := addT h hx0
  have e2 : Point.some x y h + Point.some x y h =
      Point.some (-17 / x) y' h' + Point.some (-17 / x) y' h' := by
    rw [← e', add_tors_twice T_T]
  refine ⟨_, _, h', e2, y_ne_of_dbl h hy h' e2, ?_⟩
  have : -17 / x = ((-q : ℤ) : ℚ) / ((p1 : ℤ) : ℚ) := by
    rw [hxpq, hp1]; push_cast; field_simp
  rw [this]
  exact fun h5 => h17q (by have := h5.trans (num_dvd_of hp10); simpa using this)

/-- **Points of height `≤ 184` are good** (kernel enumeration). -/
theorem good_small {x y : ℚ} (h : E17.toAffine.Nonsingular x y) (hH : ht x ≤ 184) :
    Good (Point.some x y h) := by
  by_cases hy : y = 0
  · exact good_of_tors ((two_tors_iff h).mpr hy)
  have e := eqn_of_ns h
  obtain ⟨c, -, hc⟩ := int_coords e
  have hxpq := x_eq x
  have hHc := ht_cast x
  set p := x.num
  set q : ℤ := (x.den : ℤ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast x.den_pos
  have hcop : IsCoprime p q := num_den_cop x
  obtain ⟨d0, hd0⟩ := q_sq hq hcop hc
  set dn := d0.natAbs with hdn
  have hqd : q = (dn : ℤ) ^ 2 := by rw [hd0, hdn, Int.natCast_natAbs, sq_abs]
  have hH' : (ht x : ℤ) ≤ 184 := by exact_mod_cast hH
  have hp184 : |p| ≤ 184 := (le_max_left _ _).trans (hHc ▸ hH')
  have hq184 : q ≤ 184 := (le_max_right _ _).trans (hHc ▸ hH')
  have hdn1 : 1 ≤ dn := by
    rcases Nat.eq_zero_or_pos dn with h0 | h0
    · rw [h0] at hqd; simp at hqd; omega
    · exact h0
  have hdn13 : dn ≤ 13 := by
    by_contra hc'; push_neg at hc'
    have : (14 : ℤ) ≤ dn := by exact_mod_cast hc'
    nlinarith
  have hc2 : c ^ 2 = (dn : ℤ) ^ 2 * (p * (p ^ 2 - 17 * (dn : ℤ) ^ 4)) := by rw [hc, hqd]; ring
  obtain ⟨k, hk⟩ : (dn : ℤ) ∣ c :=
    (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_, hc2⟩
  have hk2 : k ^ 2 = p * (p ^ 2 - 17 * (dn : ℤ) ^ 4) := by
    have hd0' : ((dn : ℤ)) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hd0'
    rw [← hc2, hk]; ring
  have hgcd : Nat.gcd p.natAbs dn = 1 := by
    have h1 : IsCoprime p ((dn : ℤ) * dn) := by rw [← sq, ← hqd]; exact hcop
    have := Int.isCoprime_iff_gcd_eq_one.mp h1.of_mul_right_left
    rwa [Int.gcd_eq_natAbs, Int.natAbs_natCast] at this
  have hxpd : x = (p : ℚ) / ((dn : ℚ) ^ 2) := by
    rw [hxpq, hqd]; push_cast; ring
  have ha184 : p.natAbs ≤ 184 := by
    have : (p.natAbs : ℤ) ≤ 184 := by rw [Int.natCast_natAbs]; exact hp184
    exact_mod_cast this
  rcases lt_trichotomy p 0 with hneg | hz | hpos
  · have ha : (p.natAbs : ℤ) = -p := Int.ofNat_natAbs_of_nonpos hneg.le
    have hle : p.natAbs * p.natAbs ≤ 17 * dn ^ 4 := by
      have : (p.natAbs : ℤ) * p.natAbs ≤ 17 * (dn : ℤ) ^ 4 := by
        rw [ha]; nlinarith [sq_nonneg k]
      exact_mod_cast this
    have hkN : p.natAbs * (17 * dn ^ 4 - p.natAbs * p.natAbs) = k.natAbs * k.natAbs := by
      zify [hle]; rw [abs_of_neg hneg, abs_mul_abs_self]; linear_combination (-1 : ℤ) * hk2
    have hg := CF17.small_neg ha184 hdn1 hdn13 hgcd hle hkN
    simp only [CF17.goodN, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
    have hp : p = -(p.natAbs : ℤ) := by rw [ha]; ring
    rcases hg with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · omega
    · exact good_of_x h _ good_P2 (by rw [hxpd, hp, h1, h2]; norm_num)
    · exact good_of_x h _ good_P1 (by rw [hxpd, hp, h1, h2]; norm_num)
    · exact good_of_x h _ good_S2T (by rw [hxpd, hp, h1, h2]; norm_num)
    · exact good_of_x h _ good_D1m2 (by rw [hxpd, hp, h1, h2]; norm_num)
    · exact good_of_x h _ good_P12T (by rw [hxpd, hp, h1, h2]; norm_num)
  · exfalso; apply x_ne_of_y e hy 0 (by norm_num); rw [hxpd, hz]; simp
  · have ha : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg hpos.le
    have hle : 17 * dn ^ 4 ≤ p.natAbs * p.natAbs := by
      have : 17 * (dn : ℤ) ^ 4 ≤ (p.natAbs : ℤ) * p.natAbs := by
        rw [ha]; nlinarith [sq_nonneg k]
      exact_mod_cast this
    have hkN : p.natAbs * (p.natAbs * p.natAbs - 17 * dn ^ 4) = k.natAbs * k.natAbs := by
      zify [hle]; rw [abs_of_pos hpos, abs_mul_abs_self]; linear_combination (-1 : ℤ) * hk2
    have hg := CF17.small_pos ha184 hdn1 hdn13 hgcd hle hkN
    simp only [CF17.goodP, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
    have hp : p = (p.natAbs : ℤ) := ha.symm
    rcases hg with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · omega
    · exact good_of_x h _ good_S2 (by rw [hxpd, hp, h1, h2]; norm_num)
    · exact good_of_x h _ good_P1T (by rw [hxpd, hp, h1, h2]; norm_num)
    · exact good_of_x h _ good_P2T (by rw [hxpd, hp, h1, h2]; norm_num)
    · exact good_of_x h _ good_P12 (by rw [hxpd, hp, h1, h2]; norm_num)
    · exact good_of_x h _ good_D1 (by rw [hxpd, hp, h1, h2]; norm_num)

/-! ## The first descent map: reaching a square `x` -/

theorem to_square {x y : ℚ} (h : E17.toAffine.Nonsingular x y) (hy : y ≠ 0) (hx1 : x ≠ -1)
    (hx17 : x ≠ 17) :
    ∃ (S : Pt) (x₀ y₀ : ℚ) (h₀ : E17.toAffine.Nonsingular x₀ y₀) (r : ℚ),
      (S = 0 ∨ S = T ∨ S = P1 ∨ S = P1T) ∧ Point.some x y h + S = Point.some x₀ y₀ h₀ ∧
      x₀ = r ^ 2 := by
  have e := eqn_of_ns h
  obtain ⟨c, -, hc⟩ := int_coords e
  have hxpq := x_eq x
  set p := x.num
  set q : ℤ := (x.den : ℤ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast x.den_pos
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hx0 : x ≠ 0 := x_ne_of_y e hy 0 (by norm_num)
  have hp : p ≠ 0 := by intro h0; apply hx0; rw [hxpq, h0]; simp
  have hxw : x * (q : ℚ) ^ 2 = ((p * q : ℤ) : ℚ) := by rw [hxpq]; push_cast; field_simp
  obtain ⟨n, hn | hn | hn | hn⟩ := uclass hq (num_den_cop x) hc hp
  · refine ⟨0, x, y, h, n / q, Or.inl rfl, add_zero _, ?_⟩
    rw [hn] at hxw; push_cast at hxw
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hq0)]; exact hxw
  · -- `x = −n²/q²`: add `P₁`
    rw [hn] at hxw; push_cast at hxw
    have hn0 : (n : ℚ) ≠ 0 := by
      intro h0; apply hx0; rw [h0] at hxw
      have : x * (q : ℚ) ^ 2 = 0 := by rw [hxw]; ring
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h') hq0
    have hP : (4 : ℚ) ^ 2 = (-1) ^ 3 - 17 * (-1) := by norm_num
    obtain ⟨h₃, e₃⟩ := add_ne h (ns hP) hx1
    have l0 := line_id e hP hx1 (e := 0) (by norm_num)
    generalize (y - 4) / (x - -1) = L at h₃ e₃ l0
    refine ⟨P1, _, _, h₃, (L * (0 - x) + y) * q / n, Or.inr (Or.inr (Or.inl rfl)),
      by simp only [P1, mk]; rw [e₃], ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hn0)]
    simp only [sub_zero] at l0
    linear_combination (q : ℚ) ^ 2 * l0 + (L ^ 2 - x - -1) * hxw
  · -- `x = 17n²/q²`: add `P₁ + T = (17, 68)`
    rw [hn] at hxw; push_cast at hxw
    have hn0 : (n : ℚ) ≠ 0 := by
      intro h0; apply hx0; rw [h0] at hxw
      have : x * (q : ℚ) ^ 2 = 0 := by rw [hxw]; ring
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h') hq0
    have hP : (68 : ℚ) ^ 2 = 17 ^ 3 - 17 * 17 := by norm_num
    obtain ⟨h₃, e₃⟩ := add_ne h (ns hP) hx17
    have l0 := line_id e hP hx17 (e := 0) (by norm_num)
    generalize (y - 68) / (x - 17) = L at h₃ e₃ l0
    refine ⟨P1T, _, _, h₃, (L * (0 - x) + y) * q / (17 * n), Or.inr (Or.inr (Or.inr rfl)),
      by simp only [P1T, mk]; rw [e₃], ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) hn0))]
    simp only [sub_zero] at l0
    linear_combination (q : ℚ) ^ 2 * l0 - 17 * (L ^ 2 - x - 17) * hxw
  · -- `x = −17n²/q²`: add `T`
    rw [hn] at hxw; push_cast at hxw
    have hn0 : (n : ℚ) ≠ 0 := by
      intro h0; apply hx0; rw [h0] at hxw
      have : x * (q : ℚ) ^ 2 = 0 := by rw [hxw]; ring
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h') hq0
    obtain ⟨y', h', e'⟩ := addT h hx0
    refine ⟨T, _, _, h', q / n, Or.inr (Or.inl rfl), e', ?_⟩
    rw [div_pow, div_eq_div_iff hx0 (pow_ne_zero 2 hn0)]
    linear_combination -hxw

/-! ## The second descent map -/

/-- **`x₀ − √17` is `γ²` or `2γ²`** (`γ ∈ ℚ(√17)`) when `x₀ = r²`. -/
theorem zclass {x₀ y₀ r : ℚ} (e₀ : y₀ ^ 2 = x₀ ^ 3 - 17 * x₀) (hr : x₀ = r ^ 2) (hr0 : r ≠ 0) :
    (∃ c e : ℚ, c ^ 2 + 17 * e ^ 2 = x₀ ∧ 2 * c * e = -1) ∨
      (∃ c e : ℚ, 2 * (c ^ 2 + 17 * e ^ 2) = x₀ ∧ 4 * c * e = -1) := by
  have hrmd := x_eq r
  set m := r.num
  set d : ℤ := (r.den : ℤ) with hddef
  have hd : 0 < d := by rw [hddef]; exact_mod_cast r.den_pos
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm0 : (m : ℚ) ≠ 0 := by intro h0; apply hr0; rw [hrmd, h0]; simp
  have hk : (y₀ * (d : ℚ) ^ 3 / m) ^ 2 = ((m ^ 4 - 17 * d ^ 4 : ℤ) : ℚ) := by
    rw [div_pow, mul_pow, e₀, hr, hrmd]; push_cast; field_simp
  have hk' := int_of_sq_int hk
  set k := (y₀ * (d : ℚ) ^ 3 / m).num
  have hkk : m ^ 4 - 17 * d ^ 4 = k ^ 2 := by
    have : ((m ^ 4 - 17 * d ^ 4 : ℤ) : ℚ) = ((k ^ 2 : ℤ) : ℚ) := by
      rw [← hk, hk']; push_cast; ring
    exact_mod_cast this
  have hkk' : (m : ℚ) ^ 4 - 17 * (d : ℚ) ^ 4 = (k : ℚ) ^ 2 := by exact_mod_cast hkk
  set w : ℚ := ((m : ℚ) ^ 2 + k) / (d : ℚ) ^ 2 with hw
  set w' : ℚ := ((m : ℚ) ^ 2 - k) / (d : ℚ) ^ 2 with hw'
  have hww : w * w' = 17 := by
    rw [hw, hw', div_mul_div_comm, div_eq_iff (by positivity)]
    linear_combination hkk'
  have hs : w + w' = 2 * x₀ := by
    rw [hw, hw', hr, hrmd]; field_simp; ring
  have hw0 : w ≠ 0 := by intro h0; rw [h0, zero_mul] at hww; norm_num at hww
  have hwr : w' = 17 / w := by rw [eq_div_iff hw0, mul_comm]; exact hww
  have hww' : w' * w = 17 := by rw [mul_comm]; exact hww
  have hs' : w' + w = 2 * x₀ := by rw [add_comm]; exact hs
  obtain ⟨n, hn | hn | hn | hn⟩ := wclass (num_den_cop r) hd.ne' hkk
  · right
    refine zdata2 hww hs (c := n / d) ?_
    rw [hw, div_pow]; congr 1; exact_mod_cast hn
  · left
    refine zdata1 hww hs (c := n / d) ?_
    rw [hw, div_pow, mul_div_assoc']; congr 1; exact_mod_cast hn
  · right
    have hn' : (m : ℚ) ^ 2 + k = 17 * (n : ℚ) ^ 2 := by exact_mod_cast hn
    have hn0 : (n : ℚ) ≠ 0 := by
      intro h0; apply hw0; rw [hw, hn', h0]; ring
    refine zdata2 hww' hs' (c := d / n) ?_
    rw [hwr, hw, hn']; field_simp
  · left
    have hn' : (m : ℚ) ^ 2 + k = 34 * (n : ℚ) ^ 2 := by exact_mod_cast hn
    have hn0 : (n : ℚ) ≠ 0 := by
      intro h0; apply hw0; rw [hw, hn', h0]; ring
    refine zdata1 hww' hs' (c := d / (2 * n)) ?_
    rw [hwr, hw, hn']; field_simp; ring

/-! ## Admissible translates and the height drop -/

/-- `S` is `0` or an explicit point of height `≤ 184` with the bound `8500` of `ht_add_le`. -/
def HtOK (S : Pt) : Prop :=
  S = 0 ∨ ∃ (xs ys : ℚ) (hs : E17.toAffine.Nonsingular xs ys) (α δ β : ℤ),
    S = Point.some xs ys hs ∧ 0 < δ ∧ xs = (α : ℚ) / (δ : ℚ) ^ 2 ∧ ys = (β : ℚ) / (δ : ℚ) ^ 3 ∧
    (|α| + 17 * δ ^ 2) * (δ ^ 2 + |α|) + 10 * |β| * δ ≤ 8500 ∧ (δ ^ 2 + |α|) ^ 2 ≤ 8500 ∧
    ht xs ≤ 184

theorem htok_mk {xs ys : ℚ} (hs : ys ^ 2 = xs ^ 3 - 17 * xs) (α δ β : ℤ) (hδ : 0 < δ)
    (hxs : xs = (α : ℚ) / (δ : ℚ) ^ 2) (hys : ys = (β : ℚ) / (δ : ℚ) ^ 3)
    (h1 : (|α| + 17 * δ ^ 2) * (δ ^ 2 + |α|) + 10 * |β| * δ ≤ 8500) (h2 : (δ ^ 2 + |α|) ^ 2 ≤ 8500)
    (h3 : ht xs ≤ 184) : HtOK (mk xs ys hs) :=
  Or.inr ⟨xs, ys, ns hs, α, δ, β, rfl, hδ, hxs, hys, h1, h2, h3⟩

theorem htok_T : HtOK T := htok_mk _ 0 1 0 one_pos (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide +kernel)
theorem htok_P1 : HtOK P1 := htok_mk _ (-1) 1 4 one_pos (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide +kernel)
theorem htok_P2 : HtOK P2 := htok_mk _ (-4) 1 2 one_pos (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide +kernel)
theorem htok_P1T : HtOK P1T := htok_mk _ 17 1 68 one_pos (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide +kernel)
theorem htok_P2T : HtOK P2T := htok_mk _ 17 2 17 two_pos (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide +kernel)
theorem htok_S2 : HtOK S2 := htok_mk _ 9 1 24 one_pos (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide +kernel)
theorem htok_S2T : HtOK S2T := htok_mk _ (-17) 3 136 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel)

theorem ne_of_ht {x xs : ℚ} (hH : 185 ≤ ht x) (hs : ht xs ≤ 184) : x ≠ xs := by
  rintro rfl; omega

/-- **The height drops**: `R + S = 2R''` with `17 ∤ num x(R'')` forces `ht(R'') < ht(R)`. -/
theorem finish {x y : ℚ} (h : E17.toAffine.Nonsingular x y) (hH : 185 ≤ ht x) {S : Pt}
    (hS : HtOK S) {x'' y'' : ℚ} (h'' : E17.toAffine.Nonsingular x'' y'') (hy'' : y'' ≠ 0)
    (h17 : ¬ (17 : ℤ) ∣ x''.num)
    (e : Point.some x y h + S = Point.some x'' y'' h'' + Point.some x'' y'' h'') : ht x'' < ht x := by
  obtain ⟨y2, h2, e2⟩ := dbl_x h'' hy''
  rw [e2] at e
  have hx3 : x'' ^ 3 - 17 * x'' ≠ 0 := by rw [← eqn_of_ns h'']; exact pow_ne_zero 2 hy''
  have hd := ht_dbl_ge hx3 h17
  have hb : (ht ((x'' ^ 2 + 17) ^ 2 / (4 * (x'' ^ 3 - 17 * x''))) : ℤ) ≤ 8500 * (ht x : ℤ) ^ 2 := by
    rcases hS with rfl | ⟨xs, ys, hs, α, δ, β, rfl, hδ, hxs, hys, h1, h2, h3⟩
    · rw [add_zero] at e
      simp only [Point.some.injEq] at e
      rw [← e.1]
      have : (1 : ℤ) ≤ ht x := by exact_mod_cast (by omega : 1 ≤ ht x)
      nlinarith
    · have hx : x ≠ xs := ne_of_ht hH h3
      obtain ⟨y3, h3', e3⟩ := add_x h hs hx
      rw [e3] at e
      simp only [Point.some.injEq] at e
      rw [← e.1]
      exact ht_add_le (eqn_of_ns h) hx hδ hxs hys h1 h2
  have hH' : (185 : ℤ) ≤ ht x := by exact_mod_cast hH
  by_contra hcon
  push_neg at hcon
  have hc' : (ht x : ℤ) ≤ ht x'' := by exact_mod_cast hcon
  have h4 : (ht x : ℤ) ^ 4 ≤ (ht x'' : ℤ) ^ 4 := pow_le_pow_left₀ (by positivity) hc' 4
  have hb2 : (34225 : ℤ) ≤ (ht x : ℤ) ^ 2 := by nlinarith
  have h6 : (ht x : ℤ) ^ 2 * 34225 ≤ (ht x : ℤ) ^ 2 * (ht x : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_left hb2 (sq_nonneg _)
  have h7 : (ht x : ℤ) ^ 4 = (ht x : ℤ) ^ 2 * (ht x : ℤ) ^ 2 := by ring
  have h8 : (0 : ℤ) < (ht x : ℤ) ^ 2 := by positivity
  linarith

/-- **The descent step.** -/
theorem good_step {x y : ℚ} (h : E17.toAffine.Nonsingular x y) (hH : 185 ≤ ht x)
    (ih : ∀ x' y' (h' : E17.toAffine.Nonsingular x' y'), ht x' < ht x → Good (Point.some x' y' h')) :
    Good (Point.some x y h) := by
  by_cases hy : y = 0
  · exact good_of_tors ((two_tors_iff h).mpr hy)
  have key : ∀ S : Pt, HtOK S → Good S → ∀ x' y' (h' : E17.toAffine.Nonsingular x' y'), y' ≠ 0 →
      Point.some x y h + S = Point.some x' y' h' + Point.some x' y' h' → Good (Point.some x y h) := by
    intro S hS hG x' y' h' hy' e
    obtain ⟨x'', y'', h'', e2, hy'', h17⟩ := tstar h' hy'
    have hlt := finish h hH hS h'' hy'' h17 (e.trans e2)
    have := good_add (ih x'' y'' h'' hlt) (ih x'' y'' h'' hlt)
    rw [← e2, ← e] at this
    exact good_of_add this hG
  have hx1 : x ≠ -1 := ne_of_ht hH (by decide +kernel)
  have hx17 : x ≠ 17 := ne_of_ht hH (by decide +kernel)
  obtain ⟨S₁, x₀, y₀, h₀, r, hS₁, e₁, hr⟩ := to_square h hy hx1 hx17
  have hG₁ : Good S₁ := by
    rcases hS₁ with rfl | rfl | rfl | rfl
    exacts [good_zero, good_T, good_P1, good_P1T]
  have hO₁ : HtOK S₁ := by
    rcases hS₁ with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, htok_T, htok_P1, htok_P1T]
  by_cases hy₀ : y₀ = 0
  · apply good_of_add _ hG₁; rw [e₁]; exact good_of_tors ((two_tors_iff h₀).mpr hy₀)
  have e₀ := eqn_of_ns h₀
  have hr0 : r ≠ 0 := by
    rintro rfl; apply x_ne_of_y e₀ hy₀ 0 (by norm_num); rw [hr]; ring
  rcases zclass e₀ hr hr0 with ⟨c, e, hc, hce⟩ | ⟨c, e, hc, hce⟩
  · obtain ⟨x', y', h', e', hy'⟩ := halve h₀ hr.symm hc hce
    exact key S₁ hO₁ hG₁ x' y' h' hy' (by rw [e₁, e'])
  · by_cases h9 : x₀ = 9
    · apply good_of_add _ hG₁; rw [e₁]
      exact good_of_x h₀ (x₀ := 9) (y₀ := 24) (by norm_num) good_S2 h9
    have hS2 : (24 : ℚ) ^ 2 = 9 ^ 3 - 17 * 9 := by norm_num
    obtain ⟨h₃, e₃⟩ := add_ne h₀ (ns hS2) h9
    obtain ⟨c₃, e₃', hc₃, hce₃⟩ := third_sq e₀ hS2 h9 hc hce (c₂ := 1 / 2) (e₂ := -1 / 2)
      (by norm_num) (by norm_num)
    have l0 := line_id e₀ hS2 h9 (e := 0) (by norm_num)
    generalize (y₀ - 24) / (x₀ - 9) = L at h₃ e₃ l0 hc₃
    have hsq : ((L * (0 - x₀) + y₀) / (3 * r)) ^ 2 = L ^ 2 - x₀ - 9 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) hr0))]
      simp only [sub_zero] at l0
      rw [hr] at l0 ⊢
      linear_combination -l0
    obtain ⟨x', y', h', e', hy'⟩ := halve h₃ hsq hc₃ hce₃
    have hS : HtOK (S₁ + S2) := by
      rcases hS₁ with rfl | rfl | rfl | rfl
      · rw [zero_add]; exact htok_S2
      · rw [add_comm, S2_T]; exact htok_S2T
      · rw [add_comm, S2_P1]; exact htok_P2
      · rw [add_comm, S2_P1T]; exact htok_P2T
    have hG : Good (S₁ + S2) := good_add hG₁ good_S2
    exact key _ hS hG x' y' h' hy' (by rw [← add_assoc, e₁]; simp only [S2, mk]; rw [e₃, e'])

end TDLean.Millennium.BSD.Q17
