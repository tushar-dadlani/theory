import TDLean.Millennium.BSD800Height
import TDLean.Millennium.BSD800Descent

/-!
# `y² = x³ − 25x`: the descent step (classical)

`Good R :⇔ ∃ n, 2R = nP` for `P = (−4, 6)`.

* `good_small`: every point of height `≤ 157` is good (the kernel enumeration
  `CF800.small_pos`, `CF800.small_neg`: such points are 2-torsion, `±P` or `±(P + T)`);
* `tstar`: among the four halves `R' + T` of `2R'`, one has `5 ∤ num x`;
* `to_square`: some `R + T` (`T ∈ E[2]`) has `x(R + T)` a square;
* **`good_step`**: if `ht x(R) ≥ 158` and all points of smaller height are good, so is `R`. With
  `R + T = R₀`, `x(R₀) = r²`, either `x(R₀) − 5` is a square (`R₀ = 2R'`) or five times a square
  (`R₀ + S₁ = 2R'` by the line identity, `S₁ = P + T₁`). Then `R + S = 2R''` with
  `S ∈ {T, S₁ + T}`, `5 ∤ num x(R'')`, and `ht(R'')⁴ ≤ 4 ht(R + S) ≤ 4 · 6220 ht(R)² < ht(R)⁴`.
-/

set_option linter.unusedSimpArgs false

namespace TDLean.Millennium.BSD.E8

open WeierstrassCurve WeierstrassCurve.Affine

/-- `2R ∈ ℤP`. -/
def Good (R : Pt) : Prop := ∃ n : ℤ, R + R = n • P

theorem good_zero : Good 0 := ⟨0, by simp⟩

theorem good_of_tors {R : Pt} (h : R + R = 0) : Good R := ⟨0, by simp [h]⟩

theorem good_neg {R : Pt} (h : Good R) : Good (-R) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨-n, by rw [neg_smul, ← hn]; abel⟩

theorem add_tors_twice {R T : Pt} (hT : T + T = 0) : (R + T) + (R + T) = R + R := by
  rw [add_add_add_comm, hT, add_zero]

theorem good_add_tors {R T : Pt} (hT : T + T = 0) (h : Good R) : Good (R + T) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [add_tors_twice hT, hn]⟩

theorem S1_eq : S1 = P + T1 := by
  rw [← S1_T1, add_assoc, T1_T1, add_zero]

theorem S1_S1 : S1 + S1 = P + P := by rw [S1_eq, add_tors_twice T1_T1]

theorem good_P : Good P := ⟨2, (two_zsmul P).symm⟩
theorem good_S1 : Good S1 := by rw [S1_eq]; exact good_add_tors T1_T1 good_P
theorem good_S2 : Good S2 := by rw [← S1_T2]; exact good_add_tors T2_T2 good_S1
theorem good_S3 : Good S3 := by rw [← S1_T3]; exact good_add_tors T3_T3 good_S1

theorem neg_some' {x y : ℚ} (h : E800.toAffine.Nonsingular x y) :
    ∃ h', -(Point.some x y h) = Point.some x (-y) h' := by
  rw [Point.neg_some]
  exact some_congr _ rfl (by simp [negY, E800])

/-- A point is determined by `x` up to sign. -/
theorem pm_of_x {x y x₀ y₀ : ℚ} (h : E800.toAffine.Nonsingular x y) (h₀ : y₀ ^ 2 = x₀ ^ 3 - 25 * x₀)
    (hx : x = x₀) : Point.some x y h = mk x₀ y₀ h₀ ∨ Point.some x y h = -(mk x₀ y₀ h₀) := by
  have e := eqn_of_ns h
  have : y ^ 2 = y₀ ^ 2 := by rw [e, h₀, hx]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with hy | hy
  · exact Or.inl (some_eq _ _ hx hy)
  · right
    obtain ⟨h', e'⟩ := neg_some' (ns h₀)
    simp only [mk]; rw [e']; exact some_eq _ _ hx hy

theorem good_of_x {x y x₀ y₀ : ℚ} (h : E800.toAffine.Nonsingular x y)
    (h₀ : y₀ ^ 2 = x₀ ^ 3 - 25 * x₀) (hG : Good (mk x₀ y₀ h₀)) (hx : x = x₀) :
    Good (Point.some x y h) := by
  rcases pm_of_x h h₀ hx with e | e <;> rw [e]
  · exact hG
  · exact good_neg hG

theorem y_ne_of_dbl {x y x' y' : ℚ} (h : E800.toAffine.Nonsingular x y) (hy : y ≠ 0)
    (h' : E800.toAffine.Nonsingular x' y')
    (e : Point.some x y h + Point.some x y h = Point.some x' y' h' + Point.some x' y' h') : y' ≠ 0 := by
  intro h0
  subst h0
  rw [tors_of_y0] at e
  exact hy ((two_tors_iff h).mp e)

theorem x_ne_of_y {x y : ℚ} (h : y ^ 2 = x ^ 3 - 25 * x) (hy : y ≠ 0) (c : ℚ) (hc : c ^ 3 - 25 * c = 0) :
    x ≠ c := by
  rintro rfl; rw [hc] at h; exact hy (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h)

theorem num_dvd_of {N D : ℤ} (hD : D ≠ 0) : ((N : ℚ) / D).num ∣ N :=
  (num_den_cop _).dvd_of_dvd_mul_right ⟨D, by rw [← num_mul_eq hD]⟩

theorem not5_q {p q : ℤ} (hpq : IsCoprime p q) (hp : (5 : ℤ) ∣ p) : ¬ (5 : ℤ) ∣ q := by
  intro hq
  obtain ⟨a, b, hab⟩ := hpq
  have : (5 : ℤ) ∣ a * p + b * q := dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hq _)
  rw [hab] at this; norm_num at this

/-- **`T*`**: one of the four halves of `2R` has `5 ∤ num x`. -/
theorem tstar {x y : ℚ} (h : E800.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x'' y'' h'', Point.some x y h + Point.some x y h =
      Point.some x'' y'' h'' + Point.some x'' y'' h'' ∧ y'' ≠ 0 ∧ ¬ (5 : ℤ) ∣ x''.num := by
  have e := eqn_of_ns h
  obtain ⟨c, -, hc⟩ := int_coords e
  have hxpq := x_eq x
  set p := x.num
  set q : ℤ := (x.den : ℤ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast x.den_pos
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hcop : IsCoprime p q := num_den_cop x
  by_cases h5 : (5 : ℤ) ∣ p
  swap
  · exact ⟨x, y, h, rfl, hy, h5⟩
  have h5q := not5_q hcop h5
  obtain ⟨p1, hp1⟩ := h5
  -- generic finish from a translate
  have fin : ∀ (T : Pt), T + T = 0 → ∀ x'' y'' (h'' : E800.toAffine.Nonsingular x'' y''),
      Point.some x y h + T = Point.some x'' y'' h'' → ¬ (5 : ℤ) ∣ x''.num →
      ∃ x'' y'' h'', Point.some x y h + Point.some x y h =
        Point.some x'' y'' h'' + Point.some x'' y'' h'' ∧ y'' ≠ 0 ∧ ¬ (5 : ℤ) ∣ x''.num := by
    intro T hT x'' y'' h'' eT h5''
    have e2 : Point.some x y h + Point.some x y h = Point.some x'' y'' h'' + Point.some x'' y'' h'' := by
      rw [← eT, add_tors_twice hT]
    exact ⟨x'', y'', h'', e2, y_ne_of_dbl h hy h'' e2, h5''⟩
  rcases five_cases hcop hc hp1 with h1 | h1 | h1
  · -- `25 ∣ p`: translate by `T₁`
    obtain ⟨p2, rfl⟩ := h1
    have hx0 : x ≠ 0 := x_ne_of_y e hy 0 (by norm_num)
    have hp2 : p2 ≠ 0 := by intro h0; apply hx0; rw [hxpq, hp1, h0]; simp
    obtain ⟨y', h', e'⟩ := addT1 h hx0
    refine fin T1 T1_T1 _ _ h' e' ?_
    have : -25 / x = ((-q : ℤ) : ℚ) / ((p2 : ℤ) : ℚ) := by
      rw [hxpq, hp1]; push_cast; field_simp; ring
    rw [this]
    exact fun h5 => h5q (by have := h5.trans (num_dvd_of hp2); simpa using this)
  · -- `p/5 ≡ q (mod 5)`: translate by `T₂`
    obtain ⟨e1, he1⟩ := h1
    have hx5 : x ≠ 5 := x_ne_of_y e hy 5 (by norm_num)
    have he10 : e1 ≠ 0 := by
      intro h0; apply hx5; rw [hxpq, hp1]
      have : p1 = q := by linear_combination he1 + 5 * h0
      rw [this]; push_cast; field_simp
    obtain ⟨y', h', e'⟩ := addT2 h hx5
    refine fin T2 T2_T2 _ _ h' e' ?_
    have hx5' : (x - 5) ≠ 0 := sub_ne_zero.mpr hx5
    have : 5 * (x + 5) / (x - 5) = ((p1 + q : ℤ) : ℚ) / ((e1 : ℤ) : ℚ) := by
      have hx' : x = 5 * p1 / q := by rw [hxpq, hp1]; push_cast; ring
      have hpe : (p1 : ℚ) = q + 5 * e1 := by
        have : ((p1 - q : ℤ) : ℚ) = ((5 * e1 : ℤ) : ℚ) := by rw [he1]
        push_cast at this; linear_combination this
      rw [div_eq_div_iff hx5' (by exact_mod_cast he10)]
      rw [hx']; push_cast; rw [hpe]; field_simp; ring
    rw [this]
    intro h5
    have h5' : (5 : ℤ) ∣ p1 + q := h5.trans (num_dvd_of he10)
    have : (5 : ℤ) ∣ 2 * q := by
      have := dvd_sub h5' ⟨e1, he1⟩; convert this using 1; ring
    rcases prime5.dvd_or_dvd this with h2 | h2
    · norm_num at h2
    · exact h5q h2
  · -- `p/5 ≡ −q (mod 5)`: translate by `T₃`
    obtain ⟨e1, he1⟩ := h1
    have hx5 : x ≠ -5 := x_ne_of_y e hy (-5) (by norm_num)
    have he10 : e1 ≠ 0 := by
      intro h0; apply hx5; rw [hxpq, hp1]
      have : p1 = -q := by linear_combination he1 + 5 * h0
      rw [this]; push_cast; field_simp
    obtain ⟨y', h', e'⟩ := addT3 h hx5
    refine fin T3 T3_T3 _ _ h' e' ?_
    have hx5' : (x + 5) ≠ 0 := by intro h0; apply hx5; linear_combination h0
    have : -5 * (x - 5) / (x + 5) = ((-(p1 - q) : ℤ) : ℚ) / ((e1 : ℤ) : ℚ) := by
      have hx' : x = 5 * p1 / q := by rw [hxpq, hp1]; push_cast; ring
      have hpe : (p1 : ℚ) = -q + 5 * e1 := by
        have : ((p1 + q : ℤ) : ℚ) = ((5 * e1 : ℤ) : ℚ) := by rw [he1]
        push_cast at this; linear_combination this
      rw [div_eq_div_iff hx5' (by exact_mod_cast he10)]
      rw [hx']; push_cast; rw [hpe]; field_simp; ring
    rw [this]
    intro h5
    have h5' : (5 : ℤ) ∣ p1 - q := by
      have := h5.trans (num_dvd_of he10); rwa [dvd_neg] at this
    have : (5 : ℤ) ∣ 2 * q := by
      have := dvd_sub ⟨e1, he1⟩ h5'; convert this using 1; ring
    rcases prime5.dvd_or_dvd this with h2 | h2
    · norm_num at h2
    · exact h5q h2

/-- **Points of height `≤ 157` are good** (kernel enumeration). -/
theorem good_small {x y : ℚ} (h : E800.toAffine.Nonsingular x y) (hH : ht x ≤ 157) :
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
  have hH' : (ht x : ℤ) ≤ 157 := by exact_mod_cast hH
  have hp157 : |p| ≤ 157 := (le_max_left _ _).trans (hHc ▸ hH')
  have hq157 : q ≤ 157 := (le_max_right _ _).trans (hHc ▸ hH')
  have hdn1 : 1 ≤ dn := by
    rcases Nat.eq_zero_or_pos dn with h0 | h0
    · rw [h0] at hqd; simp at hqd; omega
    · exact h0
  have hdn12 : dn ≤ 12 := by
    by_contra hc'; push_neg at hc'
    have : (13 : ℤ) ≤ dn := by exact_mod_cast hc'
    nlinarith
  have hc2 : c ^ 2 = (dn : ℤ) ^ 2 * (p * (p ^ 2 - 25 * (dn : ℤ) ^ 4)) := by rw [hc, hqd]; ring
  obtain ⟨k, hk⟩ : (dn : ℤ) ∣ c :=
    (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_, hc2⟩
  have hk2 : k ^ 2 = p * (p ^ 2 - 25 * (dn : ℤ) ^ 4) := by
    have hd0' : ((dn : ℤ)) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hd0'
    rw [← hc2, hk]; ring
  have hgcd : Nat.gcd p.natAbs dn = 1 := by
    have h1 : IsCoprime p ((dn : ℤ) * dn) := by rw [← sq, ← hqd]; exact hcop
    have := Int.isCoprime_iff_gcd_eq_one.mp h1.of_mul_right_left
    rwa [Int.gcd_eq_natAbs, Int.natAbs_natCast] at this
  have hxpd : x = (p : ℚ) / ((dn : ℚ) ^ 2) := by
    rw [hxpq, hqd]; push_cast; ring
  have ha157 : p.natAbs ≤ 157 := by
    have : (p.natAbs : ℤ) ≤ 157 := by rw [Int.natCast_natAbs]; exact hp157
    exact_mod_cast this
  rcases lt_trichotomy p 0 with hneg | hz | hpos
  · have ha : (p.natAbs : ℤ) = -p := Int.ofNat_natAbs_of_nonpos hneg.le
    have hle : p.natAbs * p.natAbs ≤ 25 * dn ^ 4 := by
      have : (p.natAbs : ℤ) * p.natAbs ≤ 25 * (dn : ℤ) ^ 4 := by
        rw [ha]; nlinarith [sq_nonneg k]
      exact_mod_cast this
    have hkN : p.natAbs * (25 * dn ^ 4 - p.natAbs * p.natAbs) = k.natAbs * k.natAbs := by
      zify [hle]; rw [abs_of_neg hneg, abs_mul_abs_self]; linear_combination (-1 : ℤ) * hk2
    have hg := CF800.small_neg ha157 hdn1 hdn12 hgcd hle hkN
    simp only [CF800.goodN, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
    have hp : p = -(p.natAbs : ℤ) := by rw [ha]; ring
    rcases hg with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · omega
    · exfalso; apply x_ne_of_y e hy (-5) (by norm_num)
      rw [hxpd, hp, h1, h2]; norm_num
    · exact good_of_x h _ good_P (by rw [hxpd, hp, h1, h2]; norm_num)
    · exact good_of_x h _ good_S3 (by rw [hxpd, hp, h1, h2]; norm_num)
  · exfalso; apply x_ne_of_y e hy 0 (by norm_num); rw [hxpd, hz]; simp
  · have ha : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg hpos.le
    have hle : 25 * dn ^ 4 ≤ p.natAbs * p.natAbs := by
      have : 25 * (dn : ℤ) ^ 4 ≤ (p.natAbs : ℤ) * p.natAbs := by
        rw [ha]; nlinarith [sq_nonneg k]
      exact_mod_cast this
    have hkN : p.natAbs * (p.natAbs * p.natAbs - 25 * dn ^ 4) = k.natAbs * k.natAbs := by
      zify [hle]; rw [abs_of_pos hpos, abs_mul_abs_self]; linear_combination (-1 : ℤ) * hk2
    have hg := CF800.small_pos ha157 hdn1 hdn12 hgcd hle hkN
    simp only [CF800.goodP, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
    have hp : p = (p.natAbs : ℤ) := ha.symm
    rcases hg with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · omega
    · exfalso; apply x_ne_of_y e hy 5 (by norm_num)
      rw [hxpd, hp, h1, h2]; norm_num
    · exact good_of_x h _ good_S2 (by rw [hxpd, hp, h1, h2]; norm_num)
    · exact good_of_x h _ good_S1 (by rw [hxpd, hp, h1, h2]; norm_num)

/-! ## Reaching a square `x` by a 2-torsion translate -/

theorem to_square {x y : ℚ} (h : E800.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ (T : Pt) (x₀ y₀ : ℚ) (h₀ : E800.toAffine.Nonsingular x₀ y₀) (r : ℚ),
      T + T = 0 ∧ (T = 0 ∨ T = T1 ∨ T = T2 ∨ T = T3) ∧
      Point.some x y h + T = Point.some x₀ y₀ h₀ ∧ y₀ ≠ 0 ∧ x₀ = r ^ 2 := by
  have e := eqn_of_ns h
  obtain ⟨c, -, hc⟩ := int_coords e
  have hxpq := x_eq x
  set p := x.num
  set q : ℤ := (x.den : ℤ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast x.den_pos
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hx0 : x ≠ 0 := x_ne_of_y e hy 0 (by norm_num)
  have hp : p ≠ 0 := by intro h0; apply hx0; rw [hxpq, h0]; simp
  have hxw : x = ((p * q : ℤ) : ℚ) / (q : ℚ) ^ 2 := by rw [hxpq]; push_cast; field_simp
  have fin : ∀ T : Pt, T + T = 0 → (T = 0 ∨ T = T1 ∨ T = T2 ∨ T = T3) → ∀ x₀ y₀
      (h₀ : E800.toAffine.Nonsingular x₀ y₀) (r : ℚ), Point.some x y h + T = Point.some x₀ y₀ h₀ →
      x₀ = r ^ 2 → ∃ (T : Pt) (x₀ y₀ : ℚ) (h₀ : E800.toAffine.Nonsingular x₀ y₀) (r : ℚ),
      T + T = 0 ∧ (T = 0 ∨ T = T1 ∨ T = T2 ∨ T = T3) ∧
      Point.some x y h + T = Point.some x₀ y₀ h₀ ∧ y₀ ≠ 0 ∧ x₀ = r ^ 2 := by
    intro T hT hT4 x₀ y₀ h₀ r eT hr
    refine ⟨T, x₀, y₀, h₀, r, hT, hT4, eT, y_ne_of_dbl h hy h₀ ?_, hr⟩
    rw [← eT, add_tors_twice hT]
  obtain ⟨n, hn | hn | hn | hn⟩ := uclass hq (num_den_cop x) hc hp
  · refine fin 0 (add_zero 0) (Or.inl rfl) x y h (n / q) (add_zero _) ?_
    rw [hxw, hn]; push_cast; ring
  · have hn0 : (n : ℚ) ≠ 0 := by
      intro h0; apply hx0; rw [hxw, hn]; push_cast; rw [h0]; ring
    obtain ⟨y', h', e'⟩ := addT1 h hx0
    refine fin T1 T1_T1 (Or.inr (Or.inl rfl)) _ _ h' (5 * q / n) e' ?_
    rw [hxw, hn]; push_cast; field_simp; ring
  · have hn0 : (n : ℚ) ≠ 0 := by
      intro h0; apply hx0; rw [hxw, hn]; push_cast; rw [h0]; ring
    have hx5 : x ≠ 5 := x_ne_of_y e hy 5 (by norm_num)
    have hx5' : x - 5 ≠ 0 := sub_ne_zero.mpr hx5
    obtain ⟨y', h', e'⟩ := addT2 h hx5
    refine fin T2 T2_T2 (Or.inr (Or.inr (Or.inl rfl))) _ _ h' (y / (n / q * (x - 5))) e' ?_
    have hw : x = 5 * (n / q) ^ 2 := by rw [hxw, hn]; push_cast; ring
    rw [div_pow, e]
    have hw0 : (n : ℚ) / q ≠ 0 := div_ne_zero hn0 hq0
    rw [div_eq_div_iff hx5' (pow_ne_zero 2 (mul_ne_zero hw0 hx5'))]
    rw [hw]; ring
  · have hn0 : (n : ℚ) ≠ 0 := by
      intro h0; apply hx0; rw [hxw, hn]; push_cast; rw [h0]; ring
    have hx5 : x ≠ -5 := x_ne_of_y e hy (-5) (by norm_num)
    have hx5' : x + 5 ≠ 0 := by intro h0; apply hx5; linear_combination h0
    obtain ⟨y', h', e'⟩ := addT3 h hx5
    refine fin T3 T3_T3 (Or.inr (Or.inr (Or.inr rfl))) _ _ h' (y / (n / q * (x + 5))) e' ?_
    have hw : x = -(5 * (n / q) ^ 2) := by rw [hxw, hn]; push_cast; ring
    rw [div_pow, e]
    have hw0 : (n : ℚ) / q ≠ 0 := div_ne_zero hn0 hq0
    rw [div_eq_div_iff hx5' (pow_ne_zero 2 (mul_ne_zero hw0 hx5'))]
    rw [hw]; ring

/-! ## Admissible translates and the height drop -/

/-- `S` is `0` or an explicit point of height `≤ 157` with the bound `6220` of `ht_add_le`. -/
def HtOK (S : Pt) : Prop :=
  S = 0 ∨ ∃ (xs ys : ℚ) (hs : E800.toAffine.Nonsingular xs ys) (α δ β : ℤ),
    S = Point.some xs ys hs ∧ 0 < δ ∧ xs = (α : ℚ) / (δ : ℚ) ^ 2 ∧ ys = (β : ℚ) / (δ : ℚ) ^ 3 ∧
    (|α| + 25 * δ ^ 2) * (δ ^ 2 + |α|) + 10 * |β| * δ ≤ 6220 ∧ (δ ^ 2 + |α|) ^ 2 ≤ 6220 ∧
    ht xs ≤ 157

theorem htok_mk {xs ys : ℚ} (hs : ys ^ 2 = xs ^ 3 - 25 * xs) (α δ β : ℤ) (hδ : 0 < δ)
    (hxs : xs = (α : ℚ) / (δ : ℚ) ^ 2) (hys : ys = (β : ℚ) / (δ : ℚ) ^ 3)
    (h1 : (|α| + 25 * δ ^ 2) * (δ ^ 2 + |α|) + 10 * |β| * δ ≤ 6220) (h2 : (δ ^ 2 + |α|) ^ 2 ≤ 6220)
    (h3 : ht xs ≤ 157) : HtOK (mk xs ys hs) :=
  Or.inr ⟨xs, ys, ns hs, α, δ, β, rfl, hδ, hxs, hys, h1, h2, h3⟩

theorem htok_neg {S : Pt} (h : HtOK S) : HtOK (-S) := by
  rcases h with rfl | ⟨xs, ys, hs, α, δ, β, rfl, hδ, hxs, hys, h1, h2, h3⟩
  · left; simp
  · obtain ⟨h', e'⟩ := neg_some' hs
    right
    refine ⟨xs, -ys, h', α, δ, -β, e', hδ, hxs, by rw [hys]; push_cast; ring, ?_, h2, h3⟩
    rwa [abs_neg]

theorem htok_T1 : HtOK T1 := htok_mk _ 0 1 0 one_pos (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide +kernel)
theorem htok_T2 : HtOK T2 := htok_mk _ 5 1 0 one_pos (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide +kernel)
theorem htok_T3 : HtOK T3 := htok_mk _ (-5) 1 0 one_pos (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide +kernel)
theorem htok_P : HtOK P := htok_mk _ (-4) 1 6 one_pos (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide +kernel)
theorem htok_S1 : HtOK S1 := htok_mk _ 25 2 75 two_pos (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by decide +kernel)
theorem htok_S2 : HtOK S2 := htok_mk _ 45 1 (-300) one_pos (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel)
theorem htok_S3 : HtOK S3 := htok_mk _ (-5) 3 (-100) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by decide +kernel)

/-- **The height drops**: `R + S = 2R''` with `5 ∤ num x(R'')` forces `ht(R'') < ht(R)`. -/
theorem finish {x y : ℚ} (h : E800.toAffine.Nonsingular x y) (hH : 158 ≤ ht x) {S : Pt}
    (hS : HtOK S) {x'' y'' : ℚ} (h'' : E800.toAffine.Nonsingular x'' y'') (hy'' : y'' ≠ 0)
    (h5 : ¬ (5 : ℤ) ∣ x''.num)
    (e : Point.some x y h + S = Point.some x'' y'' h'' + Point.some x'' y'' h'') : ht x'' < ht x := by
  obtain ⟨y2, h2, e2⟩ := dbl_x h'' hy''
  rw [e2] at e
  have hx3 : x'' ^ 3 - 25 * x'' ≠ 0 := by rw [← eqn_of_ns h'']; exact pow_ne_zero 2 hy''
  obtain ⟨hd, -⟩ := ht_dbl_ge hx3 h5
  have hb : (ht ((x'' ^ 2 + 25) ^ 2 / (4 * (x'' ^ 3 - 25 * x''))) : ℤ) ≤ 6220 * (ht x : ℤ) ^ 2 := by
    rcases hS with rfl | ⟨xs, ys, hs, α, δ, β, rfl, hδ, hxs, hys, h1, h2, h3⟩
    · rw [add_zero] at e
      simp only [Point.some.injEq] at e
      rw [← e.1]
      have : (1 : ℤ) ≤ ht x := by exact_mod_cast (by omega : 1 ≤ ht x)
      nlinarith
    · have hx : x ≠ xs := by rintro rfl; omega
      obtain ⟨y3, h3', e3⟩ := add_x h hs hx
      rw [e3] at e
      simp only [Point.some.injEq] at e
      rw [← e.1]
      exact ht_add_le (eqn_of_ns h) hx hδ hxs hys h1 h2
  have hH' : (158 : ℤ) ≤ ht x := by exact_mod_cast hH
  by_contra hcon
  push_neg at hcon
  have hc' : (ht x : ℤ) ≤ ht x'' := by exact_mod_cast hcon
  have h4 : (ht x : ℤ) ^ 4 ≤ (ht x'' : ℤ) ^ 4 := pow_le_pow_left₀ (by positivity) hc' 4
  have hb2 : (24964 : ℤ) ≤ (ht x : ℤ) ^ 2 := by nlinarith
  have h6 : (ht x : ℤ) ^ 2 * 24964 ≤ (ht x : ℤ) ^ 2 * (ht x : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_left hb2 (sq_nonneg _)
  have h7 : (ht x : ℤ) ^ 4 = (ht x : ℤ) ^ 2 * (ht x : ℤ) ^ 2 := by ring
  have h8 : (0 : ℤ) < (ht x : ℤ) ^ 2 := by positivity
  linarith

/-- `S` with `2S ∈ {0, 2P}`. -/
def Rep (S : Pt) : Prop := S + S = 0 ∨ S + S = P + P

theorem good_of_half {R S R'' : Pt} (hS : Rep S) (e : R + S = R'' + R'') (hG : Good R'') : Good R := by
  obtain ⟨n, hn⟩ := hG
  have hR : R = (R'' + R'') - S := eq_sub_of_add_eq e
  have h2 : R + R = ((R'' + R'') + (R'' + R'')) - (S + S) := by rw [hR]; abel
  rcases hS with hS | hS
  · exact ⟨n + n, by rw [h2, hS, hn, add_zsmul]; abel⟩
  · exact ⟨n + n - 2, by rw [h2, hS, hn, sub_zsmul, add_zsmul, two_zsmul, sub_eq_add_neg]⟩

theorem sq_of_mul {a c W V : ℚ} (h : a * c = W ^ 2) (hV : a = V ^ 2) (hV0 : V ≠ 0) :
    c = (W / V) ^ 2 := by
  rw [hV] at h; rw [div_pow, eq_div_iff (pow_ne_zero 2 hV0)]; linear_combination h

/-- **The descent step.** -/
theorem good_step {x y : ℚ} (h : E800.toAffine.Nonsingular x y) (hH : 158 ≤ ht x)
    (ih : ∀ x' y' (h' : E800.toAffine.Nonsingular x' y'), ht x' < ht x → Good (Point.some x' y' h')) :
    Good (Point.some x y h) := by
  by_cases hy : y = 0
  · exact good_of_tors ((two_tors_iff h).mpr hy)
  have key : ∀ S : Pt, HtOK S → Rep S → ∀ x' y' (h' : E800.toAffine.Nonsingular x' y'), y' ≠ 0 →
      Point.some x y h + S = Point.some x' y' h' + Point.some x' y' h' → Good (Point.some x y h) := by
    intro S hS hR x' y' h' hy' e
    obtain ⟨x'', y'', h'', e2, hy'', h5⟩ := tstar h' hy'
    have hlt := finish h hH hS h'' hy'' h5 (e.trans e2)
    exact good_of_half hR (e.trans e2) (ih x'' y'' h'' hlt)
  obtain ⟨T, x₀, y₀, h₀, r, hTT, hT4, eT, hy₀, hr⟩ := to_square h hy
  have hTok : HtOK T := by
    rcases hT4 with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, htok_T1, htok_T2, htok_T3]
  have e₀ := eqn_of_ns h₀
  have hr0 : r ≠ 0 := by
    rintro rfl; apply x_ne_of_y e₀ hy₀ 0 (by norm_num); rw [hr]; ring
  have hrmd := x_eq r
  set m := r.num
  set d : ℤ := (r.den : ℤ) with hddef
  have hd : 0 < d := by rw [hddef]; exact_mod_cast r.den_pos
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm0 : (m : ℚ) ≠ 0 := by intro h0; apply hr0; rw [hrmd, h0]; simp
  have hk : (y₀ * (d : ℚ) ^ 3 / m) ^ 2 = ((m ^ 4 - 25 * d ^ 4 : ℤ) : ℚ) := by
    rw [div_pow, mul_pow, e₀, hr, hrmd]; push_cast; field_simp
  have hk' := int_of_sq_int hk
  set k := (y₀ * (d : ℚ) ^ 3 / m).num
  have hkk : m ^ 4 - 25 * d ^ 4 = k ^ 2 := by
    have : ((m ^ 4 - 25 * d ^ 4 : ℤ) : ℚ) = ((k ^ 2 : ℤ) : ℚ) := by rw [← hk, hk']; push_cast; ring
    exact_mod_cast this
  have hk0 : k ≠ 0 := by
    intro h0
    have : y₀ * (d : ℚ) ^ 3 / m = 0 := by rw [hk', h0]; simp
    rcases div_eq_zero_iff.mp this with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact hy₀ h2
      · exact hd0 (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h2)
    · exact hm0 h1
  have hx5 : x₀ ≠ 5 := x_ne_of_y e₀ hy₀ 5 (by norm_num)
  have hx5' : x₀ - 5 ≠ 0 := sub_ne_zero.mpr hx5
  obtain ⟨n, hn | hn⟩ := vclass (num_den_cop r) hd.ne' hkk hk0
  · -- `x₀ − 5 = (n/d)²`: `R + T = 2R'`
    have hs : ((n : ℚ) / d) ^ 2 = x₀ - 5 := by
      have : ((m ^ 2 - 5 * d ^ 2 : ℤ) : ℚ) = ((n ^ 2 : ℤ) : ℚ) := by rw [hn]
      push_cast at this
      rw [hr, hrmd]; field_simp; linear_combination -this
    have hs0 : (n : ℚ) / d ≠ 0 := by
      intro h0; apply hx5'; rw [← hs, h0]; ring
    have ht : (y₀ / (r * ((n : ℚ) / d))) ^ 2 = x₀ + 5 := by
      rw [div_pow, mul_pow, hs, e₀, hr]
      have : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
      have h5 : r ^ 2 - 5 ≠ 0 := by rw [← hr]; exact hx5'
      field_simp; ring
    have hrst : r * ((n : ℚ) / d) * (y₀ / (r * ((n : ℚ) / d))) = y₀ := by
      have hn0 : (n : ℚ) ≠ 0 := fun h0 => hs0 (by rw [h0, zero_div])
      field_simp
    obtain ⟨x', y', h', e', hy'⟩ := halve h₀ hr.symm hs ht hrst
    exact key T hTok (Or.inl hTT) x' y' h' hy' (by rw [eT, e'])
  · -- `x₀ − 5 = 5(n/d)²`
    have hR : Point.some x y h = Point.some x₀ y₀ h₀ + T := by
      rw [← eT, add_assoc, hTT, add_zero]
    by_cases hx₀ : x₀ = 25 / 4
    · rw [hR]; exact good_add_tors hTT (good_of_x h₀ _ good_S1 hx₀)
    have hs : 5 * ((n : ℚ) / d) ^ 2 = x₀ - 5 := by
      have : ((m ^ 2 - 5 * d ^ 2 : ℤ) : ℚ) = ((5 * n ^ 2 : ℤ) : ℚ) := by rw [hn]
      push_cast at this
      rw [hr, hrmd]; field_simp; linear_combination -this
    have hs0 : (n : ℚ) / d ≠ 0 := by
      intro h0; apply hx5'; rw [← hs, h0]; ring
    have hS1 : (75 / 8 : ℚ) ^ 2 = (25 / 4) ^ 3 - 25 * (25 / 4) := by norm_num
    obtain ⟨hQ, eQ⟩ := add_ne h₀ (ns hS1) hx₀
    have l0 := line_id e₀ hS1 hx₀ (e := 0) (by norm_num)
    have l5 := line_id e₀ hS1 hx₀ (e := 5) (by norm_num)
    have lm := line_id e₀ hS1 hx₀ (e := -5) (by norm_num)
    generalize (y₀ - 75 / 8) / (x₀ - 25 / 4) = L at hQ eQ l0 l5 lm
    generalize hxQ : L ^ 2 - x₀ - 25 / 4 = xQ at hQ eQ l0 l5 lm
    generalize -(L * (xQ - x₀) + y₀) = yQ at hQ eQ
    have eQ' := eqn_of_ns hQ
    generalize (n : ℚ) / d = s at hs hs0
    have r1 := sq_of_mul l0 (V := 5 * r / 2) (by rw [hr]; ring)
      (div_ne_zero (mul_ne_zero (by norm_num) hr0) (by norm_num))
    have r2 := sq_of_mul l5 (V := 5 * s / 2) (by linear_combination (-5 / 4 : ℚ) * hs)
      (div_ne_zero (mul_ne_zero (by norm_num) hs0) (by norm_num))
    have hV : (x₀ - -5) * (25 / 4 - -5) = (3 * y₀ / (2 * r * s)) ^ 2 := by
      rw [div_pow, eq_div_iff (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero hr0) hs0))]
      linear_combination 9 * r ^ 2 * (x₀ + 5) * hs - 9 * e₀ - 9 * (x₀ ^ 2 - 25) * hr
    have r3 := sq_of_mul lm hV
      (div_ne_zero (mul_ne_zero (by norm_num) hy₀) (mul_ne_zero (mul_ne_zero two_ne_zero hr0) hs0))
    set ρ₁ := (L * (0 - x₀) + y₀) / (5 * r / 2)
    set ρ₂ := (L * (5 - x₀) + y₀) / (5 * s / 2)
    set ρ₃ := (L * (-5 - x₀) + y₀) / (3 * y₀ / (2 * r * s))
    have hρ : (ρ₁ * ρ₂ * ρ₃) ^ 2 = yQ ^ 2 := by
      calc (ρ₁ * ρ₂ * ρ₃) ^ 2 = ρ₁ ^ 2 * ρ₂ ^ 2 * ρ₃ ^ 2 := by ring
        _ = (xQ - 0) * (xQ - 5) * (xQ - -5) := by rw [← r1, ← r2, ← r3]
        _ = yQ ^ 2 := by linear_combination -eQ'
    have hS : HtOK (T + S1) := by
      rcases hT4 with rfl | rfl | rfl | rfl
      · rw [zero_add]; exact htok_S1
      · rw [add_comm, S1_T1]; exact htok_P
      · rw [add_comm, S1_T2]; exact htok_S2
      · rw [add_comm, S1_T3]; exact htok_S3
    have hRep : Rep (T + S1) := Or.inr (by rw [add_comm T S1, add_tors_twice hTT, S1_S1])
    have eS : Point.some x y h + (T + S1) = Point.some xQ yQ hQ := by
      rw [← add_assoc, eT]; simp only [S1, mk]; rw [eQ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hρ with hp | hp
    · obtain ⟨x', y', h', e', hy'⟩ := halve hQ (r₁ := ρ₁) (r₂ := ρ₂) (r₃ := ρ₃)
        (by linear_combination -r1) (by linear_combination -r2) (by linear_combination -r3) hp
      exact key _ hS hRep x' y' h' hy' (by rw [eS, e'])
    · obtain ⟨x', y', h', e', hy'⟩ := halve hQ (r₁ := -ρ₁) (r₂ := ρ₂) (r₃ := ρ₃)
        (by linear_combination -r1) (by linear_combination -r2) (by linear_combination -r3)
        (by rw [neg_mul, neg_mul, hp, neg_neg])
      exact key _ hS hRep x' y' h' hy' (by rw [eS, e'])

end TDLean.Millennium.BSD.E8
