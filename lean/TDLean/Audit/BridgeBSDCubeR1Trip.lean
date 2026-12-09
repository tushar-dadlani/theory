import TDLean.Audit.BridgeBSDCubeR1Kum

/-!
# `x³ + y³ = p`: a point of trivial class is a triple (classical)

For a prime `p ≠ 2` and an affine point `R = (X, Y)` of `Ecs p` with `Y + 12p√−3 = γ³`
(`ClsX ξ p Y 0`, any base `ξ`), **`cls_zero_trip`**: `R = 3Q` for some rational point `Q`. This is the second
descent: the kernel of `κ` is `3E(ℚ)`.

* `trip_xy`: for `x³ + y³ = p` (`xy(x − y) ≠ 0`) and `Q = (12p/(x + y), 36p(x − y)/(x + y))`,
  `3Q = (a² + 3b², a³ − 9ab²)` with `a = (y³ − x³)/(xy)`, `b = −p/(xy)` (mathlib's group law,
  doubling then a chord);
* `lemA`: rationals `u + v + w = 0` with `uvw = −8p` have one of `u/v`, `v/w`, `w/u` a rational
  cube (reduce `u/v = U/V`, `UV(U + V)` is `p` times a cube, the three factors are pairwise
  coprime, `int_cube`);
* `γ = a + b√−3` with `γ³ = Y + δ` has `b(a² − b²) = 4p`; the three cube roots `ωʲγ` permute
  `(a − b, −(a + b), 2b)` cyclically, so one of them has `(a − b)/(a + b) = s³`, and then
  `x = s(a + b)/2`, `y = −s²(a + b)/2` is a point of `x³ + y³ = p` with `3Q = R`.

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeR1Alg

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Audit.BSDSMinimal
open TDLean.Audit.BridgeBSDCubeRank (Ecs)
open TDLean.Millennium.BSD.CS (Cop int_cube)

/-! ## Non-cubes -/

theorem not_cube_of_val {q : ℕ} [Fact q.Prime] {c : ℚ} (hc : c ≠ 0)
    (hv : padicValRat q c % 3 ≠ 0) (r : ℚ) : r ^ 3 ≠ c := by
  intro h
  have hr : r ≠ 0 := by rintro rfl; apply hc; rw [← h]; ring
  rw [← h, padicValRat.pow hr] at hv
  push_cast at hv; omega

theorem val_p_mul {q : ℕ} [hq : Fact q.Prime] (k : ℕ) (hk : ¬ q ∣ k) :
    padicValRat q ((k : ℚ) * q) = 1 := by
  have hk0 : (k : ℚ) ≠ 0 := by
    have : k ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
    exact_mod_cast this
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  rw [padicValRat.mul hk0 hq0, padicValRat.self hq.out.one_lt, padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd hk]
  rfl

theorem not_cube_kp {q : ℕ} [hq : Fact q.Prime] (k : ℕ) (hk : ¬ q ∣ k) (r : ℚ) :
    r ^ 3 ≠ (k : ℚ) * q := by
  have hk0 : (k : ℚ) ≠ 0 := by
    have : k ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
    exact_mod_cast this
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  exact not_cube_of_val (mul_ne_zero hk0 hq0) (by rw [val_p_mul k hk]; norm_num) r

/-! ## The tripling formula in cube-sum coordinates -/

theorem ns_W {p : ℕ} (hp : p ≠ 0) {x y : ℚ} (hxy : (p : ℚ) = x ^ 3 + y ^ 3) (hs : x + y ≠ 0) :
    (Ecs p).toAffine.Nonsingular (12 * p / (x + y)) (36 * p * (x - y) / (x + y)) := by
  apply nsC hp
  rw [hxy]; field_simp; ring

theorem trip_xy {p : ℕ} (hp : p ≠ 0) {x y : ℚ} (hxy : (p : ℚ) = x ^ 3 + y ^ 3) (hx : x ≠ 0)
    (hy : y ≠ 0) (hne : x ≠ y) :
    ∃ (hs : x + y ≠ 0) (h3 : (Ecs p).toAffine.Nonsingular
      (((y ^ 3 - x ^ 3) ^ 2 + 3 * (p : ℚ) ^ 2) / (x * y) ^ 2)
      (((y ^ 3 - x ^ 3) ^ 3 - 9 * (y ^ 3 - x ^ 3) * (p : ℚ) ^ 2) / (x * y) ^ 3)),
      Point.some _ _ (ns_W hp hxy hs) + Point.some _ _ (ns_W hp hxy hs) +
        Point.some _ _ (ns_W hp hxy hs) = Point.some _ _ h3 := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hs : x + y ≠ 0 := by
    intro h0; apply hp'; rw [hxy, show y = -x by linear_combination h0]; ring
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hq : x ^ 2 + x * y + y ^ 2 ≠ 0 := by
    intro h0; apply hx; nlinarith [sq_nonneg (x + 2 * y), sq_nonneg x, sq_nonneg y]
  refine ⟨hs, nsC hp (by rw [hxy]; field_simp; ring), ?_⟩
  set h1 := ns_W hp hxy hs
  set X1 := 12 * (p : ℚ) / (x + y)
  set Y1 := 36 * (p : ℚ) * (x - y) / (x + y)
  have hY1 : Y1 ≠ 0 := by simp only [Y1]; exact div_ne_zero (mul_ne_zero (by positivity) hd) hs
  -- doubling
  have hne1 : Y1 ≠ (Ecs p).toAffine.negY X1 Y1 := by
    simp only [negY, Ecs, EQ]; intro h'; apply hY1; linear_combination h' / 2
  have hsl : (Ecs p).toAffine.slope X1 X1 Y1 Y1 = 3 * X1 ^ 2 / (2 * Y1) := by
    rw [slope_of_Y_ne rfl hne1]; simp only [negY, Ecs, EQ]; congr 1 <;> ring
  set X2 := 12 * (p : ℚ) * (x ^ 2 + x * y + y ^ 2) / ((x - y) ^ 2 * (x + y))
  set Y2 := -(36 * (p : ℚ) * (x ^ 4 + 2 * x ^ 3 * y + 2 * x * y ^ 3 + y ^ 4) /
    ((x - y) ^ 3 * (x + y)))
  have eX2 : (Ecs p).toAffine.addX X1 X1 (3 * X1 ^ 2 / (2 * Y1)) = X2 := by
    simp only [addX, Ecs, EQ, X1, Y1, X2]; rw [hxy]; field_simp; ring
  have eY2 : (Ecs p).toAffine.addY X1 X1 Y1 (3 * X1 ^ 2 / (2 * Y1)) = Y2 := by
    simp only [addY, negY, negAddY, addX, Ecs, EQ, X1, Y1, Y2]; rw [hxy]; field_simp; ring
  have h2 : (Ecs p).toAffine.Nonsingular X2 Y2 := by
    apply nsC hp; simp only [X2, Y2]; rw [hxy]; field_simp; ring
  have edbl : Point.some X1 Y1 h1 + Point.some X1 Y1 h1 = Point.some X2 Y2 h2 := by
    rw [Point.add_self_of_Y_ne hne1]
    simp only [Point.some.injEq]; rw [hsl]; exact ⟨eX2, eY2⟩
  rw [edbl]
  -- the chord through `2Q` and `Q`
  have hX : X2 ≠ X1 := by
    intro h0
    have : X2 - X1 = 36 * (p : ℚ) * x * y / ((x - y) ^ 2 * (x + y)) := by
      simp only [X1, X2]; field_simp; ring
    rw [h0, sub_self] at this
    have h00 : 36 * (p : ℚ) * x * y / ((x - y) ^ 2 * (x + y)) ≠ 0 := by
      apply div_ne_zero
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp') hx) hy
      · exact mul_ne_zero (pow_ne_zero _ hd) hs
    exact h00 this.symm
  rw [Point.add_of_X_ne hX]
  simp only [Point.some.injEq]
  have hX' : X2 - X1 ≠ 0 := sub_ne_zero.mpr hX
  set M := -(2 * (x ^ 4 - x ^ 3 * y + 3 * x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4)) /
    ((x - y) * x * y)
  have hM : (Y2 - Y1) / (X2 - X1) = M := by
    rw [div_eq_iff hX']
    simp only [M, X1, Y1, X2, Y2]; field_simp; ring
  rw [slope_of_X_ne hX, hM]
  constructor
  · simp only [addX, Ecs, EQ, X1, X2, M]; rw [hxy]; field_simp; ring
  · simp only [addY, negY, negAddY, addX, Ecs, EQ, X1, X2, Y2, M]; rw [hxy]; field_simp; ring

/-! ## The second descent over `ℤ` -/

theorem cop_of_isCop {a b : ℤ} (h : IsCoprime a b) : Cop a b := by
  obtain ⟨s, t, e⟩ := h; exact ⟨s, t, e⟩

theorem dvd_two_of_cube_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {m : ℤ}
    (h : m ^ 3 ∣ 8 * (p : ℤ)) : m ∣ 2 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases hpm : (p : ℤ) ∣ m
  · exfalso
    obtain ⟨k, rfl⟩ := hpm
    have h1 : (p : ℤ) * ((p : ℤ) * k ^ 3 * p) ∣ (p : ℤ) * 8 := by
      rw [show (p : ℤ) * ((p : ℤ) * k ^ 3 * p) = ((p : ℤ) * k) ^ 3 by ring, mul_comm (p : ℤ) 8]
      exact h
    have h2 := (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp h1
    have h3 : (p : ℤ) ^ 2 ∣ 8 := dvd_trans ⟨k ^ 3, by ring⟩ h2
    have h4 := Int.le_of_dvd (by norm_num) h3
    have : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    nlinarith
  · have hc : IsCoprime m (p : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.Coprime m.natAbs p := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
        intro hd; exact hpm (Int.ofNat_dvd_left.mpr hd)
      simpa [Int.gcd] using this
    have h8 : m ^ 3 ∣ 8 := (hc.pow_left).dvd_of_dvd_mul_right h
    have hm0 : m ≠ 0 := by rintro rfl; norm_num at h8
    have hab : |m| ^ 3 ≤ 8 := by
      have := Int.le_of_dvd (by norm_num) ((abs_dvd _ _).mpr h8)
      rwa [abs_pow] at this
    have hm2 : |m| ≤ 2 := by
      by_contra hc'; push_neg at hc'
      have : (3 : ℤ) ^ 3 ≤ |m| ^ 3 := pow_le_pow_left₀ (by norm_num) (by omega) 3
      omega
    have : -2 ≤ m ∧ m ≤ 2 := abs_le.mp hm2
    obtain ⟨hl, hu⟩ := this
    interval_cases m <;> first | (exact absurd rfl hm0) | decide

/-- **Lemma A**: one of the three cyclic ratios is a rational cube. -/
theorem lemA {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u v w : ℚ} (hs : u + v + w = 0)
    (hm : u * v * w = -(8 * (p : ℚ))) :
    (∃ r : ℚ, u = r ^ 3 * v) ∨ (∃ r : ℚ, v = r ^ 3 * w) ∨ (∃ r : ℚ, w = r ^ 3 * u) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h8 : u * v * w ≠ 0 := by rw [hm]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hp0)
  have hu : u ≠ 0 := by intro h0; apply h8; rw [h0]; ring
  have hv : v ≠ 0 := by intro h0; apply h8; rw [h0]; ring
  have hw : w ≠ 0 := by intro h0; apply h8; rw [h0]; ring
  have hwuv : w = -(u + v) := by linear_combination hs
  set t : ℚ := u / v with ht
  set U : ℤ := t.num
  set V : ℤ := (t.den : ℤ)
  have hV : (0 : ℤ) < V := by simp only [V]; exact_mod_cast t.den_pos
  have hV' : (V : ℚ) ≠ 0 := by exact_mod_cast hV.ne'
  have htUV : t = (U : ℚ) / V := (Rat.num_div_den t).symm
  have hcop : IsCoprime U V := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, U, V] using t.reduced
  have ht0 : t ≠ 0 := div_ne_zero hu hv
  have hU0 : U ≠ 0 := Rat.num_ne_zero.mpr ht0
  have huv : u = t * v := by rw [ht]; field_simp
  have hUV0 : (U : ℚ) + V ≠ 0 := by
    intro h0
    have : t = -1 := by rw [htUV]; field_simp; linear_combination h0
    apply hw; rw [hwuv, huv, this]; ring
  set lam : ℚ := v / V
  have ht2 : t * (t + 1) * (V : ℚ) ^ 2 = U * (U + V) := by rw [htUV]; field_simp
  have e1 : u * v * w = -(t * (t + 1) * v ^ 3) := by rw [hwuv, huv]; ring
  have e2 : (U : ℚ) * (U + V) * v ^ 3 = 8 * p * (V : ℚ) ^ 2 := by
    linear_combination (-v ^ 3) * ht2 + (V : ℚ) ^ 2 * e1 - (V : ℚ) ^ 2 * hm
  have key : (U : ℚ) * V * (U + V) * lam ^ 3 = 8 * p := by
    have : (U : ℚ) * V * (U + V) * lam ^ 3 = ((U : ℚ) * (U + V) * v ^ 3) / (V : ℚ) ^ 2 := by
      simp only [lam]; field_simp
    rw [this, e2]; field_simp
  set m : ℤ := lam.num
  set n : ℤ := (lam.den : ℤ)
  have hn : (0 : ℤ) < n := by simp only [n]; exact_mod_cast lam.den_pos
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlam : lam = (m : ℚ) / n := (Rat.num_div_den lam).symm
  have hmn : IsCoprime m n := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd, m, n] using lam.reduced
  set P : ℤ := U * V * (U + V)
  have keyZ : P * m ^ 3 = 8 * p * n ^ 3 := by
    have : ((P * m ^ 3 : ℤ) : ℚ) = ((8 * p * n ^ 3 : ℤ) : ℚ) := by
      push_cast
      calc (P : ℚ) * (m : ℚ) ^ 3
          = ((U : ℚ) * V * (U + V) * lam ^ 3) * (n : ℚ) ^ 3 := by
            simp only [P]; push_cast; rw [hlam]; field_simp
        _ = 8 * p * (n : ℚ) ^ 3 := by rw [key]
    exact_mod_cast this
  have hm3 : m ^ 3 ∣ 8 * (p : ℤ) := by
    have : m ^ 3 ∣ 8 * p * n ^ 3 := ⟨P, by rw [← keyZ]; ring⟩
    exact (hmn.pow).dvd_of_dvd_mul_right this
  obtain ⟨e, he⟩ := dvd_two_of_cube_dvd hp hp2 hm3
  have hm0 : m ≠ 0 := by rintro h0; rw [h0] at he; norm_num at he
  have hPN : P = p * (n * e) ^ 3 := by
    have h1 : m ^ 3 * P = m ^ 3 * (p * (n * e) ^ 3) := by
      rw [mul_comm, keyZ, show (8 : ℤ) = 2 ^ 3 by norm_num, he]; ring
    exact mul_left_cancel₀ (pow_ne_zero 3 hm0) h1
  set N : ℤ := n * e
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpP : (p : ℤ) ∣ U * V * (U + V) := ⟨N ^ 3, hPN⟩
  have cUV := hcop
  have cUW : IsCoprime U (U + V) := by
    have := hcop.add_mul_left_right 1; rwa [mul_one, add_comm] at this
  have cVW : IsCoprime V (U + V) := by
    have := hcop.symm.add_mul_left_right 1; rwa [mul_one] at this
  have hp0Z : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases hp'.dvd_or_dvd hpP with h12 | h3
  · rcases hp'.dvd_or_dvd h12 with h1 | h2
    · -- `p ∣ U`: `V` and `U + V` are cubes, `w/v` is a cube
      obtain ⟨K, hK⟩ := h1
      have hKV : K * V * (U + V) = N ^ 3 := by
        apply mul_left_cancel₀ hp0Z; rw [← hPN]; simp only [P]; rw [hK]; ring
      have cKU : IsCoprime V K := cUV.symm.of_isCoprime_of_dvd_right ⟨p, by rw [hK]; ring⟩
      have cKW : IsCoprime (U + V) K := cUW.symm.of_isCoprime_of_dvd_right ⟨p, by rw [hK]; ring⟩
      obtain ⟨h, hh⟩ := int_cube (show V * (K * (U + V)) = N ^ 3 by rw [← hKV]; ring)
        (cop_of_isCop (cKU.mul_right cVW))
      obtain ⟨k, hk⟩ := int_cube (show (U + V) * (K * V) = N ^ 3 by rw [← hKV]; ring)
        (cop_of_isCop (cKW.mul_right cVW.symm))
      right; left
      have hk0 : (k : ℚ) ≠ 0 := by
        intro h0; apply hUV0; have : ((U + V : ℤ) : ℚ) = (k : ℚ) ^ 3 := by rw [hk]; push_cast; ring
        push_cast at this; rw [this, h0]; ring
      refine ⟨-(h : ℚ) / k, ?_⟩
      have eV : (V : ℚ) = (h : ℚ) ^ 3 := by rw [hh]; push_cast; ring
      have eW : (U : ℚ) + V = (k : ℚ) ^ 3 := by
        have : ((U + V : ℤ) : ℚ) = (k : ℚ) ^ 3 := by rw [hk]; push_cast; ring
        push_cast at this; exact this
      have hh0 : (h : ℚ) ≠ 0 := by intro h0; apply hV'; rw [eV, h0]; ring
      have e3 : (U : ℚ) / V * v + v = (k : ℚ) ^ 3 / (h : ℚ) ^ 3 * v := by
        rw [← eW, ← eV]; field_simp
      rw [hwuv, huv, htUV, e3]
      field_simp
    · -- `p ∣ V`: `U` and `U + V` are cubes, `w/u` is a cube
      obtain ⟨K, hK⟩ := h2
      have hKV : U * K * (U + V) = N ^ 3 := by
        apply mul_left_cancel₀ hp0Z; rw [← hPN]; simp only [P]; rw [hK]; ring
      have cUK : IsCoprime U K := cUV.of_isCoprime_of_dvd_right ⟨p, by rw [hK]; ring⟩
      have cWK : IsCoprime (U + V) K := cVW.symm.of_isCoprime_of_dvd_right ⟨p, by rw [hK]; ring⟩
      obtain ⟨g, hg⟩ := int_cube (show U * (K * (U + V)) = N ^ 3 by rw [← hKV]; ring)
        (cop_of_isCop (cUK.mul_right cUW))
      obtain ⟨k, hk⟩ := int_cube (show (U + V) * (U * K) = N ^ 3 by rw [← hKV]; ring)
        (cop_of_isCop (cUW.symm.mul_right cWK))
      right; right
      have hg0 : (g : ℚ) ≠ 0 := by
        intro h0; apply hU0; rw [hg]; exact_mod_cast (show (g : ℚ) ^ 3 = 0 by rw [h0]; ring)
      refine ⟨-(k : ℚ) / g, ?_⟩
      have eU : (U : ℚ) = (g : ℚ) ^ 3 := by rw [hg]; push_cast; ring
      have eW : (U : ℚ) + V = (k : ℚ) ^ 3 := by
        have : ((U + V : ℤ) : ℚ) = (k : ℚ) ^ 3 := by rw [hk]; push_cast; ring
        push_cast at this; exact this
      have e3 : (U : ℚ) / V * v + v = ((U : ℚ) + V) / V * v := by field_simp
      rw [hwuv, huv, htUV, e3, eW, eU]
      field_simp
  · -- `p ∣ U + V`: `U`, `V` are cubes, `u/v` is a cube
    obtain ⟨K, hK⟩ := h3
    have hKV : U * V * K = N ^ 3 := by
      apply mul_left_cancel₀ hp0Z; rw [← hPN]; simp only [P]; rw [hK]; ring
    have cUK : IsCoprime U K := cUW.of_isCoprime_of_dvd_right ⟨p, by rw [hK]; ring⟩
    have cVK : IsCoprime V K := cVW.of_isCoprime_of_dvd_right ⟨p, by rw [hK]; ring⟩
    obtain ⟨g, hg⟩ := int_cube (show U * (V * K) = N ^ 3 by rw [← hKV]; ring)
      (cop_of_isCop (cUV.mul_right cUK))
    obtain ⟨h, hh⟩ := int_cube (show V * (U * K) = N ^ 3 by rw [← hKV]; ring)
      (cop_of_isCop (cUV.symm.mul_right cVK))
    left
    have hh0 : (h : ℚ) ≠ 0 := by
      intro h0; apply hV'; rw [hh]; push_cast; rw [h0]; ring
    refine ⟨(g : ℚ) / h, ?_⟩
    have eU : (U : ℚ) = (g : ℚ) ^ 3 := by rw [hg]; push_cast; ring
    have eV : (V : ℚ) = (h : ℚ) ^ 3 := by rw [hh]; push_cast; ring
    rw [huv, htUV, eU, eV]
    field_simp

/-! ## Assembly -/

/-- From `(a − b) = s³(a + b)` and `b(a² − b²) = 4p`: the point `(a² + 3b², a³ − 9ab²)` is a
triple. -/
theorem trip_of_ab {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a b s : ℚ}
    (hb : b * (a ^ 2 - b ^ 2) = 4 * p) (hsab : a - b = s ^ 3 * (a + b))
    (h : (Ecs p).toAffine.Nonsingular (a ^ 2 + 3 * b ^ 2) (a ^ 3 - 9 * a * b ^ 2)) :
    ∃ Q : PtC p, Q + Q + Q = Point.some _ _ h := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  set c := a + b with hc
  have ha : a = c * (1 + s ^ 3) / 2 := by linear_combination hsab / 2
  have hb' : b = c * (1 - s ^ 3) / 2 := by linear_combination -hsab / 2
  have hP : (p : ℚ) = c ^ 3 * s ^ 3 * (1 - s ^ 3) / 8 := by
    rw [ha, hb'] at hb; linear_combination -hb / 4
  have hc0 : c ≠ 0 := by intro h0; apply hp'; rw [hP, h0]; ring
  have hs0 : s ≠ 0 := by intro h0; apply hp'; rw [hP, h0]; ring
  set x := s * c / 2
  set y := -(s ^ 2 * c / 2)
  have hxy : (p : ℚ) = x ^ 3 + y ^ 3 := by rw [hP]; ring
  have hx : x ≠ 0 := by simp only [x]; exact div_ne_zero (mul_ne_zero hs0 hc0) (by norm_num)
  have hy : y ≠ 0 := by
    simp only [y]; exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero _ hs0) hc0)
      (by norm_num))
  have hne : x ≠ y := by
    intro e
    have hs1 : s = -1 := by
      have : s * c * (s + 1) = 0 := by simp only [x, y] at e; linear_combination 2 * e
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 (mul_ne_zero hs0 hc0)
      · linear_combination h0
    -- then `a = 0` and `−b³ = 4p`
    have ha0 : a = 0 := by rw [ha, hs1]; ring
    have hb3 : (-b) ^ 3 = (4 : ℕ) * (p : ℚ) := by
      rw [ha0] at hb; push_cast; linear_combination hb
    exact not_cube_kp 4 (by
      intro hd
      have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num; exact hd)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)) (-b) hb3
  obtain ⟨hs, h3, e3⟩ := trip_xy hp0 hxy hx hy hne
  refine ⟨_, e3.trans ?_⟩
  simp only [Point.some.injEq]
  constructor
  · rw [ha, hb', hP]; simp only [x, y]; field_simp; ring
  · rw [ha, hb', hP]; simp only [x, y]; field_simp; ring

/-- **The kernel of `κ` is `3E(ℚ)`**: a point of trivial class is a triple. -/
theorem cls_zero_trip {xi : KQ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {X Y : ℚ}
    (h : (Ecs p).toAffine.Nonsingular X Y) (hc : ClsX xi p Y 0) :
    ∃ Q : PtC p, Q + Q + Q = Point.some X Y h := by
  obtain ⟨g, hg⟩ := hc
  rw [pow_zero, one_mul] at hg
  set a := g.re
  set b := g.im
  have hre := congrArg QuadraticAlgebra.re hg
  have him := congrArg QuadraticAlgebra.im hg
  simp only [kap, pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul] at hre him
  have hY : Y = a ^ 3 - 9 * a * b ^ 2 := by simp only [a, b]; linear_combination hre
  have hb : b * (a ^ 2 - b ^ 2) = 4 * p := by simp only [a, b]; linear_combination -him / 3
  have e := eqn_of_nsC h
  have hX : X = a ^ 2 + 3 * b ^ 2 := by
    have : X ^ 3 = (a ^ 2 + 3 * b ^ 2) ^ 3 := by
      have : X ^ 3 = Y ^ 2 + 432 * (p : ℚ) ^ 2 := by linear_combination -e
      rw [this, hY]
      have hp4 : (p : ℚ) = b * (a ^ 2 - b ^ 2) / 4 := by linear_combination -hb / 4
      rw [hp4]; ring
    exact (Odd.pow_inj (by decide)).mp this
  -- the three cube roots
  have key : ∀ a' b' : ℚ, b' * (a' ^ 2 - b' ^ 2) = 4 * p → a' ^ 2 + 3 * b' ^ 2 = X →
      a' ^ 3 - 9 * a' * b' ^ 2 = Y → ∀ s : ℚ, a' - b' = s ^ 3 * (a' + b') →
      ∃ Q : PtC p, Q + Q + Q = Point.some X Y h := by
    intro a' b' h1 h2 h3 s hs
    subst h2 h3
    exact trip_of_ab hp hp2 h1 hs h
  rcases lemA hp hp2 (u := a - b) (v := -(a + b)) (w := 2 * b) (by ring)
    (by linear_combination -2 * hb) with ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r, hr⟩
  · exact key a b hb hX.symm hY.symm (-r) (by rw [hr]; ring)
  · -- rotate by `ω`
    refine key (-(a + 3 * b) / 2) ((a - b) / 2) (by linear_combination hb)
      (by rw [hX]; ring) (by rw [hY]; ring) (-r) ?_
    linear_combination hr
  · -- rotate by `ω²`
    refine key (-(a - 3 * b) / 2) (-(a + b) / 2) (by linear_combination hb)
      (by rw [hX]; ring) (by rw [hY]; ring) (-r) ?_
    linear_combination hr

end TDLean.Audit.BridgeBSDCubeR1Alg

/-- info: 'TDLean.Audit.BridgeBSDCubeR1Alg.cls_zero_trip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR1Alg.cls_zero_trip
