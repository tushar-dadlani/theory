import TDLean.Audit.BridgeBSDCubeMWHt

/-!
# Naive height on `Y² = X³ − 432p²`: the tripling lower bound (classical)

For a prime `p ≠ 2, 3` and `D = −432p²`:

* `trip_x`: `x(3Q) = φ₃(x)/ψ₃(x)²` with `φ₃ = x⁹ − 96Dx⁶ + 48D²x³ + 64D³`, `ψ₃ = 3x⁴ + 12Dx ≠ 0`
  (no `2`- or `3`-torsion: `432p²` and `1728p²` are not rational cubes);
* `res_bound`: homogenised (`x = a/b` coprime), `Φ(a, b)/M(a, b)` with `M = bΨ²`, and the two
  resultant certificates
  `F₁Φ + G₁M = 243 a¹⁷`, `F₂Φ + G₂M = 124416 D⁵ b¹⁷` (`scripts/explore/cubesum/mw_heights.py`):
  the cancellation in `Φ/M` divides `243 · 124416 D⁵`, so `max(|a|, b)⁹ ≤ C · H(x(3Q))`;
* **`ht_trip`**: `ht Q ⁹ ≤ C · ht (3Q)`.

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeMW

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Audit.BSDSMinimal
open TDLean.Audit.BridgeBSDCubeRank (Ecs)
open TDLean.Audit.BridgeBSDCubeR1Alg

variable {p : ℕ}

/-! ## No `2`- or `3`-torsion -/

theorem not_cube_kp2 {q : ℕ} [hq : Fact q.Prime] (k : ℕ) (hk : ¬ q ∣ k) (r : ℚ) :
    r ^ 3 ≠ (k : ℚ) * (q : ℚ) ^ 2 := by
  have hk0 : (k : ℚ) ≠ 0 := by
    have : k ≠ 0 := by rintro rfl; exact hk (dvd_zero _)
    exact_mod_cast this
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  refine not_cube_of_val (q := q) (mul_ne_zero hk0 (pow_ne_zero 2 hq0)) ?_ r
  rw [padicValRat.mul hk0 (pow_ne_zero 2 hq0), padicValRat.pow hq0,
    padicValRat.self hq.out.one_lt, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hk]
  norm_num

theorem not_dvd_23 (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (i j : ℕ) : ¬ p ∣ 2 ^ i * 3 ^ j := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h'))
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h'))

theorem y_ne_zero (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) {x y : ℚ}
    (e : y ^ 2 = x ^ 3 - 432 * (p : ℚ) ^ 2) : y ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rintro rfl
  exact not_cube_kp2 (q := p) 432 (by simpa using not_dvd_23 hp h2 h3 4 3) x
    (by push_cast; linear_combination -e)

theorem psi3_ne (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) {x y : ℚ}
    (e : y ^ 2 = x ^ 3 - 432 * (p : ℚ) ^ 2) :
    3 * x ^ 4 + 12 * (-432 * (p : ℚ) ^ 2) * x ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hx := x_ne_zeroC hp.ne_zero e
  intro h0
  have : x ^ 3 = (1728 : ℕ) * (p : ℚ) ^ 2 := by
    have h1 : 3 * x * (x ^ 3 - 1728 * (p : ℚ) ^ 2) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp h1 with h1 | h1
    · exact absurd (by linarith : x = 0) hx
    · push_cast; linarith
  exact not_cube_kp2 (q := p) 1728 (by simpa using not_dvd_23 hp h2 h3 6 3) x this

/-! ## The tripling formula -/

theorem dblE {x y : ℚ} (h : (Ecs p).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ h₂, Point.some x y h + Point.some x y h =
      Point.some ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)
        (-(3 * x ^ 2 / (2 * y) * ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x - x) + y)) h₂ := by
  have hne : y ≠ (Ecs p).toAffine.negY x y := by
    simp only [negY, Ecs, EQ]; intro h'; apply hy; linear_combination h' / 2
  have hs : (Ecs p).toAffine.slope x x y y = 3 * x ^ 2 / (2 * y) := by
    rw [slope_of_Y_ne rfl hne]; simp only [negY, Ecs, EQ]; congr 1 <;> ring
  rw [Point.add_self_of_Y_ne hne]
  generalize_proofs hN
  exact some_congrC hN (by simp only [addX]; rw [hs]; simp only [Ecs, EQ]; ring)
    (by simp only [addY, negY, negAddY, addX]; rw [hs]; simp only [Ecs, EQ]; ring)

theorem trip_x (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) {x y : ℚ}
    (h : (Ecs p).toAffine.Nonsingular x y) :
    ∃ y₃ h₃, Point.some x y h + Point.some x y h + Point.some x y h =
      Point.some ((x ^ 9 - 96 * (-432 * (p : ℚ) ^ 2) * x ^ 6 + 48 * (-432 * (p : ℚ) ^ 2) ^ 2 * x ^ 3
          + 64 * (-432 * (p : ℚ) ^ 2) ^ 3) / (3 * x ^ 4 + 12 * (-432 * (p : ℚ) ^ 2) * x) ^ 2)
        y₃ h₃ := by
  have e := eqn_of_nsC h
  have hy := y_ne_zero hp h2 h3 e
  have hψ := psi3_ne hp h2 h3 e
  set D : ℚ := -432 * (p : ℚ) ^ 2 with hD
  set E := x ^ 3 + D with hEdef
  have hE : y ^ 2 = E := by rw [e, hEdef, hD]; ring
  have hE0 : E ≠ 0 := by rw [← hE]; exact pow_ne_zero 2 hy
  obtain ⟨h₂, e₂⟩ := dblE h hy
  rw [e₂]
  set L := 3 * x ^ 2 / (2 * y) with hL
  set x2 := L ^ 2 - 2 * x with hx2
  set y2 := -(L * (x2 - x) + y) with hy2
  have hL2 : L ^ 2 = 9 * x ^ 4 / (4 * E) := by
    rw [hL, div_pow, mul_pow, mul_pow, hE]; ring
  have hLy : L * y = 3 * x ^ 2 / 2 := by rw [hL]; field_simp
  have hd : x2 - x = -(3 * x ^ 4 + 12 * D * x) / (4 * E) := by
    rw [hx2, hL2]; field_simp; rw [hEdef]; ring
  have hd0 : x2 - x ≠ 0 := by
    rw [hd]; exact div_ne_zero (neg_ne_zero.mpr hψ) (mul_ne_zero (by norm_num) hE0)
  have hx2x : x2 ≠ x := sub_ne_zero.mp hd0
  have hlam : (y2 - y) / (x2 - x) = -L - 2 * y / (x2 - x) := by
    rw [hy2]; field_simp; ring
  have hx3 : ((y2 - y) / (x2 - x)) ^ 2 - x2 - x =
      (x ^ 9 - 96 * D * x ^ 6 + 48 * D ^ 2 * x ^ 3 + 64 * D ^ 3) / (3 * x ^ 4 + 12 * D * x) ^ 2 := by
    have : ((y2 - y) / (x2 - x)) ^ 2 - x2 - x
        = L ^ 2 + 4 * (L * y) / (x2 - x) + 4 * y ^ 2 / (x2 - x) ^ 2 - x2 - x := by
      rw [hlam]; field_simp; ring
    rw [this, hLy, hE, hd, hx2, hL2]
    have hx0 : x ≠ 0 := x_ne_zeroC hp.ne_zero e
    have hψ1 : 3 * x ^ 3 + 12 * D ≠ 0 := by
      intro h0; apply hψ; linear_combination x * h0
    generalize hψg : 3 * x ^ 4 + 12 * D * x = ψ at hψ ⊢
    field_simp
    rw [← hψg, hEdef]
    ring
  rw [Point.add_of_X_ne hx2x]
  generalize_proofs hN
  obtain ⟨h', e'⟩ := some_congrC hN
    (x' := (x ^ 9 - 96 * D * x ^ 6 + 48 * D ^ 2 * x ^ 3 + 64 * D ^ 3) / (3 * x ^ 4 + 12 * D * x) ^ 2)
    (by simp only [addX]; rw [slope_of_X_ne hx2x]; simp only [Ecs, EQ]; rw [← hx3]; ring) rfl
  exact ⟨_, h', e'⟩

/-! ## The resultant bound -/

/-- `b⁹ φ₃(a/b)`. -/
def Phi (D a b : ℤ) : ℤ := a ^ 9 - 96 * D * a ^ 6 * b ^ 3 + 48 * D ^ 2 * a ^ 3 * b ^ 6 + 64 * D ^ 3 * b ^ 9

/-- `b⁹ ψ₃(a/b)²`. -/
def Mm (D a b : ℤ) : ℤ := 9 * a ^ 8 * b + 72 * D * a ^ 5 * b ^ 4 + 144 * D ^ 2 * a ^ 2 * b ^ 7

theorem tri_bound {c1 c2 c3 m1 m2 m3 K : ℤ} (h1 : |m1| ≤ K) (h2 : |m2| ≤ K) (h3 : |m3| ≤ K) :
    |c1 * m1 + c2 * m2 + c3 * m3| ≤ (|c1| + |c2| + |c3|) * K := by
  have s1 := abs_add_le (c1 * m1 + c2 * m2) (c3 * m3)
  have s2 := abs_add_le (c1 * m1) (c2 * m2)
  rw [abs_mul] at s1 s2
  rw [abs_mul] at s2
  have r1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c1)
  have r2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg c2)
  have r3 := mul_le_mul_of_nonneg_left h3 (abs_nonneg c3)
  nlinarith

theorem comb_bound {F G Φ M c1 c2 K X : ℤ} (hF : |F| ≤ c1 * X) (hG : |G| ≤ c2 * X)
    (hΦ : |Φ| ≤ K) (hM : |M| ≤ K) (hX : 0 ≤ X) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    |F * Φ + G * M| ≤ (c1 + c2) * X * K := by
  have s1 := abs_add_le (F * Φ) (G * M)
  rw [abs_mul, abs_mul] at s1
  have u1 := mul_le_mul hF hΦ (abs_nonneg _) (by positivity)
  have u2 := mul_le_mul hG hM (abs_nonneg _) (by positivity)
  have e : (c1 + c2) * X * K = c1 * X * K + c2 * X * K := by ring
  linarith

theorem res_bound (D : ℤ) (hD : D ≠ 0) : ∃ C : ℤ, ∀ a b : ℤ, 0 < b → IsCoprime a b →
    Mm D a b ≠ 0 → ∀ q : ℚ, q = (Phi D a b : ℚ) / (Mm D a b : ℚ) →
      (max |a| b) ^ 9 ≤ C * max |q.num| (q.den : ℤ) := by
  obtain ⟨K2, hK2d⟩ : ∃ K2 : ℤ, K2 = 124416 * D ^ 5 := ⟨_, rfl⟩
  obtain ⟨K0, hK0d⟩ : ∃ K0 : ℤ, K0 = 243 * K2 := ⟨_, rfl⟩
  have hK2 : K2 ≠ 0 := by rw [hK2d]; exact mul_ne_zero (by norm_num) (pow_ne_zero 5 hD)
  have hK0 : K0 ≠ 0 := by rw [hK0d]; exact mul_ne_zero (by norm_num) hK2
  obtain ⟨cF1, hcF1⟩ : ∃ c : ℤ, c = |(243 : ℤ)| + |1836 * D| + |3600 * D ^ 2| := ⟨_, rfl⟩
  obtain ⟨cG1, hcG1⟩ : ∃ c : ℤ, c = |2388 * D| + |-1216 * D ^ 2| + |-1600 * D ^ 3| := ⟨_, rfl⟩
  obtain ⟨cF2, hcF2⟩ : ∃ c : ℤ, c = |(135 : ℤ)| + |1044 * D| + |1944 * D ^ 2| := ⟨_, rfl⟩
  obtain ⟨cG2, hcG2⟩ : ∃ c : ℤ, c = |(-15 : ℤ)| + |1444 * D| + |-1112 * D ^ 2| := ⟨_, rfl⟩
  have pF1 : 0 ≤ cF1 := by rw [hcF1]; positivity
  have pG1 : 0 ≤ cG1 := by rw [hcG1]; positivity
  have pF2 : 0 ≤ cF2 := by rw [hcF2]; positivity
  have pG2 : 0 ≤ cG2 := by rw [hcG2]; positivity
  refine ⟨(cF1 + cG1 + cF2 + cG2) * |K0|, fun a b hb hab hM q hq => ?_⟩
  obtain ⟨H, hHd⟩ : ∃ H, H = max |a| b := ⟨_, rfl⟩
  obtain ⟨H3, hH3d⟩ : ∃ H3, H3 = max |q.num| (q.den : ℤ) := ⟨_, rfl⟩
  rw [← hHd, ← hH3d]
  have hd : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  have ha : |a| ≤ H := hHd ▸ le_max_left _ _
  have hbH : |b| ≤ H := by rw [abs_of_pos hb, hHd]; exact le_max_right _ _
  have hH1 : 1 ≤ H := by rw [hHd]; exact le_trans (by omega) (le_max_right |a| b)
  have hn3 : |q.num| ≤ H3 := hH3d ▸ le_max_left _ _
  have hd3 : |(q.den : ℤ)| ≤ H3 := by rw [abs_of_pos hd, hH3d]; exact le_max_right _ _
  have m8 : ∀ i j : ℕ, i + j = 8 → |a ^ i * b ^ j| ≤ H ^ 8 := fun i j hij => hij ▸ mono_le ha hbH i j
  -- the cancellation `r`
  have hqnd : (q.num : ℚ) / (q.den : ℤ) = (Phi D a b : ℚ) / (Mm D a b : ℚ) := by
    rw [← hq]; push_cast; exact Rat.num_div_den q
  have cross : q.num * Mm D a b = Phi D a b * q.den := by
    rw [div_eq_div_iff (by exact_mod_cast hd.ne') (by exact_mod_cast hM)] at hqnd
    exact_mod_cast hqnd
  have cop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd, Nat.coprime_comm] using q.reduced
  obtain ⟨r, hr⟩ : (q.den : ℤ) ∣ Mm D a b :=
    cop.dvd_of_dvd_mul_left ⟨Phi D a b, by linear_combination cross⟩
  have hΦ : Phi D a b = q.num * r := by
    have : (q.den : ℤ) * (q.num * r) = q.den * Phi D a b := by
      linear_combination (-q.num) * hr + cross
    exact (mul_left_cancel₀ hd.ne' this).symm
  have id1 : (243 * (a ^ 8 * b ^ 0) + 1836 * D * (a ^ 5 * b ^ 3) + 3600 * D ^ 2 * (a ^ 2 * b ^ 6)) *
      Phi D a b + (2388 * D * (a ^ 6 * b ^ 2) + -1216 * D ^ 2 * (a ^ 3 * b ^ 5) +
      -1600 * D ^ 3 * (a ^ 0 * b ^ 8)) * Mm D a b = 243 * a ^ 17 := by
    simp only [Phi, Mm]; ring
  have id2 : (135 * (a ^ 6 * b ^ 2) + 1044 * D * (a ^ 3 * b ^ 5) + 1944 * D ^ 2 * (a ^ 0 * b ^ 8)) *
      Phi D a b + (-15 * (a ^ 7 * b ^ 1) + 1444 * D * (a ^ 4 * b ^ 4) +
      -1112 * D ^ 2 * (a ^ 1 * b ^ 7)) * Mm D a b = K2 * b ^ 17 := by
    simp only [Phi, Mm, hK2d]; ring
  have hr1 : r ∣ 243 * a ^ 17 := by
    rw [← id1, hΦ, hr]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left r _) _)
      (dvd_mul_of_dvd_right (dvd_mul_left r _) _)
  have hr2 : r ∣ K2 * b ^ 17 := by
    rw [← id2, hΦ, hr]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left r _) _)
      (dvd_mul_of_dvd_right (dvd_mul_left r _) _)
  have hrK : r ∣ K0 := by
    obtain ⟨u, v, huv⟩ := hab.pow (m := 17) (n := 17)
    have : K0 = (K2 * u) * (243 * a ^ 17) + (243 * v) * (K2 * b ^ 17) := by
      rw [hK0d]; linear_combination (-(243 * K2)) * huv
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hr1 _) (dvd_mul_of_dvd_right hr2 _)
  have hrb : |r| ≤ |K0| := by
    have := Int.natAbs_le_of_dvd_ne_zero hrK hK0
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact_mod_cast this
  have hΦb : |Phi D a b| ≤ |K0| * H3 := by
    rw [hΦ, abs_mul, mul_comm]
    exact mul_le_mul hrb hn3 (abs_nonneg _) (abs_nonneg _)
  have hMb : |Mm D a b| ≤ |K0| * H3 := by
    rw [hr, abs_mul, mul_comm]
    exact mul_le_mul hrb hd3 (abs_nonneg _) (abs_nonneg _)
  have bF1 := tri_bound (c1 := 243) (c2 := 1836 * D) (c3 := 3600 * D ^ 2)
    (m8 8 0 rfl) (m8 5 3 rfl) (m8 2 6 rfl)
  have bG1 := tri_bound (c1 := 2388 * D) (c2 := -1216 * D ^ 2) (c3 := -1600 * D ^ 3)
    (m8 6 2 rfl) (m8 3 5 rfl) (m8 0 8 rfl)
  have bF2 := tri_bound (c1 := 135) (c2 := 1044 * D) (c3 := 1944 * D ^ 2)
    (m8 6 2 rfl) (m8 3 5 rfl) (m8 0 8 rfl)
  have bG2 := tri_bound (c1 := -15) (c2 := 1444 * D) (c3 := -1112 * D ^ 2)
    (m8 7 1 rfl) (m8 4 4 rfl) (m8 1 7 rfl)
  rw [← hcF1] at bF1
  rw [← hcG1] at bG1
  rw [← hcF2] at bF2
  rw [← hcG2] at bG2
  have hH8 : 0 ≤ H ^ 8 := by positivity
  have e1 := comb_bound bF1 bG1 hΦb hMb hH8 pF1 pG1
  rw [id1, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℤ) < 243)] at e1
  have e2 := comb_bound bF2 bG2 hΦb hMb hH8 pF2 pG2
  rw [id2, abs_mul, abs_of_pos (pow_pos hb 17)] at e2
  have hK2' : 1 ≤ |K2| := Int.one_le_abs hK2
  have X0 : 0 ≤ H ^ 8 * (|K0| * H3) := mul_nonneg hH8 (mul_nonneg (abs_nonneg _) (hn3.trans' (abs_nonneg _)))
  have geq : (cF1 + cG1 + cF2 + cG2) * |K0| * H3 * H ^ 8
      = (cF1 + cG1) * H ^ 8 * (|K0| * H3) + (cF2 + cG2) * H ^ 8 * (|K0| * H3) := by ring
  have n1 : 0 ≤ (cF1 + cG1) * H ^ 8 * (|K0| * H3) := by
    rw [mul_assoc]; exact mul_nonneg (by linarith) X0
  have n2 : 0 ≤ (cF2 + cG2) * H ^ 8 * (|K0| * H3) := by
    rw [mul_assoc]; exact mul_nonneg (by linarith) X0
  have h17 : H ^ 17 ≤ (cF1 + cG1 + cF2 + cG2) * |K0| * H3 * H ^ 8 := by
    rw [geq]
    rcases max_choice |a| b with hm | hm
    · rw [← hHd] at hm
      rw [show H ^ 17 = |a| ^ 17 by rw [hm]]
      have : 0 ≤ |a| ^ 17 := by positivity
      linarith
    · rw [← hHd] at hm
      rw [show H ^ 17 = b ^ 17 by rw [hm]]
      have : b ^ 17 ≤ |K2| * b ^ 17 := le_mul_of_one_le_left (pow_nonneg hb.le 17) hK2'
      linarith
  have hpos : 0 < H ^ 8 := by positivity
  have h' : H ^ 9 * H ^ 8 ≤ (cF1 + cG1 + cF2 + cG2) * |K0| * H3 * H ^ 8 := by
    rw [← pow_add]; exact h17
  have := le_of_mul_le_mul_right h' hpos
  linarith

/-- **The tripling bound**: `ht Q ⁹ ≤ C · ht (3Q)`. -/
theorem ht_trip (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    ∃ C : ℕ, ∀ Q : PtC p, ht Q ^ 9 ≤ C * ht (Q + Q + Q) := by
  set Dz : ℤ := -432 * (p : ℤ) ^ 2
  have hDz : Dz ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero))
  obtain ⟨C, hC⟩ := res_bound Dz hDz
  refine ⟨C.toNat + 1, fun Q => ?_⟩
  cases Q with
  | zero =>
    change ht (0 : PtC p) ^ 9 ≤ _ * ht ((0 : PtC p) + 0 + 0)
    (rw [add_zero, add_zero, ht_zero]) <;> omega
  | some x y h =>
    obtain ⟨y₃, h₃, e₃⟩ := trip_x hp h2 h3 h
    rw [e₃]
    set a := x.num
    set b : ℤ := (x.den : ℤ)
    have hb : 0 < b := by simp only [b]; exact_mod_cast x.den_pos
    have hxab : x = (a : ℚ) / b := (Rat.num_div_den x).symm
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hab : IsCoprime a b := by
      rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd, a, b] using x.reduced
    have hψ := psi3_ne hp h2 h3 (eqn_of_nsC h)
    have hMq : ((Mm Dz a b : ℤ) : ℚ) = b ^ 9 * (3 * x ^ 4 + 12 * (-432 * (p : ℚ) ^ 2) * x) ^ 2 := by
      simp only [Mm, Dz]; push_cast; rw [hxab]; field_simp; ring
    have hM : Mm Dz a b ≠ 0 := by
      intro h0
      have : (b : ℚ) ^ 9 * (3 * x ^ 4 + 12 * (-432 * (p : ℚ) ^ 2) * x) ^ 2 = 0 := by
        rw [← hMq, h0]; simp
      exact mul_ne_zero (pow_ne_zero 9 hb') (pow_ne_zero 2 hψ) this
    have hq : (x ^ 9 - 96 * (-432 * (p : ℚ) ^ 2) * x ^ 6 + 48 * (-432 * (p : ℚ) ^ 2) ^ 2 * x ^ 3
          + 64 * (-432 * (p : ℚ) ^ 2) ^ 3) / (3 * x ^ 4 + 12 * (-432 * (p : ℚ) ^ 2) * x) ^ 2
        = (Phi Dz a b : ℚ) / (Mm Dz a b : ℚ) := by
      rw [hMq, div_eq_div_iff (pow_ne_zero 2 hψ) (mul_ne_zero (pow_ne_zero 9 hb') (pow_ne_zero 2 hψ))]
      simp only [Phi, Dz]; push_cast; rw [hxab]; field_simp
    have key := hC a b hb hab hM _ hq
    have hz : ((ht (Point.some x y h) : ℕ) : ℤ) ^ 9 ≤
        ((C.toNat + 1 : ℕ) : ℤ) * ((ht (Point.some _ y₃ h₃) : ℕ) : ℤ) := by
      rw [ht_some, ht_some]
      refine key.trans (mul_le_mul_of_nonneg_right ?_ (le_trans (abs_nonneg _) (le_max_left _ _)))
      push_cast; linarith [Int.self_le_toNat C]
    exact_mod_cast hz

end TDLean.Audit.BridgeBSDCubeMW

/-- info: 'TDLean.Audit.BridgeBSDCubeMW.ht_trip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeMW.ht_trip
