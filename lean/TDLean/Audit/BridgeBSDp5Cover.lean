import TDLean.Audit.BridgeBSDp5Trip
import Mathlib.NumberTheory.Real.Irrational

/-!
# `E_p`, `p ≡ 5 (mod 8)`: the weak Mordell–Weil cover `|E(ℚ)/2E(ℚ)| ≤ 8` (classical)

* `step_sq`: every point `R` with `y ≠ 0` has a 2-torsion translate `R + Tₖ` whose `x` is a
  rational square (from the integer class lemma `uclassP`);
* `step_v`: if `x` is a square, then `x − p` is a square or `p` times a nonzero square
  (`vclassP`, this is where `p ≡ 5 (mod 8)` enters);
* `halvable`: `x`, `x − p` squares and `y ≠ 0` give `R ∈ 2E(ℚ)`;
* **`cover`**: there is a point `S` with: every `R` has `R + Tₖ + εS ∈ 2E(ℚ)` (`k < 4`,
  `ε ∈ {0, 1}`); the class of `S` is (`□`, `p□`, `p□`) (Kummer's lemma on the chord through
  `R + Tₖ` and `S`);
* **`T_sub_ne_dbl`**: differences of distinct 2-torsion points are not doubles.

Classical.
-/

namespace TDLean.Audit.BridgeBSDp5

open WeierstrassCurve WeierstrassCurve.Affine
open TDLean.Millennium.BSD.CF800 (Tr800 Eqv800 XE800 ht800 eG800 Cop800 cop_of_dvd800)
open TDLean.Millennium.BSD.CFp5
open TDLean.Audit.BridgeBSDpRank (Ep isPrime_nat)
open TDLean.Factor.EuclidLoop (IsPrime)

variable {p : ℕ}

theorem p_not_sq (hp : IsPrime p) (r : ℚ) : r ^ 2 ≠ p := by
  intro h
  have hirr := (isPrime_nat hp).irrational_sqrt
  apply hirr
  refine ⟨|r|, ?_⟩
  have : ((r ^ 2 : ℚ) : ℝ) = (p : ℝ) := by exact_mod_cast h
  rw [← this]; push_cast
  rw [Real.sqrt_sq_eq_abs]

theorem negp_not_sq (hp : 0 < p) (r : ℚ) : r ^ 2 ≠ -(p : ℚ) := by
  intro h
  have : (0 : ℚ) < p := by exact_mod_cast hp
  nlinarith [sq_nonneg r]

theorem y_ne_of {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    x ≠ 0 ∧ x ≠ p ∧ x ≠ -p := by
  have e := eqn_of_ns h
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  refine ⟨fun h0 => hy2 ?_, fun h0 => hy2 ?_, fun h0 => hy2 ?_⟩ <;> rw [e, h0] <;> ring

theorem not_tors {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) (hy : y ≠ 0) (T' : Pt p)
    (hT : T' + T' = 0) : (Point.some x y h + T') + (Point.some x y h + T') ≠ 0 := by
  intro h0
  have : Point.some x y h + Point.some x y h = 0 := by
    rw [show Point.some x y h + Point.some x y h =
      (Point.some x y h + T') + (Point.some x y h + T') - (T' + T') by abel, h0, hT, sub_zero]
  exact hy ((two_tors_iff h).mp this)

/-- A translate of a non-2-torsion point is not 2-torsion. -/
theorem trans_y_ne (hp : 0 < p) {x y x' y' : ℚ} (h : (Ep p).toAffine.Nonsingular x y)
    (hy : y ≠ 0) (k : ℕ) (h' : (Ep p).toAffine.Nonsingular x' y')
    (e : Point.some x y h + T hp k = Point.some x' y' h') : y' ≠ 0 := by
  intro h0
  apply not_tors h hy (T hp k) (T_tors hp k)
  rw [e]
  exact (two_tors_iff h').mpr h0

/-- **Step 1**: a 2-torsion translate with square `x`. -/
theorem step_sq (hp : IsPrime p) {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ k, k < 4 ∧ ∃ x' y' h', Point.some x y h + T (p := p) (by have := hp.1; omega) k =
      Point.some x' y' h' ∧ y' ≠ 0 ∧ ∃ r : ℚ, r ^ 2 = x' := by
  have hp0 : 0 < p := by have := hp.1; omega
  obtain ⟨hx0, hxp, hxm⟩ := y_ne_of h hy
  have e := eqn_of_ns h
  obtain ⟨hred, hx, -⟩ := tr_spec h
  set t := tr (Point.some x y h)
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast hred.1.2
  have hxd : x * (t.d : ℚ) ^ 2 = t.a := by rw [hx]; field_simp
  obtain ⟨n, hn⟩ := uclassP hp hred
  have hP : (p : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
  rcases hn with hn | hn | hn | hn
  · refine ⟨0, by omega, x, y, h, by simp [T], hy, (n : ℚ) / t.d, ?_⟩
    rw [hx, hn]; push_cast; ring
  · have hn' : x * (t.d : ℚ) ^ 2 = -(n : ℚ) ^ 2 := by rw [hxd, hn]; push_cast; ring
    have hn0 : (n : ℚ) ≠ 0 := by
      intro h0; rw [h0] at hn'; apply hx0
      have : x * (t.d : ℚ) ^ 2 = 0 := by rw [hn']; ring
      rcases mul_eq_zero.mp this with h1 | h1
      · exact h1
      · exact absurd (pow_eq_zero_iff (two_ne_zero) |>.mp h1) hd
    obtain ⟨y', h', e'⟩ := addT1 hp0 h hx0
    refine ⟨1, by omega, _, y', h', e', trans_y_ne hp0 h hy 1 h' e', (p : ℚ) * t.d / n, ?_⟩
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hn0) hx0]
    linear_combination ((p : ℚ) ^ 2) * hn'
  · have hn' : x * (t.d : ℚ) ^ 2 = p * (n : ℚ) ^ 2 := by rw [hxd, hn]; push_cast; ring
    have hn0 : (n : ℚ) ≠ 0 := by
      intro h0; rw [h0] at hn'; apply hx0
      have : x * (t.d : ℚ) ^ 2 = 0 := by rw [hn']; ring
      rcases mul_eq_zero.mp this with h1 | h1
      · exact h1
      · exact absurd (pow_eq_zero_iff (two_ne_zero) |>.mp h1) hd
    have hxp' : x - p ≠ 0 := sub_ne_zero.mpr hxp
    obtain ⟨y', h', e'⟩ := addT2 hp0 h hxp
    refine ⟨2, by omega, _, y', h', e', trans_y_ne hp0 h hy 2 h' e', y * t.d / (n * (x - p)), ?_⟩
    rw [div_pow, mul_pow, mul_pow, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hn0)
      (pow_ne_zero 2 hxp')) hxp']
    linear_combination ((x - p) * (t.d : ℚ) ^ 2) * e + ((x - p) ^ 2 * (x + p)) * hn'
  · have hn' : x * (t.d : ℚ) ^ 2 = -(p * (n : ℚ) ^ 2) := by rw [hxd, hn]; push_cast; ring
    have hn0 : (n : ℚ) ≠ 0 := by
      intro h0; rw [h0] at hn'; apply hx0
      have : x * (t.d : ℚ) ^ 2 = 0 := by rw [hn']; ring
      rcases mul_eq_zero.mp this with h1 | h1
      · exact h1
      · exact absurd (pow_eq_zero_iff (two_ne_zero) |>.mp h1) hd
    have hxm' : x + p ≠ 0 := fun h0 => hxm (by linear_combination h0)
    obtain ⟨y', h', e'⟩ := addT3 hp0 h hxm
    refine ⟨3, by omega, _, y', h', e', trans_y_ne hp0 h hy 3 h' e', y * t.d / (n * (x + p)), ?_⟩
    rw [div_pow, mul_pow, mul_pow, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hn0)
      (pow_ne_zero 2 hxm')) hxm']
    linear_combination ((x + p) * (t.d : ℚ) ^ 2) * e + ((x + p) ^ 2 * (x - p)) * hn'

/-- **Step 2**: if `x` is a square, `x − p` is a square or `p` times a nonzero square. -/
theorem step_v (hp : IsPrime p) (h8 : p % 8 = 5) {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y)
    (hy : y ≠ 0) {r : ℚ} (hr : r ^ 2 = x) :
    (∃ u : ℚ, u ^ 2 = x - p) ∨ (∃ u : ℚ, u ≠ 0 ∧ p * u ^ 2 = x - p) := by
  have hp0 : 0 < p := by have := hp.1; omega
  obtain ⟨hx0, hxp, -⟩ := y_ne_of h hy
  obtain ⟨hred, hx, hyt⟩ := tr_spec h
  set t := tr (Point.some x y h)
  have hd0 : t.d ≠ 0 := hred.1.2
  have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hxd : x * (t.d : ℚ) ^ 2 = t.a := by rw [hx]; field_simp
  -- `a` is an integer square
  have hsq : IsSquare (t.a : ℚ) := ⟨r * t.d, by rw [← hxd, ← hr]; ring⟩
  obtain ⟨m, hm⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hm2 : t.a = m ^ 2 := by rw [hm]; ring
  have hm0 : m ≠ 0 := by
    intro h0; apply hx0
    have : (t.a : ℚ) = 0 := by rw [hm2, h0]; simp
    rw [← hxd] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) hd
  have hb0 : t.b ≠ 0 := by
    intro h0; apply hy; rw [hyt, h0]; simp
  have hcop : Cop800 m t.d := cop_of_dvd800 hred.2.2 ⟨m, by rw [hm2]; ring⟩
  have hb : t.b ^ 2 = m ^ 2 * (m ^ 4 - (p : ℤ) ^ 2 * t.d ^ 4) := by
    rw [hred.1.1, hm2]; ring
  have hmb : m ∣ t.b := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, hb]; exact Dvd.intro _ rfl
  obtain ⟨k, hk⟩ := hmb
  have hk2 : m ^ 4 - (p : ℤ) ^ 2 * t.d ^ 4 = k ^ 2 := by
    have : m ^ 2 * k ^ 2 = m ^ 2 * (m ^ 4 - (p : ℤ) ^ 2 * t.d ^ 4) := by rw [← hb, hk]; ring
    exact (mul_left_cancel₀ (pow_ne_zero 2 hm0) this).symm
  have hk0 : k ≠ 0 := by intro h0; apply hb0; rw [hk, h0, mul_zero]
  obtain ⟨n, hn⟩ := vclassP hp h8 hcop hd0 hk2 hk0
  have hxm : x - p = ((m : ℚ) ^ 2 - p * (t.d : ℚ) ^ 2) / (t.d : ℚ) ^ 2 := by
    rw [hx, hm2]; field_simp; push_cast; ring
  rcases hn with hn | hn
  · left
    refine ⟨n / t.d, ?_⟩
    rw [hxm, div_pow]
    congr 1
    exact_mod_cast hn.symm
  · right
    refine ⟨n / t.d, ?_, ?_⟩
    · intro h0
      apply hxp
      have hn0 : (n : ℚ) = 0 := by
        rcases div_eq_zero_iff.mp h0 with h1 | h1
        · exact h1
        · exact absurd h1 hd
      have : x - p = 0 := by
        rw [hxm]
        have : ((m : ℚ) ^ 2 - p * (t.d : ℚ) ^ 2) = p * (n : ℚ) ^ 2 := by exact_mod_cast hn
        rw [this, hn0]; ring
      linear_combination this
    · rw [hxm, div_pow, mul_div_assoc']
      congr 1
      exact_mod_cast hn.symm

/-- **Halving**: `x`, `x − p` squares and `y ≠ 0` give `R ∈ 2E(ℚ)`. -/
theorem halvable (hp : 0 < p) {x y : ℚ} (h : (Ep p).toAffine.Nonsingular x y) (hy : y ≠ 0)
    {r₁ r₂ : ℚ} (h₁ : r₁ ^ 2 = x) (h₂ : r₂ ^ 2 = x - p) :
    ∃ Q : Pt p, Point.some x y h = Q + Q := by
  have e := eqn_of_ns h
  obtain ⟨hx0, hxp, -⟩ := y_ne_of h hy
  have hr1 : r₁ ≠ 0 := by rintro rfl; apply hx0; rw [← h₁]; ring
  have hr2 : r₂ ≠ 0 := by
    rintro rfl; apply hxp; linear_combination -h₂
  obtain ⟨x', y', h', e', -⟩ := halve hp h h₁ h₂ (r₃ := y / (r₁ * r₂))
    (by
      rw [div_pow, mul_pow, h₁, h₂, div_eq_iff (mul_ne_zero hx0 (sub_ne_zero.mpr hxp))]
      linear_combination e)
    (by field_simp)
  exact ⟨_, e'.symm⟩

/-- **The weak Mordell–Weil cover**, `p ≡ 5 (mod 8)`. -/
theorem cover (hp : IsPrime p) (h8 : p % 8 = 5) :
    ∃ S : Pt p, ∀ R : Pt p, ∃ k, k < 4 ∧ ∃ ε : Bool, ∃ Q : Pt p,
      R + T (p := p) (by have := hp.1; omega) k + (if ε then S else 0) = Q + Q := by
  classical
  have hp0 : 0 < p := by have := hp.1; omega
  have hP : (p : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
  -- the special class
  let Good : Pt p → Prop := fun S => ∃ x y h, S = Point.some x y h ∧ y ≠ 0 ∧
    (∃ r : ℚ, r ^ 2 = x) ∧ ∃ u : ℚ, u ≠ 0 ∧ p * u ^ 2 = x - p
  by_cases hS : ∃ S, Good S
  · obtain ⟨S, xs, ys, hs, rfl, hys, ⟨rs, hrs⟩, us, hus0, hus⟩ := hS
    refine ⟨Point.some xs ys hs, fun R => ?_⟩
    match R with
    | 0 => exact ⟨0, by omega, false, 0, by simp [T]⟩
    | @Point.some _ _ _ x y h =>
      by_cases hy : y = 0
      · subst hy
        obtain ⟨j, hj, ej⟩ := y0_T hp0 h
        exact ⟨j, hj, false, 0, by rw [ej]; simpa using T_tors hp0 j⟩
      obtain ⟨k, hk, x', y', h', e', hy', r', hr'⟩ := step_sq hp h hy
      rcases step_v hp h8 h' hy' hr' with ⟨u, hu⟩ | ⟨u, hu0, hu⟩
      · obtain ⟨Q, hQ⟩ := halvable hp0 h' hy' hr' hu
        exact ⟨k, hk, false, Q, by rw [e', hQ]; simp⟩
      · refine ⟨k, hk, true, ?_⟩
        simp only [if_true]
        rw [e']
        by_cases hxx : x' = xs
        · have ey : y' ^ 2 = ys ^ 2 := by rw [eqn_of_ns h', eqn_of_ns hs, hxx]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp ey with ey | ey
          · have : Point.some x' y' h' = Point.some xs ys hs := some_eq h' hs hxx ey
            exact ⟨Point.some xs ys hs, by rw [this]⟩
          · have : Point.some x' y' h' = -Point.some xs ys hs := by
              rw [Point.neg_some]; exact some_eq _ _ hxx (by rw [ey]; simp [Ep])
            exact ⟨0, by rw [this, neg_add_cancel, add_zero]⟩
        · obtain ⟨y3, h3, e3⟩ : ∃ y3 h3, Point.some x' y' h' + Point.some xs ys hs =
              Point.some (((y' - ys) / (x' - xs)) ^ 2 - x' - xs) y3 h3 :=
            let ⟨h3, e3⟩ := add_ne h' hs hxx; ⟨_, h3, e3⟩
          have hrs0 : r' * rs ≠ 0 := by
            refine mul_ne_zero ?_ ?_ <;> rintro rfl
            · exact (y_ne_of h' hy').1 (by rw [← hr']; ring)
            · exact (y_ne_of hs hys).1 (by rw [← hrs]; ring)
          obtain ⟨q1, hq1⟩ := kummer h' hs hxx (e := 0) (by ring) (s := r' * rs)
            (by rw [← hr', ← hrs]; ring) hrs0
          obtain ⟨q2, hq2⟩ := kummer h' hs hxx (e := p) (by ring) (s := p * u * us)
            (by rw [← hu, ← hus]; ring) (mul_ne_zero (mul_ne_zero hP hu0) hus0)
          generalize ((y' - ys) / (x' - xs)) ^ 2 - x' - xs = x3 at h3 e3 hq1 hq2
          rw [sub_zero] at hq1
          have hy3 : y3 ≠ 0 := by
            rintro rfl
            have e3' := eqn_of_ns h3
            have : x3 * (x3 - p) * (x3 + p) = 0 := by linear_combination -e3'
            rcases mul_eq_zero.mp this with h1 | h1
            · rcases mul_eq_zero.mp h1 with h1 | h1
              · apply negp_not_sq hp0 q2; rw [← hq2, h1]; ring
              · apply p_not_sq hp q1; rw [← hq1]; linear_combination h1
            · apply negp_not_sq hp0 q1; rw [← hq1]; linear_combination h1
          obtain ⟨Q, hQ⟩ := halvable hp0 h3 hy3 hq1.symm hq2.symm
          exact ⟨Q, e3.trans hQ⟩
  · refine ⟨0, fun R => ?_⟩
    match R with
    | 0 => exact ⟨0, by omega, false, 0, by simp [T]⟩
    | @Point.some _ _ _ x y h =>
      by_cases hy : y = 0
      · subst hy
        obtain ⟨j, hj, ej⟩ := y0_T hp0 h
        exact ⟨j, hj, false, 0, by rw [ej]; simpa using T_tors hp0 j⟩
      obtain ⟨k, hk, x', y', h', e', hy', r', hr'⟩ := step_sq hp h hy
      rcases step_v hp h8 h' hy' hr' with ⟨u, hu⟩ | ⟨u, hu0, hu⟩
      · obtain ⟨Q, hQ⟩ := halvable hp0 h' hy' hr' hu
        exact ⟨k, hk, false, Q, by rw [e', hQ]; simp⟩
      · exact absurd ⟨_, x', y', h', rfl, hy', ⟨r', hr'⟩, u, hu0, hu⟩ hS

end TDLean.Audit.BridgeBSDp5
