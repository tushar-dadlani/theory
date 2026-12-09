import TDLean.Audit.BridgeBSDCubeR1Trip

/-!
# Naive height on `Y² = X³ − 432p²`: finiteness and the addition bound (classical)

`ht P = max(|num x|, den x)` (`ht 0 = 1`).

* **`ht_finite`**: `{P : ht P ≤ B}` is finite (`P ↦ (num x, den x, sign y)` is injective);
* `add_chord`: `x(P + R) = (x₀x² + x₀²x − 2y₀y − 864p²)/(x − x₀)²` for `x ≠ x₀`;
* `chord_bound`: with `x = a/b`, `y = N/b²` (`N ∈ ℤ`, `N² = a³b − 432p²b⁴`, so
  `|N| ≤ (1 + 432p²) H²`), `x(P + R)` is a quotient of two integers of size `≤ C · H(P)²`;
* **`ht_add_le`**: for every `R`, `ht (P + R) ≤ C_R · ht P ²`.

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeMW

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Audit.BSDSMinimal
open TDLean.Audit.BridgeBSDCubeRank (Ecs)
open TDLean.Audit.BridgeBSDCubeR1Alg

variable {p : ℕ}

/-- The naive height `max(|num x|, den x)`. -/
def ht : PtC p → ℕ
  | .zero => 1
  | .some x _ _ => max x.num.natAbs x.den

theorem ht_zero : ht (0 : PtC p) = 1 := rfl

theorem ht_some {x y : ℚ} (h : (Ecs p).toAffine.Nonsingular x y) :
    ((ht (Point.some x y h) : ℕ) : ℤ) = max |x.num| (x.den : ℤ) := by
  simp only [ht, Nat.cast_max, Int.natCast_natAbs]

theorem ht_pos (P : PtC p) : 1 ≤ ht P := by
  cases P with
  | zero => exact le_rfl
  | some x y h => exact le_trans x.den_pos (le_max_right _ _)

theorem ht_finite (B : ℕ) : {P : PtC p | ht P ≤ B}.Finite := by
  classical
  let f : PtC p → Option (ℤ × ℕ × Bool) := fun P => match P with
    | .zero => none
    | .some x y _ => some (x.num, x.den, decide (0 ≤ y))
  have hinj : Function.Injective f := by
    intro P P' e
    cases P with
    | zero => cases P' with
      | zero => rfl
      | some => simp [f] at e
    | some x y h => cases P' with
      | zero => simp [f] at e
      | some x' y' h' =>
        simp only [f, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at e
        obtain ⟨e1, e2, e3⟩ := e
        have hx : x = x' := Rat.ext e1 e2
        subst hx
        have hy2 : (y - y') * (y + y') = 0 := by
          linear_combination eqn_of_nsC h - eqn_of_nsC h'
        have hy : y = y' := by
          rcases mul_eq_zero.mp hy2 with h1 | h1
          · linarith
          · by_cases hy0 : 0 ≤ y
            · have := e3.mp hy0; linarith
            · have : ¬ 0 ≤ y' := fun h => hy0 (e3.mpr h)
              linarith
        subst hy
        rfl
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine Set.Finite.subset ((Set.finite_singleton none).union
    (((Set.finite_Icc (-(B : ℤ)) B).prod
      ((Set.finite_Icc 0 B).prod (Set.finite_univ (α := Bool)))).image some)) ?_
  rintro _ ⟨P, hP, rfl⟩
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    right
    refine ⟨(x.num, x.den, decide (0 ≤ y)), ?_, rfl⟩
    simp only [Set.mem_setOf_eq, ht] at hP
    have h1 : x.num.natAbs ≤ B := le_trans (le_max_left _ _) hP
    have h2 : x.den ≤ B := le_trans (le_max_right _ _) hP
    refine ⟨⟨?_, ?_⟩, ⟨Nat.zero_le _, h2⟩, Set.mem_univ _⟩ <;> omega

/-! ## Heights of quotients of integers -/

theorem num_den_le (n d : ℤ) (hd : d ≠ 0) :
    ((n : ℚ) / d).num.natAbs ≤ n.natAbs ∧ ((n : ℚ) / d).den ≤ d.natAbs := by
  rw [← Rat.divInt_eq_div]
  constructor
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd n hd) hn
  · have := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd n d) hd
    simpa using this

theorem num_den_le' {q : ℚ} {n d : ℤ} (hd : d ≠ 0) (hq : q = n / d) :
    |q.num| ≤ |n| ∧ (q.den : ℤ) ≤ |d| := by
  subst hq
  obtain ⟨h1, h2⟩ := num_den_le n d hd
  constructor
  · rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]; exact_mod_cast h1
  · rw [← Int.natCast_natAbs]; exact_mod_cast h2

theorem int_of_sq {q : ℚ} {m : ℤ} (h : q ^ 2 = m) : ((q.num : ℤ) : ℚ) = q := by
  have hd : q.den ^ 2 = 1 := by
    have := congrArg Rat.den h
    rwa [Rat.den_pow, Rat.intCast_den] at this
  have hd1 : q.den = 1 := by
    rcases Nat.lt_or_ge q.den 2 with h' | h'
    · have := q.den_pos; omega
    · have : 4 ≤ q.den ^ 2 := by nlinarith
      omega
  exact (Rat.coe_int_num_of_den_eq_one hd1)

theorem mono_le {a b H : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ H) (i j : ℕ) :
    |a ^ i * b ^ j| ≤ H ^ (i + j) := by
  rw [abs_mul, abs_pow, abs_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha i) (pow_le_pow_left₀ (abs_nonneg _) hb j)
    (by positivity) (pow_nonneg ((abs_nonneg _).trans ha) _)

/-! ## The chord -/

theorem add_chord {x1 y1 x2 y2 : ℚ} (h1 : (Ecs p).toAffine.Nonsingular x1 y1)
    (h2 : (Ecs p).toAffine.Nonsingular x2 y2) (hx : x1 ≠ x2) :
    ∃ y3 h3, Point.some x1 y1 h1 + Point.some x2 y2 h2 =
      Point.some ((x2 * x1 ^ 2 + x2 ^ 2 * x1 - 2 * y2 * y1 - 864 * (p : ℚ) ^ 2) / (x1 - x2) ^ 2)
        y3 h3 := by
  rw [Point.add_of_X_ne hx]
  generalize_proofs hN
  have e1 := eqn_of_nsC h1
  have e2 := eqn_of_nsC h2
  have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨h', e'⟩ := some_congrC hN
    (x' := (x2 * x1 ^ 2 + x2 ^ 2 * x1 - 2 * y2 * y1 - 864 * (p : ℚ) ^ 2) / (x1 - x2) ^ 2) (by
      simp only [addX]; rw [slope_of_X_ne hx]; simp only [Ecs, EQ]
      rw [eq_div_iff (pow_ne_zero 2 hd)]; field_simp; linear_combination e1 + e2) rfl
  exact ⟨_, h', e'⟩

/-- `x(P + R)` for fixed `R = (x₀, y₀)` is a quotient of integers of size `≤ C · H(P)²`. -/
theorem chord_bound {x0 y0 : ℚ} :
    ∃ C : ℤ, ∀ x y : ℚ, y ^ 2 = x ^ 3 - 432 * (p : ℚ) ^ 2 → x ≠ x0 →
      ∀ q : ℚ, q = (x0 * x ^ 2 + x0 ^ 2 * x - 2 * y0 * y - 864 * (p : ℚ) ^ 2) / (x - x0) ^ 2 →
      |q.num| ≤ C * (max |x.num| (x.den : ℤ)) ^ 2 ∧
        (q.den : ℤ) ≤ C * (max |x.num| (x.den : ℤ)) ^ 2 := by
  set u := x0.num
  set v : ℤ := (x0.den : ℤ)
  set s := y0.num
  set t : ℤ := (y0.den : ℤ)
  set D : ℤ := -432 * (p : ℤ) ^ 2
  have hv : 0 < v := by simp only [v]; exact_mod_cast x0.den_pos
  have ht : 0 < t := by simp only [t]; exact_mod_cast y0.den_pos
  have hx0 : x0 = (u : ℚ) / v := (Rat.num_div_den x0).symm
  have hy0 : y0 = (s : ℚ) / t := (Rat.num_div_den y0).symm
  set C1 := |u * v * t| + |u ^ 2 * t| + |-2 * s * v ^ 2| * (1 + |D|) + |2 * D * v ^ 2 * t|
  set C2 := |t| * (|v| + |u|) ^ 2
  refine ⟨C1 + C2, fun x y e hx q hq => ?_⟩
  set a := x.num
  set b : ℤ := (x.den : ℤ)
  set H := max |a| b
  have hb : 0 < b := by simp only [b]; exact_mod_cast x.den_pos
  have hxab : x = (a : ℚ) / b := (Rat.num_div_den x).symm
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have ha : |a| ≤ H := le_max_left _ _
  have hbH : |b| ≤ H := by rw [abs_of_pos hb]; exact le_max_right _ _
  have hH0 : 0 ≤ H := (abs_nonneg a).trans ha
  -- `N = y b²`
  have hsq : (y * b ^ 2) ^ 2 = ((a ^ 3 * b + D * b ^ 4 : ℤ) : ℚ) := by
    rw [mul_pow, e, hxab]; simp only [D]; push_cast; field_simp; ring
  set N := (y * b ^ 2).num
  have hN : (N : ℚ) = y * b ^ 2 := int_of_sq hsq
  have hN2 : N ^ 2 = a ^ 3 * b + D * b ^ 4 := by
    have : ((N ^ 2 : ℤ) : ℚ) = ((a ^ 3 * b + D * b ^ 4 : ℤ) : ℚ) := by
      push_cast; rw [hN]; exact_mod_cast hsq
    exact_mod_cast this
  have hNb : |N| ≤ (1 + |D|) * H ^ 2 := by
    have m1 := mono_le ha hbH 3 1
    have m2 := mono_le ha hbH 0 4
    have hD : |D * b ^ 4| ≤ |D| * H ^ 4 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa using m2) (abs_nonneg _)
    have : N ^ 2 ≤ ((1 + |D|) * H ^ 2) ^ 2 := by
      rw [hN2]
      have := abs_add_le (a ^ 3 * b) (D * b ^ 4)
      have := le_abs_self (a ^ 3 * b + D * b ^ 4)
      have : |a ^ 3 * b| ≤ H ^ 4 := by simpa using m1
      nlinarith [abs_nonneg D, pow_nonneg hH0 4]
    calc |N| ≤ |(1 + |D|) * H ^ 2| := sq_le_sq.mp this
      _ = (1 + |D|) * H ^ 2 := abs_of_nonneg (by positivity)
  -- the integer numerator and denominator
  set Nm := u * v * t * a ^ 2 + u ^ 2 * t * (a * b) + -2 * s * v ^ 2 * N + 2 * D * v ^ 2 * t * b ^ 2
  set Dn := t * (v * a + -u * b) ^ 2
  have hxx0 : (x - x0) ≠ 0 := sub_ne_zero.mpr hx
  have hDn : Dn ≠ 0 := by
    have : ((v * a + -u * b : ℤ) : ℚ) = v * b * (x - x0) := by
      push_cast; rw [hxab, hx0]; field_simp; ring
    have h2 : (v * a + -u * b) ≠ 0 := by
      intro h0
      have : (v : ℚ) * b * (x - x0) = 0 := by rw [← this, h0]; simp
      exact mul_ne_zero (mul_ne_zero hv' hb') hxx0 this
    exact mul_ne_zero ht.ne' (pow_ne_zero 2 h2)
  have hqND : q = (Nm : ℚ) / Dn := by
    rw [hq, div_eq_div_iff (pow_ne_zero 2 hxx0) (by exact_mod_cast hDn)]
    have hy : y = (N : ℚ) / b ^ 2 := by rw [hN]; field_simp
    simp only [Nm, Dn, D]; push_cast
    rw [hy, hxab, hx0, hy0]; field_simp; ring
  obtain ⟨q1, q2⟩ := num_den_le' hDn hqND
  have bNm : |Nm| ≤ C1 * H ^ 2 := by
    have t1 : |a ^ 2| ≤ H ^ 2 := by simpa using mono_le ha hbH 2 0
    have t2 : |a * b| ≤ H ^ 2 := by simpa [pow_two] using mono_le ha hbH 1 1
    have t4 : |b ^ 2| ≤ H ^ 2 := by simpa using mono_le ha hbH 0 2
    have s1 := abs_add_le (u * v * t * a ^ 2 + u ^ 2 * t * (a * b) + -2 * s * v ^ 2 * N)
      (2 * D * v ^ 2 * t * b ^ 2)
    have s2 := abs_add_le (u * v * t * a ^ 2 + u ^ 2 * t * (a * b)) (-2 * s * v ^ 2 * N)
    have s3 := abs_add_le (u * v * t * a ^ 2) (u ^ 2 * t * (a * b))
    rw [abs_mul] at s1 s2 s3
    rw [abs_mul (u ^ 2 * t)] at s3
    have r1 := mul_le_mul_of_nonneg_left t1 (abs_nonneg (u * v * t))
    have r2 := mul_le_mul_of_nonneg_left t2 (abs_nonneg (u ^ 2 * t))
    have r3 := mul_le_mul_of_nonneg_left hNb (abs_nonneg (-2 * s * v ^ 2))
    have r4 := mul_le_mul_of_nonneg_left t4 (abs_nonneg (2 * D * v ^ 2 * t))
    simp only [C1]
    nlinarith
  have bDn : |Dn| ≤ C2 * H ^ 2 := by
    have hl : |v * a + -u * b| ≤ (|v| + |u|) * H := by
      have := abs_add_le (v * a) (-u * b)
      rw [abs_mul, abs_mul, abs_neg] at this
      have := mul_le_mul_of_nonneg_left ha (abs_nonneg v)
      have := mul_le_mul_of_nonneg_left hbH (abs_nonneg u)
      nlinarith
    simp only [Dn, C2]
    rw [abs_mul, abs_pow]
    have h0 : 0 ≤ |v * a + -u * b| := abs_nonneg _
    have := pow_le_pow_left₀ h0 hl 2
    rw [mul_pow] at this
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg t)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  have hH2 : 0 ≤ H ^ 2 := by positivity
  constructor <;> nlinarith

/-- **The addition bound**: `ht (P + R) ≤ C_R · ht P²`. -/
theorem ht_add_le (hp : p ≠ 0) (R : PtC p) : ∃ C : ℕ, ∀ P : PtC p, ht (P + R) ≤ C * ht P ^ 2 := by
  cases R with
  | zero =>
    refine ⟨1, fun P => ?_⟩
    rw [show (Point.zero : PtC p) = 0 from rfl, add_zero, one_mul]
    exact Nat.le_self_pow (by norm_num) _
  | some x0 y0 h0 =>
    obtain ⟨C, hC⟩ := chord_bound (p := p) (x0 := x0) (y0 := y0)
    refine ⟨C.toNat + ht (Point.some x0 y0 h0 + Point.some x0 y0 h0) + ht (Point.some x0 y0 h0),
      fun P => ?_⟩
    have hP1 := ht_pos P
    have hP2 : 1 ≤ ht P ^ 2 := Nat.one_le_pow _ _ hP1
    cases P with
    | zero =>
      change ht (0 + _) ≤ _ * ht (0 : PtC p) ^ 2
      rw [zero_add, ht_zero, one_pow, mul_one]
      omega
    | some x y h =>
      by_cases hx : x = x0
      · subst hx
        have e1 := eqn_of_nsC h
        have e2 := eqn_of_nsC h0
        rcases mul_eq_zero.mp (show (y - y0) * (y + y0) = 0 by linear_combination e1 - e2)
          with hy | hy
        · have : y = y0 := by linarith
          subst this
          nlinarith [ht_pos (Point.some x y h0 + Point.some x y h0)]
        · rw [Point.add_of_Y_eq rfl (by simp only [negY, Ecs, EQ]; linarith)]
          rw [ht_zero]
          nlinarith [ht_pos (Point.some x y0 h0)]
      · obtain ⟨y3, h3, e3⟩ := add_chord h h0 hx
        rw [e3]
        obtain ⟨b1, b2⟩ := hC x y (eqn_of_nsC h) hx _ rfl
        have hz : ((ht (Point.some _ y3 h3) : ℕ) : ℤ) ≤ C * ((ht (Point.some x y h) : ℕ) : ℤ) ^ 2 := by
          rw [ht_some, ht_some]
          exact max_le b1 b2
        have hz' : ((ht (Point.some _ y3 h3) : ℕ) : ℤ) ≤
            ((C.toNat : ℕ) : ℤ) * ((ht (Point.some x y h) : ℕ) : ℤ) ^ 2 :=
          hz.trans (mul_le_mul_of_nonneg_right (Int.self_le_toNat C) (by positivity))
        have : ht (Point.some _ y3 h3) ≤ C.toNat * ht (Point.some x y h) ^ 2 := by exact_mod_cast hz'
        nlinarith

end TDLean.Audit.BridgeBSDCubeMW

/-- info: 'TDLean.Audit.BridgeBSDCubeMW.ht_add_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeMW.ht_add_le

/-- info: 'TDLean.Audit.BridgeBSDCubeMW.ht_finite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeMW.ht_finite
