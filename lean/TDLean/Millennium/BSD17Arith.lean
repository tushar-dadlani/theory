import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# `y² = x³ − 17x`: the integer arithmetic of the descent (classical)

A rational point `(x, y)` with `x = p/q` in lowest terms has `c = y q² ∈ ℤ` and
`c² = q p (p² − 17 q²)` (`int_coords`). From this:

* `q_sq`: `q` is a square;
* **`uclass`**: `pq ∈ {±1, ±17} · ℤ²` (the class of `x` mod squares: the first descent map);
* **`wclass`**: if `x = m²/d²` and `k² = m⁴ − 17d⁴`, then `m² + k ∈ {1, 2, 17, 34} · ℤ²` (the
  second descent map, through the `2`-isogenous curve `y² = x³ + 68x`: `2(m² + k)/d²` is the
  `x`-coordinate of a preimage);
* **`dbl_num`**: if `17 ∤ p`, the numerator of `x(2R) = (p² + 17q²)²/(4pq(p² − 17q²))` has
  absolute value at least `(p² + 17q²)²/4 ≥ max(|p|, q)⁴/4`;
* `num_den_le`: the reduced numerator/denominator of `N/D` are bounded by `|N|`, `D`;
* `c_bound`: `|c| ≤ 5 max(|p|, q)²`.
-/

namespace TDLean.Millennium.BSD.Q17

/-! ## Rational points have integral `y q²` -/

theorem int_of_sq_int {z : ℚ} {n : ℤ} (h : z ^ 2 = n) : z = (z.num : ℚ) := by
  have h1 : (z ^ 2).den = 1 := by rw [h]; rfl
  rw [Rat.den_pow] at h1
  have : z.den = 1 := by
    have := z.den_pos
    nlinarith
  exact (Rat.coe_int_num_of_den_eq_one this).symm

theorem int_coords {x y : ℚ} (h : y ^ 2 = x ^ 3 - 17 * x) :
    ∃ c : ℤ, (c : ℚ) = y * (x.den : ℚ) ^ 2 ∧
      c ^ 2 = (x.den : ℤ) * x.num * (x.num ^ 2 - 17 * (x.den : ℤ) ^ 2) := by
  have hq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have key : (y * (x.den : ℚ) ^ 2) ^ 2 =
      (((x.den : ℤ) * x.num * (x.num ^ 2 - 17 * (x.den : ℤ) ^ 2) : ℤ) : ℚ) := by
    push_cast
    have : y ^ 2 * (x.den : ℚ) ^ 3 = (x.num : ℚ) ^ 3 - 17 * x.num * (x.den : ℚ) ^ 2 := by
      rw [← Rat.mul_den_eq_num]; linear_combination (x.den : ℚ) ^ 3 * h
    linear_combination (x.den : ℚ) * this
  refine ⟨(y * (x.den : ℚ) ^ 2).num, (int_of_sq_int key).symm, ?_⟩
  have := int_of_sq_int key
  have e : (((y * (x.den : ℚ) ^ 2).num ^ 2 : ℤ) : ℚ) =
      (((x.den : ℤ) * x.num * (x.num ^ 2 - 17 * (x.den : ℤ) ^ 2) : ℤ) : ℚ) := by
    push_cast; rw [← this]; exact_mod_cast key
  exact_mod_cast e

/-! ## Square classes -/

/-- `XY = c²` ⇒ `X = ±gcd(X, Y) n²`. -/
theorem sqclass {X Y c : ℤ} (h : X * Y = c ^ 2) (hX : X ≠ 0) :
    ∃ n : ℤ, X = (Int.gcd X Y : ℤ) * n ^ 2 ∨ X = -((Int.gcd X Y : ℤ) * n ^ 2) := by
  have hg : 0 < Int.gcd X Y := Int.gcd_pos_of_ne_zero_left _ hX
  obtain ⟨X', Y', h1, hX', hY'⟩ := Int.exists_gcd_one hg
  set g : ℤ := (Int.gcd X Y : ℤ) with hgdef
  have hg0 : g ≠ 0 := by rw [hgdef]; exact_mod_cast hg.ne'
  have hc : g ∣ c := by
    have : g ^ 2 ∣ c ^ 2 := ⟨X' * Y', by rw [← h, hX', hY']; ring⟩
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp this
  obtain ⟨c', rfl⟩ := hc
  have : X' * Y' = c' ^ 2 := by
    have e : g ^ 2 * (X' * Y') = g ^ 2 * c' ^ 2 := by rw [← mul_pow]; rw [← h, hX', hY']; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hg0) e
  obtain ⟨n, hn | hn⟩ := Int.sq_of_gcd_eq_one h1 this
  · exact ⟨n, Or.inl (by rw [hX', hn]; ring)⟩
  · exact ⟨n, Or.inr (by rw [hX', hn]; ring)⟩

theorem dvd17_cases {g : ℕ} (h : g ∣ 17) : g = 1 ∨ g = 17 := by
  have : g ≤ 17 := Nat.le_of_dvd (by norm_num) h
  interval_cases g <;> simp_all

theorem dvd34_cases {g : ℕ} (h : g ∣ 34) : g = 1 ∨ g = 2 ∨ g = 17 ∨ g = 34 := by
  have : g ≤ 34 := Nat.le_of_dvd (by norm_num) h
  interval_cases g <;> simp_all

theorem prime17 : Prime (17 : ℤ) := Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 17)

/-- `q` is a square. -/
theorem q_sq {p q c : ℤ} (hq : 0 < q) (hpq : IsCoprime p q)
    (hc : c ^ 2 = q * p * (p ^ 2 - 17 * q ^ 2)) : ∃ d : ℤ, q = d ^ 2 := by
  have h1 : IsCoprime q (p * (p ^ 2 - 17 * q ^ 2)) := by
    apply IsCoprime.mul_right hpq.symm
    have : IsCoprime q (p ^ 2 + q * (-17 * q)) := (hpq.symm.pow_right).add_mul_left_right _
    convert this using 1; ring
  obtain ⟨d, hd | hd⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h1)
    (by rw [hc]; ring)
  · exact ⟨d, hd⟩
  · nlinarith [sq_nonneg d]

/-- **The class of `x = p/q` mod squares is one of `±1, ±17`.** -/
theorem uclass {p q c : ℤ} (hq : 0 < q) (hpq : IsCoprime p q)
    (hc : c ^ 2 = q * p * (p ^ 2 - 17 * q ^ 2)) (hp : p ≠ 0) :
    ∃ n : ℤ, p * q = n ^ 2 ∨ p * q = -n ^ 2 ∨ p * q = 17 * n ^ 2 ∨ p * q = -(17 * n ^ 2) := by
  have hX : p * q ≠ 0 := mul_ne_zero hp hq.ne'
  obtain ⟨n, hn⟩ := sqclass (Y := p ^ 2 - 17 * q ^ 2) (c := c) (by rw [hc]; ring) hX
  set g : ℤ := (Int.gcd (p * q) (p ^ 2 - 17 * q ^ 2) : ℤ) with hgdef
  have hgX : g ∣ p * q := Int.gcd_dvd_left ..
  have hgY : g ∣ p ^ 2 - 17 * q ^ 2 := Int.gcd_dvd_right ..
  have hYq : IsCoprime (p ^ 2 - 17 * q ^ 2) q := by
    have : IsCoprime (p ^ 2 + q * (-17 * q)) q := (hpq.pow_left).add_mul_left_left _
    convert this using 1; ring
  have hgq : IsCoprime g q := hYq.of_isCoprime_of_dvd_left hgY
  have hgp : g ∣ p := hgq.dvd_of_dvd_mul_right hgX
  have hg17 : g ∣ 17 * q ^ 2 := by
    have : g ∣ p ^ 2 - (p ^ 2 - 17 * q ^ 2) := dvd_sub (Dvd.dvd.pow hgp two_ne_zero) hgY
    convert this using 1; ring
  have hg : g ∣ 17 := (hgq.pow_right).dvd_of_dvd_mul_right hg17
  have hg' : Int.gcd (p * q) (p ^ 2 - 17 * q ^ 2) ∣ 17 := by
    have := hg; rw [hgdef] at this; exact_mod_cast this
  rcases dvd17_cases hg' with h | h <;> rw [hgdef, h] at hn <;> push_cast at hn
  · rcases hn with hn | hn
    · exact ⟨n, Or.inl (by rw [hn]; ring)⟩
    · exact ⟨n, Or.inr (Or.inl (by rw [hn]; ring))⟩
  · rcases hn with hn | hn
    · exact ⟨n, Or.inr (Or.inr (Or.inl hn))⟩
    · exact ⟨n, Or.inr (Or.inr (Or.inr hn))⟩

/-- **The second descent map**: if `m⁴ − 17d⁴ = k²` (`m, d` coprime), then
`m² + k ∈ {1, 2, 17, 34} · ℤ²`. -/
theorem wclass {m d k : ℤ} (hmd : IsCoprime m d) (hd : d ≠ 0)
    (hk : m ^ 4 - 17 * d ^ 4 = k ^ 2) :
    ∃ n : ℤ, m ^ 2 + k = n ^ 2 ∨ m ^ 2 + k = 2 * n ^ 2 ∨ m ^ 2 + k = 17 * n ^ 2 ∨
      m ^ 2 + k = 34 * n ^ 2 := by
  set A := m ^ 2 + k with hA
  set B := m ^ 2 - k with hB
  have hAB : A * B = 17 * d ^ 4 := by rw [hA, hB]; linear_combination hk
  have hd4 : 0 < d ^ 4 := by positivity
  have hApos : 0 < A := by
    by_contra hneg; push_neg at hneg
    have hsum : A + B = 2 * m ^ 2 := by rw [hA, hB]; ring
    nlinarith [sq_nonneg m]
  obtain ⟨n, hn⟩ := sqclass (X := A) (Y := 17 * B) (c := 17 * d ^ 2)
    (by linear_combination 17 * hAB) hApos.ne'
  set g : ℤ := (Int.gcd A (17 * B) : ℤ) with hgdef
  have hgA : g ∣ A := Int.gcd_dvd_left ..
  have hgB : g ∣ 17 * B := Int.gcd_dvd_right ..
  have hg34 : g ∣ 34 := by
    obtain ⟨a, b, hab⟩ := (hmd.pow (m := 2) (n := 4))
    have e : (34 : ℤ) = 34 * a * m ^ 2 + 2 * b * (17 * d ^ 4) := by linear_combination (-34) * hab
    have h1 : g ∣ 34 * m ^ 2 := by
      have : g ∣ 17 * A + 17 * B := dvd_add (dvd_mul_of_dvd_right hgA _) hgB
      convert this using 1; rw [hA, hB]; ring
    have h2 : g ∣ 17 * d ^ 4 := by rw [← hAB]; exact dvd_mul_of_dvd_left hgA _
    rw [e]
    apply dvd_add
    · have := dvd_mul_of_dvd_right h1 a
      convert this using 1; ring
    · exact dvd_mul_of_dvd_right h2 _
  have hg' : Int.gcd A (17 * B) ∣ 34 := by
    have := hg34; rw [hgdef] at this; exact_mod_cast this
  have hgpos : 0 ≤ g := by rw [hgdef]; positivity
  have hn' : A = g * n ^ 2 := by
    rcases hn with hn | hn
    · exact hn
    · exfalso; nlinarith [sq_nonneg n]
  rcases dvd34_cases hg' with h | h | h | h <;> rw [hgdef, h] at hn' <;> push_cast at hn'
  · exact ⟨n, Or.inl (by rw [hn']; ring)⟩
  · exact ⟨n, Or.inr (Or.inl hn')⟩
  · exact ⟨n, Or.inr (Or.inr (Or.inl hn'))⟩
  · exact ⟨n, Or.inr (Or.inr (Or.inr hn'))⟩

/-! ## Numerators and denominators of `N/D` -/

theorem num_mul_eq {N D : ℤ} (hD : D ≠ 0) :
    ((N : ℚ) / D).num * D = N * ((N : ℚ) / D).den := by
  have h := Rat.mul_den_eq_num ((N : ℚ) / D)
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have : (((N : ℚ) / D).num : ℚ) * D = N * ((N : ℚ) / D).den := by
    rw [← h]; field_simp
  exact_mod_cast this

theorem num_den_cop (z : ℚ) : IsCoprime z.num (z.den : ℤ) :=
  Int.isCoprime_iff_gcd_eq_one.mpr z.reduced

theorem num_den_le {N D : ℤ} (hD : 0 < D) :
    |((N : ℚ) / D).num| ≤ |N| ∧ (((N : ℚ) / D).den : ℤ) ≤ D := by
  have he := num_mul_eq (N := N) hD.ne'
  have hc := num_den_cop ((N : ℚ) / D)
  constructor
  · have hd : ((N : ℚ) / D).num ∣ N := hc.dvd_of_dvd_mul_right ⟨D, by rw [← he]⟩
    rcases eq_or_ne N 0 with h0 | h0
    · subst h0; simp
    · exact Int.le_of_dvd (abs_pos.mpr h0) ((abs_dvd _ _).mpr ((dvd_abs _ _).mpr hd))
  · have hd : (((N : ℚ) / D).den : ℤ) ∣ D :=
      hc.symm.dvd_of_dvd_mul_left ⟨N, by linear_combination he⟩
    exact Int.le_of_dvd hD hd

theorem num_dvd_of {N D : ℤ} (hD : D ≠ 0) : ((N : ℚ) / D).num ∣ N :=
  (num_den_cop _).dvd_of_dvd_mul_right ⟨D, by rw [← num_mul_eq hD]⟩

/-! ## The doubling numerator -/

theorem odd_sq_mod8 {n : ℤ} (h : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem even_sq_mod4 {n : ℤ} (h : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  have : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases this with h | h <;> simp [pow_two, Int.mul_emod, h]

theorem cop_two_of_odd {A : ℤ} (h : A % 2 = 1) : IsCoprime A 2 :=
  ⟨1, -(A / 2), by have := Int.emod_add_mul_ediv A 2; linarith⟩

/-- **The numerator of `x(2R)`**, for `x(R) = p/q` with `17 ∤ p`. -/
theorem dbl_num {p q : ℤ} (hq : 0 < q) (hpq : IsCoprime p q) (h17 : ¬ (17 : ℤ) ∣ p) (hp : p ≠ 0)
    (hM : p ^ 2 - 17 * q ^ 2 ≠ 0) :
    (p ^ 2 + 17 * q ^ 2) ^ 2 ≤
        4 * |(((((p ^ 2 + 17 * q ^ 2) ^ 2 : ℤ) : ℚ) / ((4 * p * q * (p ^ 2 - 17 * q ^ 2) : ℤ) : ℚ))).num| := by
  set A := p ^ 2 + 17 * q ^ 2 with hA
  set M := p ^ 2 - 17 * q ^ 2 with hMdef
  set z : ℚ := (((A ^ 2 : ℤ) : ℚ) / ((4 * p * q * M : ℤ) : ℚ)) with hz
  have hD : 4 * p * q * M ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) hq.ne') hM
  have he : z.num * (4 * p * q * M) = A ^ 2 * z.den := num_mul_eq hD
  have hApos : 0 < A := by rw [hA]; positivity
  have hnum0 : z.num ≠ 0 := by
    intro h0; rw [h0, zero_mul] at he
    have : (A ^ 2 * z.den : ℤ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hApos.ne') (by exact_mod_cast z.den_nz)
    exact this he.symm
  have hAp : IsCoprime A p := by
    have h17' : IsCoprime (17 : ℤ) p := (Prime.coprime_iff_not_dvd prime17).mpr h17
    have : IsCoprime (17 * q ^ 2 + p * p) p := (h17'.mul_left (hpq.symm.pow_left)).add_mul_left_left _
    convert this using 1; rw [hA]; ring
  have hAq : IsCoprime A q := by
    have : IsCoprime (p ^ 2 + q * (17 * q)) q := (hpq.pow_left).add_mul_left_left _
    convert this using 1; rw [hA]; ring
  rcases Int.emod_two_eq_zero_or_one A with hpar | hpar
  · -- `A` even: `p, q` odd, `A = 2A'` with `A'` odd
    have hpo : p % 2 = 1 := by
      by_contra hpo
      have hp0 : p % 2 = 0 := by omega
      have hq0 : q % 2 = 0 := by
        have := even_sq_mod4 hp0
        rcases Int.emod_two_eq_zero_or_one q with h | h
        · exact h
        · have := odd_sq_mod8 h; omega
      obtain ⟨a, b, hab⟩ := hpq
      obtain ⟨p', rfl⟩ := Int.dvd_of_emod_eq_zero hp0
      obtain ⟨q', rfl⟩ := Int.dvd_of_emod_eq_zero hq0
      have : (2 : ℤ) * (a * p' + b * q') = 1 := by linear_combination hab
      omega
    have hqo : q % 2 = 1 := by
      have := odd_sq_mod8 hpo
      rcases Int.emod_two_eq_zero_or_one q with h | h
      · have := even_sq_mod4 h; omega
      · exact h
    have h8 : A % 8 = 2 := by have := odd_sq_mod8 hpo; have := odd_sq_mod8 hqo; omega
    obtain ⟨A', hA'⟩ : (2 : ℤ) ∣ A := Int.dvd_of_emod_eq_zero hpar
    have hA'o : A' % 2 = 1 := by omega
    have h1 : IsCoprime A' p := hAp.of_isCoprime_of_dvd_left ⟨2, by rw [hA']; ring⟩
    have h2 : IsCoprime A' q := hAq.of_isCoprime_of_dvd_left ⟨2, by rw [hA']; ring⟩
    have h3 : IsCoprime A' M := by
      have : IsCoprime A' (2 * p ^ 2 + A' * (-2)) :=
        ((cop_two_of_odd hA'o).mul_right h1.pow_right).add_mul_left_right _
      convert this using 1; rw [hMdef]; linear_combination (-1) * hA' + hA
    have hc : IsCoprime (A' ^ 2) (p * q * M) := ((h1.mul_right h2).mul_right h3).pow_left
    have e2 : z.num * (p * q * M) = A' ^ 2 * z.den := by
      have : 4 * (z.num * (p * q * M)) = 4 * (A' ^ 2 * z.den) := by
        rw [hA'] at he; linear_combination he
      exact mul_left_cancel₀ (by norm_num) this
    have hdv : A' ^ 2 ∣ z.num := hc.dvd_of_dvd_mul_right ⟨z.den, by rw [← e2]⟩
    have := Int.le_of_dvd (abs_pos.mpr hnum0) ((dvd_abs _ _).mpr hdv)
    rw [hA']; nlinarith
  · have h1 : IsCoprime A M := by
      have : IsCoprime A (2 * p ^ 2 + A * (-1)) :=
        ((cop_two_of_odd hpar).mul_right hAp.pow_right).add_mul_left_right _
      convert this using 1; rw [hMdef, hA]; ring
    have hc : IsCoprime (A ^ 2) (p * q * M) := ((hAp.mul_right hAq).mul_right h1).pow_left
    have hdv : A ^ 2 ∣ z.num * 4 := hc.dvd_of_dvd_mul_right ⟨z.den, by rw [← he]; ring⟩
    have := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hnum0 (by norm_num))) ((dvd_abs _ _).mpr hdv)
    rw [abs_mul] at this; norm_num at this; linarith

/-- `|c| ≤ 5 max(|p|, q)²`. -/
theorem c_bound {p q c : ℤ} (hq : 0 < q) (hc : c ^ 2 = q * p * (p ^ 2 - 17 * q ^ 2)) :
    |c| ≤ 5 * (max |p| q) ^ 2 := by
  set H := max |p| q
  have hp : |p| ≤ H := le_max_left _ _
  have hqH : q ≤ H := le_max_right _ _
  have hH : 0 ≤ H := (abs_nonneg p).trans hp
  have hp2 : p ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hq2 : q ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hq.le hqH 2
  have hM : |p ^ 2 - 17 * q ^ 2| ≤ 25 * H ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg p, sq_nonneg q]
  have hpq : |q * p| ≤ H ^ 2 := by
    rw [abs_mul, abs_of_pos hq, sq]; exact mul_le_mul hqH hp (abs_nonneg _) hH
  have hc2 : c ^ 2 ≤ (5 * H ^ 2) ^ 2 := by
    have : c ^ 2 ≤ |q * p| * |p ^ 2 - 17 * q ^ 2| := by
      rw [hc, ← abs_mul]; exact le_abs_self _
    calc c ^ 2 ≤ |q * p| * |p ^ 2 - 17 * q ^ 2| := this
      _ ≤ H ^ 2 * (25 * H ^ 2) := mul_le_mul hpq hM (abs_nonneg _) (by positivity)
      _ = (5 * H ^ 2) ^ 2 := by ring
  exact abs_le_of_sq_le_sq' hc2 (by positivity) |> fun h => abs_le.mpr h

end TDLean.Millennium.BSD.Q17
