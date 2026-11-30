import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# `y² = x³ − 25x`: the integer arithmetic of the descent (classical)

A rational point `(x, y)` with `x = p/q` in lowest terms has `c = y q² ∈ ℤ` and
`c² = q p (p² − 25 q²)` (`int_coords`). From this:

* `q_sq`: `q` is a square;
* `uclass`: `pq ∈ {±1, ±5} · ℤ²` (the class of `x` mod squares);
* `vclass`: if `x = m²/d²` then `m² − 5d² ∈ {1, 5} · ℤ²` (2-adically, never `2` or `10`);
* `five_cases`: if `5 ∣ p` then `25 ∣ p` or `5 ∣ p/5 ∓ q` (the 5-adic valuation of `c²` is even);
* **`dbl_num`**: if `5 ∤ p`, the numerator of `x(2R) = (p² + 25q²)²/(4pq(p² − 25q²))` has absolute
  value at least `(p² + 25q²)²/4 ≥ max(|p|, q)⁴/4`, and is prime to `5`;
* `num_den_le`: the reduced numerator/denominator of `N/D` are bounded by `|N|`, `D`;
* `c_bound`: `|c| ≤ 5 max(|p|, q)²`.
-/

namespace TDLean.Millennium.BSD.E8

/-! ## Rational points have integral `y q²` -/

theorem int_of_sq_int {z : ℚ} {n : ℤ} (h : z ^ 2 = n) : z = (z.num : ℚ) := by
  have h1 : (z ^ 2).den = 1 := by rw [h]; rfl
  rw [Rat.den_pow] at h1
  have : z.den = 1 := by
    have := z.den_pos
    nlinarith
  exact (Rat.coe_int_num_of_den_eq_one this).symm

theorem int_coords {x y : ℚ} (h : y ^ 2 = x ^ 3 - 25 * x) :
    ∃ c : ℤ, (c : ℚ) = y * (x.den : ℚ) ^ 2 ∧
      c ^ 2 = (x.den : ℤ) * x.num * (x.num ^ 2 - 25 * (x.den : ℤ) ^ 2) := by
  have hq : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have key : (y * (x.den : ℚ) ^ 2) ^ 2 =
      (((x.den : ℤ) * x.num * (x.num ^ 2 - 25 * (x.den : ℤ) ^ 2) : ℤ) : ℚ) := by
    push_cast
    have : y ^ 2 * (x.den : ℚ) ^ 3 = (x.num : ℚ) ^ 3 - 25 * x.num * (x.den : ℚ) ^ 2 := by
      rw [← Rat.mul_den_eq_num]; linear_combination (x.den : ℚ) ^ 3 * h
    linear_combination (x.den : ℚ) * this
  refine ⟨(y * (x.den : ℚ) ^ 2).num, (int_of_sq_int key).symm, ?_⟩
  have := int_of_sq_int key
  have e : (((y * (x.den : ℚ) ^ 2).num ^ 2 : ℤ) : ℚ) =
      (((x.den : ℤ) * x.num * (x.num ^ 2 - 25 * (x.den : ℤ) ^ 2) : ℤ) : ℚ) := by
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

theorem dvd25_cases {g : ℕ} (h : g ∣ 25) : g = 1 ∨ g = 5 ∨ g = 25 := by
  have : g ≤ 25 := Nat.le_of_dvd (by norm_num) h
  interval_cases g <;> simp_all

theorem dvd10_cases {g : ℕ} (h : g ∣ 10) : g = 1 ∨ g = 2 ∨ g = 5 ∨ g = 10 := by
  have : g ≤ 10 := Nat.le_of_dvd (by norm_num) h
  interval_cases g <;> simp_all

theorem natCast_dvd_of {g : ℕ} {n : ℕ} (h : (g : ℤ) ∣ (n : ℤ)) : g ∣ n := Int.natCast_dvd_natCast.mp h

theorem cop_of_gcd {p q : ℤ} (h : Int.gcd p q = 1) : IsCoprime p q :=
  Int.isCoprime_iff_gcd_eq_one.mpr h

theorem prime5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_five

/-- `q` is a square. -/
theorem q_sq {p q c : ℤ} (hq : 0 < q) (hpq : IsCoprime p q)
    (hc : c ^ 2 = q * p * (p ^ 2 - 25 * q ^ 2)) : ∃ d : ℤ, q = d ^ 2 := by
  have h1 : IsCoprime q (p * (p ^ 2 - 25 * q ^ 2)) := by
    apply IsCoprime.mul_right hpq.symm
    have : IsCoprime q (p ^ 2 + q * (-25 * q)) := (hpq.symm.pow_right).add_mul_left_right _
    convert this using 1; ring
  obtain ⟨d, hd | hd⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h1)
    (by rw [hc]; ring)
  · exact ⟨d, hd⟩
  · nlinarith [sq_nonneg d]

/-- **The class of `x = p/q` mod squares is one of `±1, ±5`.** -/
theorem uclass {p q c : ℤ} (hq : 0 < q) (hpq : IsCoprime p q)
    (hc : c ^ 2 = q * p * (p ^ 2 - 25 * q ^ 2)) (hp : p ≠ 0) :
    ∃ n : ℤ, p * q = n ^ 2 ∨ p * q = -n ^ 2 ∨ p * q = 5 * n ^ 2 ∨ p * q = -(5 * n ^ 2) := by
  have hX : p * q ≠ 0 := mul_ne_zero hp hq.ne'
  obtain ⟨n, hn⟩ := sqclass (Y := p ^ 2 - 25 * q ^ 2) (c := c) (by rw [hc]; ring) hX
  -- the gcd divides 25
  set g : ℤ := (Int.gcd (p * q) (p ^ 2 - 25 * q ^ 2) : ℤ) with hgdef
  have hgX : g ∣ p * q := Int.gcd_dvd_left ..
  have hgY : g ∣ p ^ 2 - 25 * q ^ 2 := Int.gcd_dvd_right ..
  have hYq : IsCoprime (p ^ 2 - 25 * q ^ 2) q := by
    have : IsCoprime (p ^ 2 + q * (-25 * q)) q := (hpq.pow_left).add_mul_left_left _
    convert this using 1; ring
  have hgq : IsCoprime g q := hYq.of_isCoprime_of_dvd_left hgY
  have hgp : g ∣ p := hgq.dvd_of_dvd_mul_right hgX
  have hg25 : g ∣ 25 * q ^ 2 := by
    have : g ∣ p ^ 2 - (p ^ 2 - 25 * q ^ 2) := dvd_sub (Dvd.dvd.pow hgp two_ne_zero) hgY
    convert this using 1; ring
  have hg : g ∣ 25 := (hgq.pow_right).dvd_of_dvd_mul_right hg25
  have hg' : Int.gcd (p * q) (p ^ 2 - 25 * q ^ 2) ∣ 25 := by
    have := hg; rw [hgdef] at this; exact_mod_cast this
  rcases dvd25_cases hg' with h | h | h <;> rw [hgdef, h] at hn <;> push_cast at hn
  · rcases hn with hn | hn
    · exact ⟨n, Or.inl (by rw [hn]; ring)⟩
    · exact ⟨n, Or.inr (Or.inl (by rw [hn]; ring))⟩
  · rcases hn with hn | hn
    · exact ⟨n, Or.inr (Or.inr (Or.inl hn))⟩
    · exact ⟨n, Or.inr (Or.inr (Or.inr hn))⟩
  · rcases hn with hn | hn
    · exact ⟨5 * n, Or.inl (by rw [hn]; ring)⟩
    · exact ⟨5 * n, Or.inr (Or.inl (by rw [hn]; ring))⟩

theorem sq_mod8 (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := by
  have : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨
    n % 8 = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem odd_sq_mod8 {n : ℤ} (h : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

theorem even_sq_mod4 {n : ℤ} (h : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  have : n % 4 = 0 ∨ n % 4 = 2 := by omega
  rcases this with h | h <;> simp [pow_two, Int.mul_emod, h]

theorem A_mod8 {m d : ℤ} (hmd : IsCoprime m d) (h2 : (2 : ℤ) ∣ m ^ 2 - 5 * d ^ 2) :
    (m ^ 2 - 5 * d ^ 2) % 8 = 4 := by
  obtain ⟨a, b, hab⟩ := hmd
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hd with hd | hd
  · exfalso
    obtain ⟨m', rfl⟩ := Int.dvd_of_emod_eq_zero hm
    obtain ⟨d', rfl⟩ := Int.dvd_of_emod_eq_zero hd
    have : (2 : ℤ) * (a * m' + b * d') = 1 := by linear_combination hab
    omega
  · have := even_sq_mod4 hm; have := odd_sq_mod8 hd; omega
  · have := odd_sq_mod8 hm; have := even_sq_mod4 hd; omega
  · have := odd_sq_mod8 hm; have := odd_sq_mod8 hd; omega

/-- **If `m⁴ − 25d⁴ = k² ≠ 0` (coprime), then `m² − 5d²` is a square or five times a square.** -/
theorem vclass {m d k : ℤ} (hmd : IsCoprime m d) (hd : d ≠ 0)
    (hk : m ^ 4 - 25 * d ^ 4 = k ^ 2) (hk0 : k ≠ 0) :
    ∃ n : ℤ, m ^ 2 - 5 * d ^ 2 = n ^ 2 ∨ m ^ 2 - 5 * d ^ 2 = 5 * n ^ 2 := by
  set A := m ^ 2 - 5 * d ^ 2 with hA
  set B := m ^ 2 + 5 * d ^ 2 with hB
  have hAB : A * B = k ^ 2 := by rw [hA, hB, ← hk]; ring
  have hBpos : 0 < B := by rw [hB]; nlinarith [sq_nonneg m, pow_pos (sq_pos_of_ne_zero hd) 1]
  have hk2 : 0 < k ^ 2 := by positivity
  have hApos : 0 < A := by
    by_contra hneg; push_neg at hneg; nlinarith
  obtain ⟨n, hn⟩ := sqclass hAB hApos.ne'
  set g : ℤ := (Int.gcd A B : ℤ) with hgdef
  have hgA : g ∣ A := Int.gcd_dvd_left ..
  have hgB : g ∣ B := Int.gcd_dvd_right ..
  have hg10 : g ∣ 10 := by
    obtain ⟨a, b, hab⟩ := (hmd.pow (m := 2) (n := 2))
    have e : (10 : ℤ) = 5 * a * (A + B) + b * (B - A) := by
      rw [hA, hB]; linear_combination (-10) * hab
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_add hgA hgB) _) (dvd_mul_of_dvd_right (dvd_sub hgB hgA) _)
  have hg' : Int.gcd A B ∣ 10 := by
    have := hg10; rw [hgdef] at this; exact_mod_cast this
  have hgpos : 0 ≤ g := by rw [hgdef]; positivity
  -- the negative sign is impossible
  have hn' : A = g * n ^ 2 := by
    rcases hn with hn | hn
    · exact hn
    · exfalso; nlinarith [sq_nonneg n]
  have h2 : ∀ r : ℤ, A ≠ 2 * r ^ 2 := by
    intro r hr
    have h8 := A_mod8 hmd (by rw [← hA, hr]; exact ⟨r ^ 2, rfl⟩)
    rw [← hA, hr] at h8
    have := sq_mod8 r
    omega
  have h10 : ∀ r : ℤ, A ≠ 10 * r ^ 2 := by
    intro r hr
    have h8 := A_mod8 hmd (by rw [← hA, hr]; exact ⟨5 * r ^ 2, by ring⟩)
    rw [← hA, hr] at h8
    have := sq_mod8 r
    omega
  rcases dvd10_cases hg' with h | h | h | h
  · exact ⟨n, Or.inl (by rw [hn', hgdef, h]; ring)⟩
  · exfalso; apply h2 n; rw [hn', hgdef, h]; push_cast; ring
  · exact ⟨n, Or.inr (by rw [hn', hgdef, h]; push_cast; ring)⟩
  · exfalso; apply h10 n; rw [hn', hgdef, h]; push_cast; ring

/-! ## The 5-adic cases -/

/-- If `5 ∣ p` then `25 ∣ p` or `p/5 ≡ ±q (mod 5)`: otherwise `v₅(c²) = 3`. -/
theorem five_cases {p q c p1 : ℤ} (hpq : IsCoprime p q)
    (hc : c ^ 2 = q * p * (p ^ 2 - 25 * q ^ 2)) (hp : p = 5 * p1) :
    5 ∣ p1 ∨ 5 ∣ p1 - q ∨ 5 ∣ p1 + q := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hq : ¬ (5 : ℤ) ∣ q := by
    intro h5
    obtain ⟨a, b, hab⟩ := hpq
    have : (5 : ℤ) ∣ a * p + b * q := dvd_add (dvd_mul_of_dvd_right ⟨p1, hp⟩ _)
      (dvd_mul_of_dvd_right h5 _)
    rw [hab] at this; norm_num at this
  set K := q * p1 * ((p1 - q) * (p1 + q)) with hK
  have hK5 : ¬ (5 : ℤ) ∣ K := by
    intro h
    rcases prime5.dvd_or_dvd h with h | h
    · rcases prime5.dvd_or_dvd h with h | h
      · exact hq h
      · exact h1 h
    · rcases prime5.dvd_or_dvd h with h | h
      · exact h2 h
      · exact h3 h
  have hc' : c ^ 2 = 125 * K := by rw [hc, hp, hK]; ring
  have hc5 : (5 : ℤ) ∣ c := prime5.dvd_of_dvd_pow (n := 2) ⟨25 * K, by rw [hc']; ring⟩
  obtain ⟨c1, rfl⟩ := hc5
  have e1 : c1 ^ 2 = 5 * K := mul_left_cancel₀ (by norm_num : (25 : ℤ) ≠ 0)
    (by linear_combination hc')
  obtain ⟨c2, rfl⟩ : (5 : ℤ) ∣ c1 := prime5.dvd_of_dvd_pow (n := 2) ⟨K, by rw [e1]⟩
  exact hK5 ⟨c2 ^ 2, mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0) (by linear_combination -e1)⟩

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

/-! ## The doubling numerator -/

theorem cop_two_of_odd {A : ℤ} (h : A % 2 = 1) : IsCoprime A 2 :=
  ⟨1, -(A / 2), by have := Int.emod_add_mul_ediv A 2; linarith⟩

/-- **The numerator of `x(2R)`**, for `x(R) = p/q` with `5 ∤ p`. -/
theorem dbl_num {p q : ℤ} (hq : 0 < q) (hpq : IsCoprime p q) (h5 : ¬ (5 : ℤ) ∣ p) (hp : p ≠ 0)
    (hM : p ^ 2 - 25 * q ^ 2 ≠ 0) :
    (p ^ 2 + 25 * q ^ 2) ^ 2 ≤
        4 * |(((((p ^ 2 + 25 * q ^ 2) ^ 2 : ℤ) : ℚ) / ((4 * p * q * (p ^ 2 - 25 * q ^ 2) : ℤ) : ℚ))).num| ∧
      ¬ (5 : ℤ) ∣ (((((p ^ 2 + 25 * q ^ 2) ^ 2 : ℤ) : ℚ) /
        ((4 * p * q * (p ^ 2 - 25 * q ^ 2) : ℤ) : ℚ))).num := by
  set A := p ^ 2 + 25 * q ^ 2 with hA
  set M := p ^ 2 - 25 * q ^ 2 with hMdef
  set z : ℚ := (((A ^ 2 : ℤ) : ℚ) / ((4 * p * q * M : ℤ) : ℚ)) with hz
  have hD : 4 * p * q * M ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) hq.ne') hM
  have he : z.num * (4 * p * q * M) = A ^ 2 * z.den := num_mul_eq hD
  have hcop := num_den_cop z
  have hApos : 0 < A := by rw [hA]; positivity
  have hnumN : z.num ∣ A ^ 2 := hcop.dvd_of_dvd_mul_right ⟨4 * p * q * M, by rw [← he]⟩
  have hnum0 : z.num ≠ 0 := by
    intro h0; rw [h0, zero_mul] at he
    have : (A ^ 2 * z.den : ℤ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hApos.ne') (by exact_mod_cast z.den_nz)
    exact this he.symm
  have h5A : ¬ (5 : ℤ) ∣ A := by
    intro h; apply h5
    have : (5 : ℤ) ∣ A - 5 * (5 * q ^ 2) := dvd_sub h (dvd_mul_right _ _)
    have : (5 : ℤ) ∣ p ^ 2 := by convert this using 1; rw [hA]; ring
    exact prime5.dvd_of_dvd_pow this
  refine ⟨?_, fun h => h5A (prime5.dvd_of_dvd_pow (h.trans hnumN))⟩
  have hAp : IsCoprime A p := by
    have h25 : IsCoprime (25 : ℤ) p := by
      have : IsCoprime (5 : ℤ) p := (Prime.coprime_iff_not_dvd prime5).mpr h5
      have := this.pow_left (m := 2); norm_num at this; try exact this
    have : IsCoprime (25 * q ^ 2 + p * p) p := (h25.mul_left (hpq.symm.pow_left)).add_mul_left_left _
    convert this using 1; rw [hA]; ring
  have hAq : IsCoprime A q := by
    have : IsCoprime (p ^ 2 + q * (25 * q)) q := (hpq.pow_left).add_mul_left_left _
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
theorem c_bound {p q c : ℤ} (hq : 0 < q) (hc : c ^ 2 = q * p * (p ^ 2 - 25 * q ^ 2)) :
    |c| ≤ 5 * (max |p| q) ^ 2 := by
  set H := max |p| q
  have hp : |p| ≤ H := le_max_left _ _
  have hqH : q ≤ H := le_max_right _ _
  have hH : 0 ≤ H := (abs_nonneg p).trans hp
  have hp2 : p ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hq2 : q ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ hq.le hqH 2
  have hM : |p ^ 2 - 25 * q ^ 2| ≤ 25 * H ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg p, sq_nonneg q]
  have hpq : |q * p| ≤ H ^ 2 := by
    rw [abs_mul, abs_of_pos hq, sq]; exact mul_le_mul hqH hp (abs_nonneg _) hH
  have hc2 : c ^ 2 ≤ (5 * H ^ 2) ^ 2 := by
    have : c ^ 2 ≤ |q * p| * |p ^ 2 - 25 * q ^ 2| := by
      rw [hc, ← abs_mul]; exact le_abs_self _
    calc c ^ 2 ≤ |q * p| * |p ^ 2 - 25 * q ^ 2| := this
      _ ≤ H ^ 2 * (25 * H ^ 2) := mul_le_mul hpq hM (abs_nonneg _) (by positivity)
      _ = (5 * H ^ 2) ^ 2 := by ring
  exact abs_le_of_sq_le_sq' hc2 (by positivity) |> fun h => abs_le.mpr h

end TDLean.Millennium.BSD.E8
