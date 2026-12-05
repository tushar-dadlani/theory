import TDLean.Millennium.BSDp1Leg
import TDLean.Millennium.BSDpRoot

/-!
# Barrucand–Cohn, the congruence: `(−4)^{(p−1)/8} ≡ (−1)^y (mod p)` for `p = x² + 8y²`, choice-free

For a prime `p ≡ 1 (mod 8)` and **any** representation `p = x² + 8y²` (`x, y ∈ ℕ`):

* `leg_x`: `(x/p) = χ₈(x)` (`= (2/x)`): for each prime `q ∣ x`, `(q/p) = (p/q) = (8y²/q) = (2/q)`
  by `QRCF.qr_one_mod4` and the second supplement `MCx.leg_two_mod8`; then multiplicativity
  (`leg_of_primes`, prime factor by prime factor, no Jacobi symbol);
* `leg_y`: `(y/p) = 1` (`(q/p) = (p/q) = (x²/q) = 1`, `P1.leg_dvd_one`);
* `four_pow`: `4^{(p−1)/8} ≡ (x/p)(y/p) (mod p)`: Euler's criterion on `x⁴ ≡ 64y⁴`, with
  `2^{(p−1)/2} ≡ (2/p) = 1`;
* **`bc_cong`**: `(−4)^{(p−1)/8} ≡ (−1)^y (mod p)`, since `(p−1)/8 ≡ (x² − 1)/8 + y (mod 2)` and
  `χ₈(x) = (−1)^{(x²−1)/8}`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.BC

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.P1 (three_leP1 leg_two_p1 leg_dvd_one leg_of_cong dvd_pow_subP1)

/-! ## 1. The character `χ₈` -/

/-- `χ₈` on residues mod 8. -/
def c8r (r : ℕ) : ℤ := if r = 1 ∨ r = 7 then 1 else if r = 3 ∨ r = 5 then -1 else 0

/-- `χ₈(n) = (2/n)`. -/
def c8 (n : ℕ) : ℤ := c8r (n % 8)

theorem c8r_mul : ∀ x, x < 8 → ∀ y, y < 8 → c8r ((x * y) % 8) = c8r x * c8r y := by decide

theorem c8_mul (a b : ℕ) : c8 (a * b) = c8 a * c8 b := by
  unfold c8
  rw [Nat.mul_mod]
  exact c8r_mul _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide))

theorem c8_one : c8 1 = 1 := rfl

/-- The second supplement as `χ₈`: `(2/q) = χ₈(q)` for an odd prime `q`. -/
theorem leg_two_c8 {q : ℕ} (hq : IsPrime q) (h3 : 3 ≤ q) : leg q 2 = c8 q := by
  rw [MCx.leg_two_mod8 hq h3]
  unfold c8 c8r
  have hodd := prime_odd hq h3
  by_cases h1 : q % 8 = 1 ∨ q % 8 = 7
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1, if_pos (by omega)]

/-! ## 2. `leg p m` from its values at the prime factors of `m` -/

/-- **Multiplicativity, prime by prime**: if `leg p q = χ q` for every prime `q ∣ m` and `χ` is
completely multiplicative, then `leg p m = χ m` (`m > 0`). -/
theorem leg_of_primes {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (χ : ℕ → ℤ) (h1 : χ 1 = 1)
    (hmul : ∀ a b, χ (a * b) = χ a * χ b) :
    ∀ D : ℕ, 0 < D → (∀ l : ℕ, IsPrime l → l ∣ D → leg p (l : ℤ) = χ l) →
      leg p (D : ℤ) = χ D := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro hD0 H
    by_cases hD1 : D = 1
    · subst hD1; rw [h1]; exact leg_one hp h3
    have hD2 : 2 ≤ D := by omega
    have hl := TDLean.Factor.EuclidLoop.lf_spec hD2
    have hlp := TDLean.Factor.EuclidLoop.lf_prime hD2
    generalize TDLean.Factor.EuclidLoop.lf D = l at hl hlp
    obtain ⟨hl2, ⟨m', hm'⟩, _⟩ := hl
    have hm'0 : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with e | e
      · rw [e, Nat.mul_zero] at hm'; omega
      · exact e
    have hmlt : m' < D := by
      rw [hm']
      have := Nat.mul_le_mul_right m' (show 2 ≤ l from hl2)
      omega
    have hm'H : ∀ q : ℕ, IsPrime q → q ∣ m' → leg p (q : ℤ) = χ q := fun q hq hqm =>
      H q hq (Nat.dvd_trans hqm ⟨l, by rw [hm', Nat.mul_comm]⟩)
    rw [hm', Nat.cast_mul, leg_mul hp h3, H l hlp ⟨m', hm'⟩, ih m' hmlt hm'0 hm'H, hmul]

/-! ## 3. The representation `p = x² + 8y²`: basic facts -/

section Rep

variable {p x y : ℕ}

theorem x_odd (h8 : p % 8 = 1) (h : p = x ^ 2 + 8 * y ^ 2) : x % 2 = 1 := by
  have := sq_parP x
  omega

theorem y_pos (hp : IsPrime p) (h : p = x ^ 2 + 8 * y ^ 2) : 0 < y := by
  rcases Nat.eq_zero_or_pos y with e | e
  · exfalso
    subst e
    rw [show 0 ^ 2 = 0 by rfl, Nat.mul_zero, Nat.add_zero] at h
    have h2 := hp.1
    rcases hp.2 x ⟨x, by rw [h, Nat.pow_two]⟩ with e1 | e1
    · subst e1; rw [h] at h2; exact absurd h2 (by decide)
    · have : x * 1 = x * x := by rw [Nat.mul_one, ← Nat.pow_two, ← h, e1]
      have := Nat.eq_of_mul_eq_mul_left (by omega) this
      omega
  · exact e

theorem x_pos (h8 : p % 8 = 1) (h : p = x ^ 2 + 8 * y ^ 2) : 0 < x := by
  have := x_odd h8 h; omega

theorem x_lt (hp : IsPrime p) (h : p = x ^ 2 + 8 * y ^ 2) : x < p := by
  have hy := y_pos hp h
  have h1 := le_sq_self x
  have h2 : 1 ≤ y ^ 2 := Nat.pow_pos hy
  omega

theorem y_lt (hp : IsPrime p) (h : p = x ^ 2 + 8 * y ^ 2) : y < p := by
  have hy := y_pos hp h
  have h1 := le_sq_self y
  omega

/-- A prime `q` dividing `x` or `y` is not `p`, and does not divide both. -/
theorem prime_ne_p {q : ℕ} (_hq : IsPrime q) {z : ℕ} (hz : 0 < z) (hzp : z < p) (hqz : q ∣ z) :
    q ≠ p := by
  intro e; subst e
  have := Nat.le_of_dvd hz hqz
  omega

theorem not_dvd_both (hp : IsPrime p) (h : p = x ^ 2 + 8 * y ^ 2) {q : ℕ} (hq : IsPrime q)
    (hx : q ∣ x) (hy : q ∣ y) : False := by
  have hqp : q ∣ p := by
    rw [h, Nat.pow_two, Nat.pow_two]
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd hx x)
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hy y) 8)
  rcases hp.2 q hqp with e | e
  · have := hq.1; omega
  · exact prime_ne_p hq (y_pos hp h) (y_lt hp h) hy e

theorem int_not_dvd {q z : ℕ} (hq : ¬ q ∣ z) : ¬ (q : ℤ) ∣ (z : ℤ) := fun h =>
  hq (Int.ofNat_dvd.mp h)

/-! ## 4. `(x/p) = χ₈(x)` and `(y/p) = 1` -/

theorem leg_x (hp : IsPrime p) (h8 : p % 8 = 1) (h : p = x ^ 2 + 8 * y ^ 2) :
    leg p (x : ℤ) = c8 x := by
  have h3 := three_leP1 hp h8
  have hxo := x_odd h8 h
  apply leg_of_primes hp h3 c8 c8_one c8_mul x (x_pos h8 h)
  intro q hq hqx
  have hq3 : 3 ≤ q := by
    have := hq.1
    rcases Nat.lt_or_ge q 3 with e | e
    · exfalso
      have e2 : q = 2 := by omega
      subst e2
      obtain ⟨c, hc⟩ := hqx
      omega
    · exact e
  have hne := prime_ne_p hq (x_pos h8 h) (x_lt hp h) hqx
  rw [QRCF.qr_one_mod4 hp hq (by omega) hq3 (Ne.symm hne)]
  -- `(p/q) = (2 · (2y)²/q) = (2/q)`
  have hqy : ¬ (q : ℤ) ∣ (2 * y : ℤ) := by
    intro hd
    rcases zdvd_mul hq 2 (y : ℤ) hd with e | e
    · exact not_dvd_small hq3 (by decide) (by decide) e
    · exact not_dvd_both hp h hq hqx (Int.ofNat_dvd.mp e)
  have hcong : (q : ℤ) ∣ (p : ℤ) - (2 * y : ℤ) ^ 2 * 2 := by
    obtain ⟨c, hc⟩ := hqx
    refine ⟨c * x, ?_⟩
    rw [h, hc]; push_cast; ring
  rw [leg_congr q hcong, leg_sq_mul hq hq3 _ _ hqy, leg_two_c8 hq hq3]

theorem leg_y (hp : IsPrime p) (h8 : p % 8 = 1) (h : p = x ^ 2 + 8 * y ^ 2) :
    leg p (y : ℤ) = 1 := by
  apply leg_dvd_one hp h8 y (y_pos hp h)
  intro l hl hl3 hly
  have hlx : ¬ (l : ℤ) ∣ (x : ℤ) := fun hd => not_dvd_both hp h hl (Int.ofNat_dvd.mp hd) hly
  apply leg_of_cong hl hl3 (D := 1) (T := (x : ℤ)) (not_dvd_small hl3 (by decide) (by decide)) hlx
  obtain ⟨c, hc⟩ := hly
  refine ⟨8 * c * y, ?_⟩
  rw [h, hc]; push_cast; ring

/-! ## 5. `4^{(p−1)/8} ≡ χ₈(x)` -/

theorem four_pow (hp : IsPrime p) (h8 : p % 8 = 1) (h : p = x ^ 2 + 8 * y ^ 2) :
    (p : ℤ) ∣ 4 ^ ((p - 1) / 8) - c8 x := by
  have h3 := three_leP1 hp h8
  have hk : (p - 1) / 2 = 4 * ((p - 1) / 8) := by omega
  generalize (p - 1) / 8 = K at hk
  have e1 := euler_leg hp h3 (x : ℤ)
  have e2 := euler_leg hp h3 (y : ℤ)
  have e3 := euler_leg hp h3 2
  rw [leg_x hp h8 h, hk, pow_mul] at e1
  rw [leg_y hp h8 h, hk, pow_mul] at e2
  rw [leg_two_p1 hp h8, hk, pow_mul] at e3
  have hpz : (p : ℤ) = (x : ℤ) ^ 2 + 8 * (y : ℤ) ^ 2 := by rw [h]; push_cast; ring
  have e4 : (p : ℤ) ∣ (x : ℤ) ^ 4 - 4 * 2 ^ 4 * (y : ℤ) ^ 4 :=
    ⟨(x : ℤ) ^ 2 - 8 * (y : ℤ) ^ 2, by rw [hpz]; ring⟩
  have e5 := dvd_pow_subP1 e4 K
  rw [mul_pow, mul_pow] at e5
  obtain ⟨a, ha⟩ := e1
  obtain ⟨b, hb⟩ := e2
  obtain ⟨c, hc⟩ := e3
  obtain ⟨d, hd⟩ := e5
  generalize ((x : ℤ) ^ 4) ^ K = A at ha hd
  generalize ((y : ℤ) ^ 4) ^ K = B at hb hd
  generalize ((2 : ℤ) ^ 4) ^ K = S at hc hd
  generalize (4 : ℤ) ^ K = F at hd ⊢
  exact ⟨a - d - F * S * b - F * c, by linear_combination ha - hd - F * S * hb - F * hc⟩

/-! ## 6. The parity of `(p − 1)/8` -/

theorem sq16_a : ∀ r, r < 16 → r % 8 = 1 ∨ r % 8 = 7 → r ^ 2 % 16 = 1 := by decide
theorem sq16_b : ∀ r, r < 16 → r % 8 = 3 ∨ r % 8 = 5 → r ^ 2 % 16 = 9 := by decide

theorem sign_eq (h8 : p % 8 = 1) (h : p = x ^ 2 + 8 * y ^ 2) :
    (-1 : ℤ) ^ ((p - 1) / 8) * c8 x = (-1) ^ y := by
  have hxo := x_odd h8 h
  have hpm : x ^ 2 % 16 = (x % 16) ^ 2 % 16 := Nat.pow_mod x 2 16
  have hy2 := sq_parP y
  have h16 : x % 16 < 16 := Nat.mod_lt _ (by decide)
  have h168 : x % 16 % 8 = x % 8 := by omega
  unfold c8 c8r
  by_cases h1 : x % 8 = 1 ∨ x % 8 = 7
  · rw [if_pos h1, Int.mul_one]
    have hs := sq16_a (x % 16) h16 (by rw [h168]; exact h1)
    exact QRCF.neg_one_pow_par (by omega)
  · have h2 : x % 8 = 3 ∨ x % 8 = 5 := by omega
    rw [if_neg h1, if_pos h2]
    have hs := sq16_b (x % 16) h16 (by rw [h168]; exact h2)
    rw [QRCF.neg_one_pow_par (m := (p - 1) / 8) (n := y + 1) (by omega), pow_succ]
    ring

/-! ## 7. The congruence -/

/-- **Barrucand–Cohn's congruence**: for a prime `p ≡ 1 (mod 8)` and any `p = x² + 8y²`,
`(−4)^{(p−1)/8} ≡ (−1)^y (mod p)`. -/
theorem bc_cong (hp : IsPrime p) (h8 : p % 8 = 1) (h : p = x ^ 2 + 8 * y ^ 2) :
    (p : ℤ) ∣ (-4) ^ ((p - 1) / 8) - (-1) ^ y := by
  obtain ⟨a, ha⟩ := four_pow hp h8 h
  have hs := sign_eq h8 h
  rw [show (-4 : ℤ) = -1 * 4 by rfl, mul_pow, ← hs]
  exact ⟨(-1) ^ ((p - 1) / 8) * a, by linear_combination (-1 : ℤ) ^ ((p - 1) / 8) * ha⟩

end Rep

end TDLean.Millennium.BSD.BC
