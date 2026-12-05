import TDLean.Millennium.QRChoiceFreeC5
import TDLean.Millennium.HeckeC5Split

/-!
# Hecke C5-5: the elementary number theory of `p ≡ 1 (mod 8)`

Piece **C5-5** of `docs/c5_scoping.md` (§1.3 "Number theory", §1.4), choice-free.

## Setting

`p` an odd prime (`TDLean.Factor.EuclidLoop.IsPrime p`), `p ≡ 1 (mod 8)`, `p = a₀² + b₀²` with
`π = a₀ + b₀ i` **primary** (`b₀` even, `a₀ + b₀ ≡ 1 (mod 4)`), and `r ∈ [0, p)` with
`r² ≡ −1 (mod p)` (in C5: `r ≡ i (mod π)`); `r' = p − r` is the other square root of `−1`.

## Results

* `four_dvd_b`, `a_mod_four`: `4 ∣ b₀` and `a₀ ≡ 1 (mod 4)`, hence `4 ∣ π − 1` and `4 ∣ π̄ − 1`.
* `leg_r`: `(r/p) = 1` (Euler's criterion: `r^{(p−1)/2} = (r⁴)^{(p−1)/8} ≡ 1`);
  `leg_pm1`: `(−1/p) = ((p−1)/p) = 1`; `leg_r'`: `((p − r)/p) = 1`.
* `leg_c`: `(c/p) = 1` for `c ≡ 2a₀ (mod p)` (from `QRCF.leg_two_a0`, quadratic reciprocity).
* Residue arithmetic on `ℕ` labels: `mod_of_dvd` (`p ∣ a − b ⇒ a % p = b % p`), `mm_red`
  (`m·(n·x mod p) mod p = k·x mod p` when `m·n ≡ k`), the multiplier table of the `μ₄`-action
  (`r·r ≡ p−1`, `r·r' ≡ 1`, `(p−1)·r ≡ r'`, …), and `mul_mod_ne_zero` (units preserve `≠ 0`).

Choice-free (`[propext, Quot.sound]` or less; guards at the end).
-/

namespace TDLean.Millennium.HeckeC5NT

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF (leg leg_mul leg_dvd leg_unit leg_periodic leg_congr euler_leg
  leg_neg_one leg_le small_zero cast_nat_mod eq_of_dvd_lt zdvd_mul not_dvd_of_lt)

/-! ## 1. `π ≡ 1 (mod 4)` -/

theorem sq_mod_two (m : ℤ) : (m * m) % 2 = m % 2 := by
  rw [Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one m with h | h <;> rw [h] <;> rfl

/-- `4 ∣ b₀` for `p = a₀² + b₀² ≡ 1 (mod 8)` with `b₀` even. -/
theorem four_dvd_b {p : ℕ} {a₀ b₀ : ℤ} (h8 : p % 8 = 1) (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2)
    (hb : b₀ % 2 = 0) : b₀ % 4 = 0 := by
  have ha : a₀ % 2 = 1 := by
    have h1 := sq_mod_two a₀
    have h2 := sq_mod_two b₀
    have e : (p : ℤ) = a₀ * a₀ + b₀ * b₀ := by rw [hsum]; ring
    have hp2 : (p : ℤ) % 2 = 1 := by omega
    clear hsum
    generalize a₀ * a₀ = A at *
    generalize b₀ * b₀ = B at *
    omega
  have hk : a₀ = 2 * (a₀ / 2) + 1 := by omega
  have hm : b₀ = 2 * (b₀ / 2) := by omega
  generalize a₀ / 2 = k at hk
  generalize b₀ / 2 = m at hm
  subst hk hm
  have e : (p : ℤ) = 4 * (k * k + k) + 4 * (m * m) + 1 := by rw [hsum]; ring
  have h1 := sq_mod_two k
  have h2 := sq_mod_two m
  have hp8 : (p : ℤ) % 8 = 1 := by omega
  clear hsum
  generalize k * k = K at *
  generalize m * m = M at *
  omega

/-- `a₀ ≡ 1 (mod 4)` for `π` primary (`a₀ + b₀ ≡ 1 (mod 4)`) once `4 ∣ b₀`. -/
theorem a_mod_four {p : ℕ} {a₀ b₀ : ℤ} (h8 : p % 8 = 1) (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2)
    (hb : b₀ % 2 = 0) (hprim : (a₀ + b₀) % 4 = 1) : a₀ % 4 = 1 := by
  have := four_dvd_b h8 hsum hb
  omega

/-! ## 2. Quadratic characters of the `μ₄` residues -/

theorem dvd_pow_sub_one {p u : ℤ} (h : p ∣ u - 1) : ∀ j : ℕ, p ∣ u ^ j - 1
  | 0 => ⟨0, by ring⟩
  | j + 1 => by
    obtain ⟨a, ha⟩ := dvd_pow_sub_one h j
    obtain ⟨b, hb⟩ := h
    exact ⟨u * a + b, by rw [pow_succ]; linear_combination u * ha + hb⟩

theorem prime3 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) : 3 ≤ p := by
  have := hp.1; omega

/-- **`(r/p) = 1`** for `r² ≡ −1 (mod p)`, `p ≡ 1 (mod 8)`. -/
theorem leg_r {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) {r : ℤ} (hr : (p : ℤ) ∣ r ^ 2 + 1) :
    leg p r = 1 := by
  have h3 := prime3 hp h8
  have hj : (p - 1) / 2 = 4 * ((p - 1) / 8) := by omega
  obtain ⟨a, ha⟩ := euler_leg hp h3 r
  rw [hj, pow_mul] at ha
  have h4 : (p : ℤ) ∣ r ^ 4 - 1 := by
    obtain ⟨t, ht⟩ := hr
    exact ⟨t * (r ^ 2 - 1), by linear_combination (r ^ 2 - 1) * ht⟩
  obtain ⟨b, hb⟩ := dvd_pow_sub_one h4 ((p - 1) / 8)
  have l := leg_le hp h3 r
  have := small_zero h3 (d := 1 - leg p r) (by omega) (by omega)
    ⟨a - b, by linear_combination ha - hb⟩
  omega

/-- `((p − 1)/p) = 1` for `p ≡ 1 (mod 4)`. -/
theorem leg_pm1 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) : leg p ((p - 1 : ℕ) : ℤ) = 1 := by
  have h3 := prime3 hp h8
  rw [leg_congr p (v := -1) ⟨1, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩]
  exact leg_neg_one hp (by omega)

/-- `((p − r)/p) = 1`. -/
theorem leg_r' {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) {r : ℕ} (hrp : r ≤ p)
    (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) : leg p ((p - r : ℕ) : ℤ) = 1 := by
  have h3 := prime3 hp h8
  rw [leg_congr p (v := -1 * (r : ℤ)) ⟨1, by rw [Nat.cast_sub hrp]; ring⟩, leg_mul hp h3,
    leg_neg_one hp (by omega), leg_r hp h8 hr, Int.one_mul]

/-- **`(c/p) = 1`** for `c ≡ 2a₀ (mod p)` (quadratic reciprocity, `QRCF.leg_two_a0`). -/
theorem leg_c {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) {a₀ b₀ : ℤ}
    (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb : b₀ % 2 = 0) (hprim : (a₀ + b₀) % 4 = 1)
    {c : ℤ} (hc : (p : ℤ) ∣ c - 2 * a₀) : leg p c = 1 := by
  have ha : a₀ % 2 = 1 := by have := a_mod_four h8 hsum hb hprim; omega
  rw [leg_congr p hc]
  exact TDLean.Millennium.BSD.QRCF.leg_two_a0 hp h8 hsum ha

/-- `p ∤ c` when `(c/p) = 1`. -/
theorem not_dvd_of_leg_one {p : ℕ} (hp : IsPrime p) {c : ℤ} (h : leg p c = 1) :
    ¬ (p : ℤ) ∣ c := fun hd => by rw [leg_dvd hp hd] at h; exact absurd h (by decide)

/-! ## 3. Residue arithmetic on `ℕ` labels -/

/-- `p ∣ a − b ⇒ a % p = b % p`. -/
theorem mod_of_dvd {p a b : ℕ} (hp0 : 0 < p) (h : (p : ℤ) ∣ (a : ℤ) - b) : a % p = b % p := by
  obtain ⟨q1, hq1⟩ := cast_nat_mod a p
  obtain ⟨q2, hq2⟩ := cast_nat_mod b p
  obtain ⟨k, hk⟩ := h
  exact eq_of_dvd_lt (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)
    ⟨k - q1 + q2, by rw [hq1, hq2]; linear_combination hk⟩

/-- `m·(n·x mod p) mod p = k·x mod p` when `m·n ≡ k (mod p)`. -/
theorem mm_red {p m n k : ℕ} (hp0 : 0 < p) (h : (p : ℤ) ∣ (m : ℤ) * n - k) (x : ℕ) :
    m * (n * x % p) % p = k * x % p := by
  apply mod_of_dvd hp0
  obtain ⟨q, hq⟩ := cast_nat_mod (n * x) p
  obtain ⟨t, ht⟩ := h
  refine ⟨t * x - m * q, ?_⟩
  rw [Nat.cast_mul m, hq]
  simp only [Nat.cast_mul]
  linear_combination (x : ℤ) * ht

theorem mod_self_lt {p x : ℕ} (hx : x < p) : x % p = x := Nat.mod_eq_of_lt hx

theorem one_mul_mod {p x : ℕ} (hx : x < p) : 1 * x % p = x := by
  rw [Nat.one_mul, Nat.mod_eq_of_lt hx]

/-- `p ∤ r` for `r² ≡ −1`. -/
theorem not_dvd_r {p : ℕ} (hp : IsPrime p) {r : ℕ} (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) :
    ¬ (p : ℤ) ∣ (r : ℤ) := by
  intro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := hr
  have h1 : (p : ℤ) ∣ 1 := ⟨b - p * a * a, by rw [ha] at hb; linear_combination hb⟩
  have h2 := Int.le_of_dvd (by decide) h1
  have := hp.1
  omega

/-- A unit times a nonzero label is a nonzero label. -/
theorem mul_mod_ne_zero {p m x : ℕ} (hp : IsPrime p) (hm : ¬ (p : ℤ) ∣ (m : ℤ)) (hx0 : x ≠ 0)
    (hx : x < p) : m * x % p ≠ 0 := by
  intro h
  obtain ⟨q, hq⟩ := cast_nat_mod (m * x) p
  rw [h] at hq
  push_cast at hq
  rcases zdvd_mul hp (m : ℤ) (x : ℤ) ⟨q, by linear_combination -hq⟩ with h' | h'
  · exact hm h'
  · exact not_dvd_of_lt (Nat.pos_of_ne_zero hx0) hx h'

section mult

variable {p r : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1)
include hrp hr

/-! The multiplier table of `{1, r, p − 1, p − r}` (`r' = p − r`). -/

theorem cg_rr : (p : ℤ) ∣ (r : ℤ) * r - (p - 1 : ℕ) := by
  obtain ⟨t, ht⟩ := hr
  exact ⟨t - 1, by rw [Nat.cast_sub (by omega)]; push_cast; linear_combination ht⟩

theorem cg_r'r' : (p : ℤ) ∣ ((p - r : ℕ) : ℤ) * (p - r : ℕ) - (p - 1 : ℕ) := by
  obtain ⟨t, ht⟩ := hr
  exact ⟨p - 2 * r + t - 1, by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linear_combination ht⟩

theorem cg_rr' : (p : ℤ) ∣ (r : ℤ) * (p - r : ℕ) - (1 : ℕ) := by
  obtain ⟨t, ht⟩ := hr
  exact ⟨r - t, by rw [Nat.cast_sub (by omega)]; push_cast; linear_combination -ht⟩

theorem cg_r'r : (p : ℤ) ∣ ((p - r : ℕ) : ℤ) * r - (1 : ℕ) := by
  obtain ⟨t, ht⟩ := hr
  exact ⟨r - t, by rw [Nat.cast_sub (by omega)]; push_cast; linear_combination -ht⟩

theorem cg_m1r : (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) * r - (p - r : ℕ) := by
  exact ⟨r - 1, by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring⟩

theorem cg_rm1 : (p : ℤ) ∣ (r : ℤ) * (p - 1 : ℕ) - (p - r : ℕ) := by
  exact ⟨r - 1, by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring⟩

theorem cg_m1r' : (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) * (p - r : ℕ) - r := by
  exact ⟨p - r - 1, by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring⟩

theorem cg_r'm1 : (p : ℤ) ∣ ((p - r : ℕ) : ℤ) * (p - 1 : ℕ) - r := by
  exact ⟨p - r - 1, by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring⟩

theorem cg_m1m1 : (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) * (p - 1 : ℕ) - (1 : ℕ) := by
  exact ⟨p - 2, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩

/-- `r' = p − r` is again a square root of `−1`. -/
theorem r'_sq : (p : ℤ) ∣ ((p - r : ℕ) : ℤ) ^ 2 + 1 := by
  obtain ⟨t, ht⟩ := hr
  exact ⟨p - 2 * r + t, by rw [Nat.cast_sub (by omega)]; linear_combination ht⟩

end mult

theorem not_dvd_pm1 {p : ℕ} (hp : IsPrime p) : ¬ (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) :=
  not_dvd_of_lt (by have := hp.1; omega) (by have := hp.1; omega)

end TDLean.Millennium.HeckeC5NT

/-- info: 'TDLean.Millennium.HeckeC5NT.four_dvd_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NT.four_dvd_b
/-- info: 'TDLean.Millennium.HeckeC5NT.a_mod_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NT.a_mod_four
/-- info: 'TDLean.Millennium.HeckeC5NT.leg_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NT.leg_r
/-- info: 'TDLean.Millennium.HeckeC5NT.leg_pm1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NT.leg_pm1
/-- info: 'TDLean.Millennium.HeckeC5NT.leg_r'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NT.leg_r'
/-- info: 'TDLean.Millennium.HeckeC5NT.leg_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NT.leg_c
/-- info: 'TDLean.Millennium.HeckeC5NT.mm_red' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NT.mm_red
/-- info: 'TDLean.Millennium.HeckeC5NT.mul_mod_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5NT.mul_mod_ne_zero
