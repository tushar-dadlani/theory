import TDLean.Millennium.QRChoiceFree
import TDLean.Millennium.BSDpGenocchi

/-!
# The quartic condition for the second descent on `y² = x³ − p²x`, `p ≡ 1 (mod 8)`, choice-free

For a prime `p ≡ 1 (mod 8)` let

  **`Zhao p`** : `(−4)^{(p−1)/8} ≢ 1 (mod p)`.

By Barrucand–Cohn (1969) this is exactly `p ≠ x² + 32y²` (the family of Razar 1974 / Zhao 2001,
`docs/rank0_p1mod8_scoping.md`; checked numerically for every prime `p ≡ 1 (mod 8)` below `10⁵`).
Since `(1 + i)⁴ = −4`, it says that `1 + i` is a non-square mod `p` for either square root `i`
of `−1`, and (via `(x + (1 + i)y)² ≡ 2(1 + i)·y(x + y)`) that `1 + √2` is a non-square as well.
Homogeneous forms, used by the descent (`BSDp1Descent`):

* **`zhao_leg_i`**: `p ∣ x² + y²`, `p ∤ y` ⟹ `leg p (y(x + y)) = −1`;
* **`zhao_leg_2`**: `p ∣ x² − 2y²`, `p ∤ y` ⟹ `leg p (y(x + y)) = −1`;
* `leg_two_p1`: `leg p 2 = 1` (from `(1 + i)² ≡ 2i` and `leg p i = 1`);
* **`leg_dvd_one`**: if `leg ℓ p = 1` for every odd prime `ℓ ∣ D` then `leg p D = 1`
  (quadratic reciprocity `QRCF.qr_one_mod4`, prime factor by prime factor; no Jacobi symbol);
* `leg_of_cong`: `ℓ ∣ P D² − T²`, `ℓ ∤ D T` ⟹ `leg ℓ P = 1`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.P1

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF

/-- **The quartic condition** `(−4)^{(p−1)/8} ≢ 1 (mod p)` (Barrucand–Cohn: `p ≠ x² + 32y²`). -/
def Zhao (p : ℕ) : Prop := ¬ (p : ℤ) ∣ (-4) ^ ((p - 1) / 8) - 1

theorem dvd_pow_subP1 {p a b : ℤ} (h : p ∣ a - b) : ∀ k : ℕ, p ∣ a ^ k - b ^ k
  | 0 => ⟨0, by ring⟩
  | k + 1 => by
    obtain ⟨c, hc⟩ := h
    obtain ⟨d, hd⟩ := dvd_pow_subP1 ⟨c, hc⟩ k
    exact ⟨a * d + b ^ k * c, by rw [pow_succ, pow_succ]; linear_combination a * hd + b ^ k * hc⟩

theorem three_leP1 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) : 3 ≤ p := by
  have := hp.1; omega

theorem leg_sq_nonnegP1 {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (t : ℤ) : 0 ≤ leg p (t ^ 2) := by
  rw [show t ^ 2 = t * t by ring, leg_mul hp h3]
  rcases Int.le_total 0 (leg p t) with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this

theorem not_dvd_of_leg_oneP1 {p : ℕ} (hp : IsPrime p) {u : ℤ} (h : leg p u = 1) : ¬ (p : ℤ) ∣ u :=
  fun hd => by rw [leg_dvd hp hd] at h; exact absurd h (by decide)

theorem not_dvd_mulP1 {p : ℕ} (hp : IsPrime p) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) : ¬ (p : ℤ) ∣ a * b := fun h =>
  (zdvd_mul hp a b h).elim ha hb

theorem not_dvd_sqP1 {p : ℕ} (hp : IsPrime p) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) : ¬ (p : ℤ) ∣ a ^ 2 := by
  rw [show a ^ 2 = a * a by ring]; exact not_dvd_mulP1 hp ha ha

theorem not_dvd_twoP1 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) : ¬ (p : ℤ) ∣ 2 :=
  not_dvd_small (three_leP1 hp h8) (by decide) (by decide)

/-- `leg p u ∈ {±1}` and `leg p u = 1 ∨ … = −1` packaged as: `leg p u ≠ 1 → leg p u = −1` for a unit. -/
theorem leg_neg_of_ne_oneP1 {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u)
    (h : leg p u ≠ 1) : leg p u = -1 :=
  (leg_unit hp h3 u hu).resolve_left h

/-! ## 1. `leg p 2 = 1` -/

theorem leg_two_p1 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) : leg p 2 = 1 := by
  have h3 := three_leP1 hp h8
  obtain ⟨i, -, hi⟩ := exists_sqrt_neg_one hp (by omega)
  generalize (i : ℤ) = I at hi
  -- `leg p I = 1`
  have hI : leg p I = 1 := by
    obtain ⟨c, hc⟩ := euler_leg hp h3 I
    have hk : (p - 1) / 2 = 2 * (2 * ((p - 1) / 8)) := by omega
    obtain ⟨d, hd⟩ := dvd_pow_subP1 (p := (p : ℤ)) (a := I ^ 2) (b := -1) (by
      obtain ⟨e, he⟩ := hi; exact ⟨e, by linear_combination he⟩) (2 * ((p - 1) / 8))
    rw [hk, pow_mul] at hc
    have e : ((-1 : ℤ)) ^ (2 * ((p - 1) / 8)) = 1 := by
      rw [pow_mul, show ((-1 : ℤ)) ^ 2 = 1 by decide, Int.one_pow]
    rw [e] at hd
    have l := leg_le hp h3 I
    have := small_zero h3 (d := 1 - leg p I) (by omega) (by omega) ⟨c - d, by linear_combination hc - hd⟩
    omega
  -- `leg p (2 I) = 1`
  have h1I : ¬ (p : ℤ) ∣ 1 + I := by
    intro h
    obtain ⟨c, hc⟩ := h
    obtain ⟨e, he⟩ := hi
    exact not_dvd_twoP1 hp h8 ⟨c * (1 - I) + e, by linear_combination (1 - I) * hc + he⟩
  have h2I : leg p (2 * I) = 1 := by
    obtain ⟨e, he⟩ := hi
    rw [leg_congr p (v := (1 + I) ^ 2) ⟨-e, by linear_combination -he⟩]
    exact leg_sq hp h3 _ h1I
  rw [leg_mul hp h3, hI, Int.mul_one] at h2I
  exact h2I

/-! ## 2. The quartic symbol in homogeneous form -/

/-- **`p ∣ x² + y²`, `p ∤ y` ⟹ `(y(x + y)/p) = −1`** under `Zhao p` (the non-residuacity of `1 + i`). -/
theorem zhao_leg_i {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hZ : Zhao p) {x y : ℤ}
    (hxy : (p : ℤ) ∣ x ^ 2 + y ^ 2) (hy : ¬ (p : ℤ) ∣ y) : leg p (y * (x + y)) = -1 := by
  have h3 := three_leP1 hp h8
  obtain ⟨c, hc⟩ := hxy
  have hxy1 : ¬ (p : ℤ) ∣ x + y := by
    intro ⟨e, he⟩
    have h2 : (p : ℤ) ∣ 2 * y ^ 2 := ⟨c - (x - y) * e, by linear_combination hc - (x - y) * he⟩
    rcases zdvd_mul hp _ _ h2 with h | h
    · exact not_dvd_twoP1 hp h8 h
    · exact not_dvd_sqP1 hp hy h
  have hu : ¬ (p : ℤ) ∣ y * (x + y) := not_dvd_mulP1 hp hy hxy1
  apply leg_neg_of_ne_oneP1 hp h3 hu
  intro hl
  apply hZ
  generalize hk : (p - 1) / 8 = k
  have hk2 : (p - 1) / 2 = 4 * k := by omega
  -- `u⁴ ≡ −4 (y²)⁴`
  have h4 : (p : ℤ) ∣ (y * (x + y)) ^ 4 - (-4) * (y ^ 2) ^ 4 :=
    ⟨y ^ 4 * c * (x ^ 2 + 4 * x * y + 5 * y ^ 2), by linear_combination (y ^ 4 * (x ^ 2 + 4 * x * y + 5 * y ^ 2)) * hc⟩
  obtain ⟨a, ha⟩ := dvd_pow_subP1 h4 k
  obtain ⟨b, hb⟩ := euler_leg hp h3 (y * (x + y))
  obtain ⟨d, hd⟩ := euler_leg hp h3 (y ^ 2)
  rw [leg_sq hp h3 y hy] at hd
  rw [hl] at hb
  have e1 : ((y * (x + y)) ^ 4) ^ k = (y * (x + y)) ^ ((p - 1) / 2) := by rw [hk2, pow_mul]
  have e2 : ((-4) * (y ^ 2) ^ 4) ^ k = (-4) ^ k * (y ^ 2) ^ ((p - 1) / 2) := by
    rw [hk2, mul_pow, pow_mul]
  rw [e1, e2] at ha
  exact ⟨b - a - (-4) ^ k * d, by linear_combination hb - ha - (-4) ^ k * hd⟩

/-- **`p ∣ x² − 2y²`, `p ∤ y` ⟹ `(y(x + y)/p) = −1`** under `Zhao p` (the non-residuacity of
`1 + √2`, from that of `1 + i` and `(x + (1 + i)y)² ≡ 2(1 + i)·y(x + y)`). -/
theorem zhao_leg_2 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hZ : Zhao p) {x y : ℤ}
    (hxy : (p : ℤ) ∣ x ^ 2 - 2 * y ^ 2) (hy : ¬ (p : ℤ) ∣ y) : leg p (y * (x + y)) = -1 := by
  have h3 := three_leP1 hp h8
  obtain ⟨i, -, hi⟩ := exists_sqrt_neg_one hp (by omega)
  generalize (i : ℤ) = I at hi
  have hI := zhao_leg_i hp h8 hZ (x := I) (y := 1)
    (by rw [show I ^ 2 + (1 : ℤ) ^ 2 = I ^ 2 + 1 by ring]; exact hi)
    (not_dvd_small h3 (by decide) (by decide))
  rw [Int.one_mul] at hI
  have h2 := leg_two_p1 hp h8
  obtain ⟨c, hc⟩ := hxy
  obtain ⟨e, he⟩ := hi
  have hxy1 : ¬ (p : ℤ) ∣ x + y := by
    intro ⟨f, hf⟩
    have h2 : (p : ℤ) ∣ y ^ 2 := ⟨f * (x - y) - c, by linear_combination (x - y) * hf - hc⟩
    exact not_dvd_sqP1 hp hy h2
  have hu : ¬ (p : ℤ) ∣ y * (x + y) := not_dvd_mulP1 hp hy hxy1
  have hsq : leg p (2 * (I + 1) * (y * (x + y))) = leg p ((x + (1 + I) * y) ^ 2) :=
    leg_congr p ⟨-c - y ^ 2 * e, by linear_combination -hc - y ^ 2 * he⟩
  rw [leg_mul hp h3 (2 * (I + 1)), leg_mul hp h3 2 (I + 1), h2, hI] at hsq
  have hn := leg_sq_nonnegP1 hp h3 (x + (1 + I) * y)
  rcases leg_unit hp h3 _ hu with h | h
  · rw [h] at hsq; omega
  · exact h

/-! ## 3. `leg p D = 1` from the residuacity of `p` modulo the odd prime factors of `D` -/

theorem leg_of_cong {l : ℕ} (hl : IsPrime l) (hl3 : 3 ≤ l) {P D T : ℤ} (hD : ¬ (l : ℤ) ∣ D)
    (hT : ¬ (l : ℤ) ∣ T) (h : (l : ℤ) ∣ P * D ^ 2 - T ^ 2) : leg l P = 1 := by
  rw [← leg_sq_mul hl hl3 D P hD, leg_congr l (v := T ^ 2) (by
    obtain ⟨c, hc⟩ := h; exact ⟨c, by linear_combination hc⟩)]
  exact leg_sq hl hl3 T hT

/-- **`leg p D = 1`** for `D > 0` when `leg ℓ p = 1` for every odd prime `ℓ ∣ D` (`p ≡ 1 mod 8`). -/
theorem leg_dvd_one {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) :
    ∀ D : ℕ, 0 < D → (∀ l : ℕ, IsPrime l → 3 ≤ l → l ∣ D → leg l (p : ℤ) = 1) →
      leg p (D : ℤ) = 1 := by
  have hp3 := three_leP1 hp h8
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro hD0 H
    by_cases hD1 : D = 1
    · subst hD1; exact leg_one hp hp3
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
    have hm'H : ∀ q : ℕ, IsPrime q → 3 ≤ q → q ∣ m' → leg q (p : ℤ) = 1 := fun q hq hq3 hqm =>
      H q hq hq3 (Nat.dvd_trans hqm ⟨l, by rw [hm', Nat.mul_comm]⟩)
    have hlD : leg p (l : ℤ) = 1 := by
      by_cases hl2' : l = 2
      · subst hl2'; exact leg_two_p1 hp h8
      have hl3 : 3 ≤ l := by omega
      have hlpq := H l hlp hl3 ⟨m', hm'⟩
      have hne : p ≠ l := by
        intro e; subst e
        rw [leg_dvd hlp (Int.dvd_refl _)] at hlpq; exact absurd hlpq (by decide)
      rw [QRCF.qr_one_mod4 hp hlp (by omega) hl3 hne]; exact hlpq
    rw [hm', Nat.cast_mul, leg_mul hp hp3, hlD, ih m' hmlt hm'0 hm'H]
    rfl

end TDLean.Millennium.BSD.P1
