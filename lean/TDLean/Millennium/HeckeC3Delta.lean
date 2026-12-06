import TDLean.Millennium.HeckeC3Place
import TDLean.Millennium.BSDp1BC

/-!
# Route C+: `δ(p) = 1` (`HeckeC3Place.Delta1`) on the family `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`

`Delta1 p` says: for every primary normalisation `p = a₀² + b₀²` (`b₀` even, `a₀ + b₀ ≡ 1 mod 4`),
`q₁² + q₂²` is odd, `q₁ = (a₀ − 1)/4`, `q₂ = b₀/4`. It is a property of `p`, **not** true for every
`p ≡ 1 (mod 8)`: `not_delta1_41` (`41 = 5² + 4²`, `q₁ = q₂ = 1`; `41 = 3² + 32·1²`). It holds exactly
on route C's family, and this file proves the direction needed:

* **`key_cong`**: `(−4)^{(p−1)/8} ≡ ((a₀ + b₀)/p) (mod p)`. With `u = a₀ + b₀`:
  `u⁴ + 4b₀⁴ = p·(p + 4a₀b₀ + 4b₀²)`, so `u^{(p−1)/2} ≡ (−4)^{(p−1)/8}·b₀^{(p−1)/2}`; Euler's criterion
  and `(b₀/p) = 1` (`leg_b`: each odd prime `ℓ ∣ b₀` has `(p/ℓ) = (a₀²/ℓ) = 1`, `P1.leg_dvd_one`).
* **`leg_u`**: `((a₀ + b₀)/p) = χ₈(|a₀ + b₀|)`: for each prime `ℓ ∣ a₀ + b₀`, `p ≡ 2a₀² (mod ℓ)`, so
  `(ℓ/p) = (p/ℓ) = (2/ℓ) = χ₈(ℓ)` (`QRCF.qr_one_mod4`, `BC.leg_two_c8`, `BC.leg_of_primes`).
* `a₀ + b₀ = 1 + 4(q₁ + q₂)`, so if `q₁² + q₂²` is even then `|a₀ + b₀| ≡ ±1 (mod 8)`, `χ₈ = 1`, and
  `(−4)^{(p−1)/8} ≡ 1`, i.e. `¬ P1.Zhao p`.
* **`delta1_of_zhao`**: `P1.Zhao p → Delta1 p`; **`delta1_of_family`**: prime, `p ≡ 1 (mod 8)`,
  `∀ x y, p ≠ x² + 32y²` ⟹ `Delta1 p` (Barrucand–Cohn, `BC.zhao_of_ne`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3Delta

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.BC (c8_one c8_mul leg_of_primes leg_two_c8)
open TDLean.Millennium.BSD.P1 (Zhao three_leP1 leg_dvd_one leg_of_cong dvd_pow_subP1)

/-- `Delta1` fails at `p = 41 = 3² + 32·1²` (`a₀ = 5`, `b₀ = 4`): the family hypothesis is needed. -/
theorem not_delta1_41 : ¬ HeckeC3Place.Delta1 41 := fun h =>
  absurd (h 5 4 (by decide) (by decide) (by decide)) (by decide)

/-- `|x|² = x²` (by cases on the sign; mathlib's `Int.natAbs_sq` is avoided). -/
theorem natAbs_sq' (x : ℤ) : ((x.natAbs : ℕ) : ℤ) ^ 2 = x ^ 2 := by
  rcases Int.natAbs_eq x with e | e
  · conv_rhs => rw [e]
  · conv_rhs => rw [e]
    ring

theorem mul_self_nonneg' (a : ℤ) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem c8_one_of {U : ℕ} (h : U % 8 = 1 ∨ U % 8 = 7) : BSD.BC.c8 U = 1 := by
  unfold BSD.BC.c8 BSD.BC.c8r; rw [if_pos h]

section fam

variable {p : ℕ} {a₀ b₀ : ℤ} (hp : IsPrime p) (h8 : p % 8 = 1) (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2)
  (hb2 : b₀ % 2 = 0) (hprim : (a₀ + b₀) % 4 = 1)

theorem lt_of_sq_lt {U p : ℕ} (h : U ^ 2 < p ^ 2) : U < p := by
  rcases Nat.lt_or_ge U p with e | e
  · exact e
  · exact absurd h (Nat.not_lt.mpr (Nat.pow_le_pow_left e 2))

include hp in
/-- A prime dividing `a₀` and `b₀` divides `p`, so it is `p`. -/
theorem prime_eq_p (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) {l : ℕ} (hl : IsPrime l) (ha : (l : ℤ) ∣ a₀)
    (hb : (l : ℤ) ∣ b₀) : l = p := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  have hlp : l ∣ p := Int.ofNat_dvd.mp ⟨l * s * s + l * t * t, by rw [hsum, hs, ht]; ring⟩
  rcases hp.2 l hlp with e | e
  · have := hl.1; omega
  · exact e

include hp h8 hsum hb2 hprim

theorem b_mod4 : b₀ % 4 = 0 := HeckeC5NT.four_dvd_b h8 hsum hb2
theorem a_mod4 : a₀ % 4 = 1 := HeckeC5NT.a_mod_four h8 hsum hb2 hprim

/-- `|b₀| < p` and `b₀ ≠ 0`. -/
theorem B_bounds : 0 < b₀.natAbs ∧ b₀.natAbs < p := by
  have ha := a_mod4 hp h8 hsum hb2 hprim
  have hb := b_mod4 hp h8 hsum hb2 hprim
  have hB2 : ((b₀.natAbs : ℕ) : ℤ) ^ 2 = b₀ ^ 2 := natAbs_sq' b₀
  have hA1 : 1 ≤ a₀ ^ 2 := by
    have h1 := HeckeC5NT.sq_mod_two a₀
    have h2 := mul_self_nonneg' a₀
    rw [pow_two]; omega
  have hle : b₀.natAbs ≤ b₀.natAbs ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self _
  constructor
  · rcases Nat.eq_zero_or_pos b₀.natAbs with e | e
    · exfalso
      have hb0 : b₀ = 0 := Int.natAbs_eq_zero.mp e
      subst hb0
      -- `p = a₀²` is not prime
      have hd : (a₀.natAbs : ℤ) ∣ (p : ℤ) := ⟨(a₀.natAbs : ℤ), by rw [hsum, ← natAbs_sq' a₀]; ring⟩
      have hdp := hp.2 a₀.natAbs (Int.ofNat_dvd.mp hd)
      have hA2 : ((a₀.natAbs : ℕ) : ℤ) ^ 2 = a₀ ^ 2 := natAbs_sq' a₀
      rcases hdp with e1 | e1
      · rw [e1] at hA2
        have : (p : ℤ) = 1 := by rw [hsum, ← hA2]; ring
        have := hp.1; omega
      · rw [e1] at hA2
        have h2 := hp.1
        have : (p : ℤ) * p = p * 1 := by rw [← pow_two, hA2, hsum]; ring
        have := Int.eq_of_mul_eq_mul_left (by omega) this
        omega
    · exact e
  · have : (b₀.natAbs : ℤ) ^ 2 < (p : ℤ) := by rw [hB2, hsum]; omega
    have h2 : ((b₀.natAbs ^ 2 : ℕ) : ℤ) < (p : ℤ) := by rw [Nat.cast_pow]; exact this
    have := Int.ofNat_lt.mp h2
    omega

/-- **`(b₀/p) = 1`**. -/
theorem leg_b : leg p b₀ = 1 := by
  have h3 := three_leP1 hp h8
  obtain ⟨hB0, hBp⟩ := B_bounds hp h8 hsum hb2 hprim
  have hB : leg p (b₀.natAbs : ℤ) = 1 := by
    apply leg_dvd_one hp h8 _ hB0
    intro l hl hl3 hlB
    have hlb : (l : ℤ) ∣ b₀ := Int.ofNat_dvd_left.mpr hlB
    have hla : ¬ (l : ℤ) ∣ a₀ := fun hd => by
      have e := prime_eq_p hp hsum hl hd hlb
      have := Nat.le_of_dvd hB0 hlB
      omega
    apply leg_of_cong hl hl3 (D := 1) (T := a₀) (not_dvd_small hl3 (by decide) (by decide)) hla
    obtain ⟨c, hc⟩ := hlb
    exact ⟨c * c * l, by rw [hsum, hc]; ring⟩
  rcases Int.natAbs_eq b₀ with e | e
  · rw [e]; exact hB
  · rw [e, show -(b₀.natAbs : ℤ) = -1 * (b₀.natAbs : ℤ) by ring, leg_mul hp h3,
      leg_neg_one hp (by omega), hB, Int.one_mul]

/-- `0 < |a₀ + b₀| < p`, and `|a₀ + b₀|` is odd. -/
theorem U_bounds : 0 < (a₀ + b₀).natAbs ∧ (a₀ + b₀).natAbs < p ∧ (a₀ + b₀).natAbs % 2 = 1 := by
  have h3 := three_leP1 hp h8
  have hU2 : (((a₀ + b₀).natAbs : ℕ) : ℤ) ^ 2 = (a₀ + b₀) ^ 2 := natAbs_sq' _
  have hodd : (a₀ + b₀).natAbs % 2 = 1 := by
    rcases Int.natAbs_eq (a₀ + b₀) with e | e <;> omega
  refine ⟨by omega, ?_, hodd⟩
  apply lt_of_sq_lt
  have e : (a₀ + b₀) ^ 2 = 2 * (p : ℤ) - (a₀ - b₀) ^ 2 := by rw [hsum]; ring
  have hle : (a₀ + b₀) ^ 2 ≤ 2 * (p : ℤ) := by
    rw [e]; exact Int.sub_le_self _ (by rw [pow_two]; exact mul_self_nonneg' _)
  have hpp : 2 * (p : ℤ) < (p : ℤ) ^ 2 := by
    rw [pow_two]
    have : (3 : ℤ) ≤ p := by omega
    have := Int.mul_le_mul_of_nonneg_right this (show (0 : ℤ) ≤ p by omega)
    omega
  have : ((((a₀ + b₀).natAbs ^ 2 : ℕ)) : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Nat.cast_pow, hU2]; omega
  exact Int.ofNat_lt.mp this

/-- **`((a₀ + b₀)/p) = χ₈(|a₀ + b₀|)`**. -/
theorem leg_u : leg p (a₀ + b₀) = BSD.BC.c8 (a₀ + b₀).natAbs := by
  have h3 := three_leP1 hp h8
  obtain ⟨hU0, hUp, hUo⟩ := U_bounds hp h8 hsum hb2 hprim
  have hU : leg p ((a₀ + b₀).natAbs : ℤ) = BSD.BC.c8 (a₀ + b₀).natAbs := by
    apply leg_of_primes hp h3 BSD.BC.c8 c8_one c8_mul _ hU0
    intro l hl hlU
    have hl3 : 3 ≤ l := by
      have := hl.1
      rcases Nat.lt_or_ge l 3 with e | e
      · exfalso
        have e2 : l = 2 := by omega
        subst e2
        obtain ⟨c, hc⟩ := hlU
        omega
      · exact e
    have hlu : (l : ℤ) ∣ a₀ + b₀ := Int.ofNat_dvd_left.mpr hlU
    have hle := Nat.le_of_dvd hU0 hlU
    have hla : ¬ (l : ℤ) ∣ a₀ := fun hd => by
      have hlb : (l : ℤ) ∣ b₀ := by
        obtain ⟨c, hc⟩ := hlu
        obtain ⟨d, hd⟩ := hd
        exact ⟨c - d, by linear_combination hc - hd⟩
      have e := prime_eq_p hp hsum hl hd hlb
      omega
    have hne : p ≠ l := fun e => by omega
    rw [BSD.QRCF.qr_one_mod4 hp hl (by omega) hl3 hne]
    have hcong : (l : ℤ) ∣ (p : ℤ) - a₀ ^ 2 * 2 := by
      obtain ⟨c, hc⟩ := hlu
      exact ⟨c * (b₀ - a₀), by rw [hsum]; linear_combination (b₀ - a₀) * hc⟩
    rw [leg_congr l hcong, leg_sq_mul hl hl3 _ _ hla, leg_two_c8 hl hl3]
  rcases Int.natAbs_eq (a₀ + b₀) with e | e
  · rw [← hU, ← e]
  · rw [← hU]
    conv_lhs => rw [e]
    rw [show -((a₀ + b₀).natAbs : ℤ) = -1 * ((a₀ + b₀).natAbs : ℤ) by ring, leg_mul hp h3,
      leg_neg_one hp (by omega), Int.one_mul]

/-- **`(−4)^{(p−1)/8} ≡ ((a₀ + b₀)/p) (mod p)`**. -/
theorem key_cong : (p : ℤ) ∣ (-4) ^ ((p - 1) / 8) - leg p (a₀ + b₀) := by
  have h3 := three_leP1 hp h8
  have hk : (p - 1) / 2 = 4 * ((p - 1) / 8) := by omega
  generalize (p - 1) / 8 = K at hk
  have e1 := euler_leg hp h3 (a₀ + b₀)
  have e2 := euler_leg hp h3 b₀
  rw [hk, pow_mul] at e1
  rw [leg_b hp h8 hsum hb2 hprim, hk, pow_mul] at e2
  have e4 : (p : ℤ) ∣ (a₀ + b₀) ^ 4 - (-4) * b₀ ^ 4 :=
    ⟨(p : ℤ) + 4 * a₀ * b₀ + 4 * b₀ ^ 2, by rw [hsum]; ring⟩
  have e5 := dvd_pow_subP1 e4 K
  rw [mul_pow] at e5
  obtain ⟨α, hα⟩ := e1
  obtain ⟨β, hβ⟩ := e2
  obtain ⟨δ, hδ⟩ := e5
  generalize ((a₀ + b₀) ^ 4) ^ K = A at hα hδ
  generalize (b₀ ^ 4) ^ K = B at hβ hδ
  generalize (-4 : ℤ) ^ K = F at hδ ⊢
  exact ⟨α - δ - F * β, by linear_combination hα - hδ - F * hβ⟩

/-- If `q₁² + q₂²` is even, `|a₀ + b₀| ≡ ±1 (mod 8)`. -/
theorem U_pm1 (h : (((a₀ - 1) / 4) ^ 2 + (b₀ / 4) ^ 2) % 2 = 0) :
    (a₀ + b₀).natAbs % 8 = 1 ∨ (a₀ + b₀).natAbs % 8 = 7 := by
  have ha := a_mod4 hp h8 hsum hb2 hprim
  have hb := b_mod4 hp h8 hsum hb2 hprim
  have h1 := HeckeC5NT.sq_mod_two ((a₀ - 1) / 4)
  have h2 := HeckeC5NT.sq_mod_two (b₀ / 4)
  rw [pow_two, pow_two] at h
  have hs : (a₀ + b₀) % 8 = 1 := by
    have e1 : a₀ = 4 * ((a₀ - 1) / 4) + 1 := by omega
    have e2 : b₀ = 4 * (b₀ / 4) := by omega
    generalize (a₀ - 1) / 4 = s at *
    generalize b₀ / 4 = t at *
    generalize s * s = S at *
    generalize t * t = T at *
    omega
  rcases Int.natAbs_eq (a₀ + b₀) with e | e
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- `P1.Zhao p` forces `q₁² + q₂²` odd for this normalisation. -/
theorem delta_odd (hQ : Zhao p) : (((a₀ - 1) / 4) ^ 2 + (b₀ / 4) ^ 2) % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one (((a₀ - 1) / 4) ^ 2 + (b₀ / 4) ^ 2) with h | h
  · exfalso
    apply hQ
    have hk := key_cong hp h8 hsum hb2 hprim
    rwa [leg_u hp h8 hsum hb2 hprim, c8_one_of (U_pm1 hp h8 hsum hb2 hprim h)] at hk
  · exact h

end fam

/-- **`P1.Zhao p ⟹ Delta1 p`** (`p` prime, `p ≡ 1 mod 8`). -/
theorem delta1_of_zhao {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : Zhao p) :
    HeckeC3Place.Delta1 p :=
  fun _ _ hsum hb2 hprim => delta_odd hp h8 hsum hb2 hprim hQ

/-- **`Delta1` on route C's family**: `p` prime, `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`. -/
theorem delta1_of_family {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) : HeckeC3Place.Delta1 p :=
  delta1_of_zhao hp h8 (BSD.BC.zhao_of_ne hp h8 hne)

end TDLean.Millennium.HeckeC3Delta

/-! ## Axiom audit -/

/-- info: 'TDLean.Millennium.HeckeC3Delta.not_delta1_41' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Delta.not_delta1_41

/-- info: 'TDLean.Millennium.HeckeC3Delta.key_cong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Delta.key_cong

/-- info: 'TDLean.Millennium.HeckeC3Delta.leg_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Delta.leg_u

/-- info: 'TDLean.Millennium.HeckeC3Delta.delta1_of_zhao' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Delta.delta1_of_zhao

/-- info: 'TDLean.Millennium.HeckeC3Delta.delta1_of_family' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Delta.delta1_of_family

