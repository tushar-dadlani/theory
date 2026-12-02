import TDLean.Millennium.BSDp5Desc1

/-!
# `E_p : y² = x³ − p²x`, `p ≡ 5 (mod 8)` prime: the 2-descent classes, choice-free

For a reduced triple `(a, b, d)` of `E_p` (`b² = a(a² − p²d⁴)`, `gcd(a, d) = 1`):

* **`uclassP`**: `a ∈ {±1, ±p} · ℤ²` (the class of `x` modulo squares), for every prime `p`;
* **`vclassP`**: if `m⁴ − p²d⁴ = k² ≠ 0` (coprime `m, d`) and `p ≡ 5 (mod 8)`, then `m² − pd²` is a
  square or `p` times a square (never `2` or `2p` times one: the 2-adic argument, `X ≡ 4`,
  `Y ≡ 6 (mod 8)` with `XY` a square is impossible);
* **`fiveP`**: if `p ∣ a = p·a₁`, then `p ∣ a₁` or `p ∣ a₁ ∓ d²` (the `p`-adic valuation of `b²`
  is even).

The proofs run over an integer `P` with Euclid's lemma and `P ∤ x ⇒ gcd(P, x) = 1` as hypotheses
(`PrimeZ`), instantiated at `P = p` by `primeZ`. Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CFp5

open TDLean.Factor.EuclidLoop (IsPrime)
open CF800 (Tr800 Cop800 Eqv800 XE800 ht800 cop_symm800 cop_dvd800 cop_mul800 cop_pow800
  cop_add_mul800 cop_left_mul800 cop_right_mul800 cop_of_dvd800 cop_neg800 cop_of_eq800
  cop_of_gcd800 gcd_of_cop800 pow_ne_zero800 sq_of_cop800 dvd_of_sq_dvd800 isq800 sq_pos800
  sq_nonneg800 par800 odd_sq800 even_sq800 not_both_even800 sq_or_neg_sq800 vcore800 v48_800
  cop2800)

/-- An integer prime, as used by the descent: nonzero, not a unit, Euclid, coprimality. -/
structure PrimeZ (P : ℤ) : Prop where
  ne : P ≠ 0
  not_one : ¬ P ∣ 1
  dm : ∀ {x y : ℤ}, P ∣ x * y → P ∣ x ∨ P ∣ y
  cop : ∀ {x : ℤ}, ¬ P ∣ x → Cop800 P x

theorem primeZ {p : ℕ} (hp : IsPrime p) : PrimeZ (p : ℤ) :=
  ⟨p_ne_zero hp, not_pdvd_one hp, pdvd_mul hp, copP hp⟩

section Classes

variable {P : ℤ} (hP : PrimeZ P)
include hP

theorem PrimeZ.dsq {x : ℤ} (h : P ∣ x ^ 2) : P ∣ x := by
  rw [pow_two] at h
  rcases hP.dm h with h | h <;> exact h

theorem PrimeZ.not_d {a d : ℤ} (h : Cop800 a d) (hpa : P ∣ a) : ¬ P ∣ d := by
  intro hd
  obtain ⟨u, v, h⟩ := h
  obtain ⟨a1, rfl⟩ := hpa
  obtain ⟨d1, rfl⟩ := hd
  exact hP.not_one ⟨u * a1 + v * d1, by linear_combination -h⟩

/-- **`a ∈ {±1, ±P} · ℤ²`** for `b² = a(a² − P²d⁴)`, `gcd(a, d) = 1`. -/
theorem uclassZ {a b d : ℤ} (hb : b ^ 2 = a ^ 3 - P ^ 2 * a * d ^ 4) (hc : Cop800 a d) :
    ∃ n : ℤ, a = n ^ 2 ∨ a = -n ^ 2 ∨ a = P * n ^ 2 ∨ a = -(P * n ^ 2) := by
  have hP2 : P ^ 2 ≠ 0 := pow_ne_zero800 hP.ne 2
  have hP3 : P ^ 3 ≠ 0 := pow_ne_zero800 hP.ne 3
  by_cases h5 : P ∣ a
  · obtain ⟨a1, rfl⟩ := h5
    have hc1 : Cop800 a1 d := cop_d_of_dvdP hc rfl
    obtain ⟨b1, rfl⟩ : P ∣ b := hP.dsq ⟨P ^ 2 * a1 * (a1 ^ 2 - d ^ 4), by rw [hb]; ring⟩
    obtain ⟨b2, rfl⟩ : P ∣ b1 := hP.dsq ⟨a1 * (a1 ^ 2 - d ^ 4), by
      apply Int.eq_of_mul_eq_mul_left hP2; linear_combination hb⟩
    have e : a1 * (a1 ^ 2 - d ^ 4) = P * b2 ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left hP3; linear_combination -hb
    by_cases h5' : P ∣ a1
    · obtain ⟨a2, rfl⟩ := h5'
      have hc2 : Cop800 a2 d := cop_d_of_dvdP hc1 rfl
      have hcop : Cop800 a2 (P ^ 2 * a2 ^ 2 - d ^ 4) :=
        cop_of_eq800 (cop_add_mul800 (cop_neg800 (cop_pow800 hc2 4)) (P ^ 2 * a2)) (by ring)
      obtain ⟨r, hr | hr⟩ := sq_or_neg_sq800 hcop (w := b2) (by
        apply Int.eq_of_mul_eq_mul_left hP.ne; linear_combination e)
      · exact ⟨P * r, Or.inl (by rw [hr]; ring)⟩
      · exact ⟨P * r, Or.inr (Or.inl (by rw [hr]; ring))⟩
    · obtain ⟨c, hc'⟩ : P ∣ a1 ^ 2 - d ^ 4 := by
        rcases hP.dm ⟨b2 ^ 2, e⟩ with h | h
        · exact absurd h h5'
        · exact h
      have hcop : Cop800 a1 c := by
        have : Cop800 a1 (a1 ^ 2 - d ^ 4) :=
          cop_of_eq800 (cop_add_mul800 (cop_neg800 (cop_pow800 hc1 4)) a1) (by ring)
        rw [hc'] at this; exact cop_right_mul800 this
      obtain ⟨r, hr | hr⟩ := sq_or_neg_sq800 hcop (w := b2) (by
        apply Int.eq_of_mul_eq_mul_left hP.ne
        linear_combination e - a1 * hc')
      · exact ⟨r, Or.inr (Or.inr (Or.inl (by rw [hr])))⟩
      · exact ⟨r, Or.inr (Or.inr (Or.inr (by rw [hr]; ring)))⟩
  · have hcop : Cop800 a (a ^ 2 - P ^ 2 * d ^ 4) := by
      have h25 : Cop800 a (P ^ 2) := cop_pow800 (cop_symm800 (hP.cop h5)) 2
      exact cop_of_eq800 (cop_add_mul800 (cop_neg800 (cop_mul800 h25 (cop_pow800 hc 4))) a)
        (by ring)
    obtain ⟨r, hr | hr⟩ := sq_or_neg_sq800 hcop (w := b) (by rw [hb]; ring)
    · exact ⟨r, Or.inl hr⟩
    · exact ⟨r, Or.inr (Or.inl hr)⟩

/-- **If `P ∣ a = P a₁` then `P ∣ a₁` or `P ∣ a₁ ∓ d²`.** -/
theorem fiveZ {a1 b d : ℤ} (hb : b ^ 2 = (P * a1) ^ 3 - P ^ 2 * (P * a1) * d ^ 4) :
    P ∣ a1 ∨ P ∣ a1 - d ^ 2 ∨ P ∣ a1 + d ^ 2 := by
  have hP2 : P ^ 2 ≠ 0 := pow_ne_zero800 hP.ne 2
  have hP3 : P ^ 3 ≠ 0 := pow_ne_zero800 hP.ne 3
  by_cases h1 : P ∣ a1
  · exact Or.inl h1
  by_cases h2 : P ∣ a1 - d ^ 2
  · exact Or.inr (Or.inl h2)
  by_cases h3 : P ∣ a1 + d ^ 2
  · exact Or.inr (Or.inr h3)
  exfalso
  have hK : ¬ P ∣ a1 * ((a1 - d ^ 2) * (a1 + d ^ 2)) := by
    intro h
    rcases hP.dm h with h | h
    · exact h1 h
    · rcases hP.dm h with h | h
      · exact h2 h
      · exact h3 h
  generalize hKdef : a1 * ((a1 - d ^ 2) * (a1 + d ^ 2)) = K at hK
  have hb' : b ^ 2 = P ^ 3 * K := by rw [hb, ← hKdef]; ring
  obtain ⟨b1, rfl⟩ : P ∣ b := hP.dsq ⟨P ^ 2 * K, by rw [hb']; ring⟩
  obtain ⟨b2, rfl⟩ : P ∣ b1 := hP.dsq ⟨K, by
    apply Int.eq_of_mul_eq_mul_left hP2; linear_combination hb'⟩
  exact hK ⟨b2 ^ 2, by apply Int.eq_of_mul_eq_mul_left hP3; linear_combination -hb'⟩

end Classes

/-! ## The class of `x − p` for square `x`, `p ≡ 5 (mod 8)` -/

theorem mul8 {P M : ℤ} (h8 : P % 8 = 5) : (P * M) % 8 = (5 * (M % 8)) % 8 := by
  rw [Int.mul_emod, h8]

theorem mul2 {P M : ℤ} (h8 : P % 8 = 5) : (P * M) % 2 = M % 2 := by
  have e := Int.emod_add_mul_ediv P 8
  rw [h8] at e
  generalize P / 8 = q at e
  rw [← e, show (5 + 8 * q) * M = M + 2 * ((2 + 4 * q) * M) by ring]
  omega

theorem nonnegZ {X Y w : ℤ} (h : X * Y = w ^ 2) (hY : 0 < Y) : 0 ≤ X := by
  rcases Int.lt_or_le X 0 with hX | hX
  · exfalso
    have := Int.mul_neg_of_neg_of_pos hX hY
    rw [h] at this; exact absurd (sq_nonneg800 w) (Int.not_le.mpr this)
  · exact hX

/-- **`m² − Pd²` is a square or `P` times a square** (`P ≡ 5 mod 8` prime). -/
theorem vclassZ {P : ℤ} (hP : PrimeZ P) (hPpos : 0 < P) (h8 : P % 8 = 5) {m d k : ℤ} (hmd : Cop800 m d)
    (hd : d ≠ 0) (hk : m ^ 4 - P ^ 2 * d ^ 4 = k ^ 2) (hk0 : k ≠ 0) :
    ∃ n : ℤ, m ^ 2 - P * d ^ 2 = n ^ 2 ∨ m ^ 2 - P * d ^ 2 = P * n ^ 2 := by
  have hd2 := sq_pos800 hd
  have hP2 : P ^ 2 ≠ 0 := pow_ne_zero800 hP.ne 2
  by_cases h5 : P ∣ m
  · obtain ⟨m1, rfl⟩ := h5
    have h5d := hP.not_d hmd ⟨m1, rfl⟩
    have hc1 : Cop800 m1 d := cop_d_of_dvdP hmd rfl
    obtain ⟨k1, rfl⟩ : P ∣ k := hP.dsq ⟨P ^ 3 * m1 ^ 4 - P * d ^ 4, by rw [← hk]; ring⟩
    have hXY : (P * m1 ^ 2 - d ^ 2) * (P * m1 ^ 2 + d ^ 2) = k1 ^ 2 := by
      apply Int.eq_of_mul_eq_mul_left hP2; linear_combination hk
    have hY : 0 < P * m1 ^ 2 + d ^ 2 := by
      have := Int.mul_nonneg (Int.le_of_lt hPpos) (sq_nonneg800 m1); omega
    have hX := nonnegZ hXY hY
    have hcd : Cop800 (P * m1 ^ 2 - d ^ 2) d := by
      have h1 : Cop800 d (P * m1 ^ 2) :=
        cop_mul800 (cop_symm800 (hP.cop h5d)) (cop_pow800 (cop_symm800 hc1) 2)
      exact cop_symm800 (cop_of_eq800 (cop_add_mul800 h1 (-d)) (by ring))
    rcases par800 (P * m1 ^ 2 - d ^ 2) with hp | hp
    · exfalso
      have e2 := mul2 (M := m1 ^ 2) h8
      have e8 := mul8 (M := m1 ^ 2) h8
      rcases par800 m1 with hm | hm <;> rcases par800 d with hd' | hd'
      · exact not_both_even800 hc1 hm hd'
      · have := even_sq800 hm; have := odd_sq800 hd'
        generalize P * m1 ^ 2 = Q at *; generalize m1 ^ 2 = A at *; omega
      · have := odd_sq800 hm; have := even_sq800 hd'
        generalize P * m1 ^ 2 = Q at *; generalize m1 ^ 2 = A at *; omega
      · have := odd_sq800 hm; have := odd_sq800 hd'
        refine v48_800 hXY ?_ ?_ <;>
        (generalize P * m1 ^ 2 = Q at *; generalize m1 ^ 2 = A at *; omega)
    · have hce : Cop800 (P * m1 ^ 2 - d ^ 2) 1 := ⟨0, 1, by ring⟩
      obtain ⟨n, hn⟩ := vcore800 hXY (e := 1) (by ring) hcd hce hp hX
      exact ⟨n, Or.inr (by rw [← hn]; ring)⟩
  · have hXY : (m ^ 2 - P * d ^ 2) * (m ^ 2 + P * d ^ 2) = k ^ 2 := by linear_combination hk
    have hY : 0 < m ^ 2 + P * d ^ 2 := by
      have := Int.mul_pos hPpos hd2; have := sq_nonneg800 m; omega
    have hX := nonnegZ hXY hY
    have hcd : Cop800 (m ^ 2 - P * d ^ 2) d :=
      cop_symm800 (cop_of_eq800 (cop_add_mul800 (cop_pow800 (cop_symm800 hmd) 2) (-P * d))
        (by ring))
    have hce : Cop800 (m ^ 2 - P * d ^ 2) P := by
      apply cop_symm800; apply hP.cop
      intro h
      apply h5
      apply hP.dsq
      obtain ⟨c, hc⟩ := h
      exact ⟨c + d ^ 2, by linear_combination hc⟩
    rcases par800 (m ^ 2 - P * d ^ 2) with hp | hp
    · exfalso
      have e2 := mul2 (M := d ^ 2) h8
      have e8 := mul8 (M := d ^ 2) h8
      rcases par800 m with hm | hm <;> rcases par800 d with hd' | hd'
      · exact not_both_even800 hmd hm hd'
      · have := even_sq800 hm; have := odd_sq800 hd'
        generalize P * d ^ 2 = Q at *; generalize d ^ 2 = A at *; omega
      · have := odd_sq800 hm; have := even_sq800 hd'
        generalize P * d ^ 2 = Q at *; generalize d ^ 2 = A at *; omega
      · have := odd_sq800 hm; have := odd_sq800 hd'
        refine v48_800 hXY ?_ ?_ <;>
        (generalize P * d ^ 2 = Q at *; generalize d ^ 2 = A at *; omega)
    · obtain ⟨n, hn⟩ := vcore800 hXY (e := P) (by ring) hcd hce hp hX
      exact ⟨n, Or.inl hn⟩

/-! ## Instances at the prime `p` -/

/-- **`a ∈ {±1, ±p} · ℤ²`** for a reduced triple of `E_p`. -/
theorem uclassP {p : ℕ} (hp : IsPrime p) {t : Tr800} (h : RedP p t) :
    ∃ n : ℤ, t.a = n ^ 2 ∨ t.a = -n ^ 2 ∨ t.a = (p : ℤ) * n ^ 2 ∨ t.a = -((p : ℤ) * n ^ 2) :=
  uclassZ (primeZ hp) h.1.1 h.2.2

/-- **`m² − pd²` is a square or `p` times a square** (`p ≡ 5 mod 8` prime). -/
theorem vclassP {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) {m d k : ℤ} (hmd : Cop800 m d)
    (hd : d ≠ 0) (hk : m ^ 4 - (p : ℤ) ^ 2 * d ^ 4 = k ^ 2) (hk0 : k ≠ 0) :
    ∃ n : ℤ, m ^ 2 - (p : ℤ) * d ^ 2 = n ^ 2 ∨ m ^ 2 - (p : ℤ) * d ^ 2 = (p : ℤ) * n ^ 2 :=
  vclassZ (primeZ hp) (by have := hp.1; omega) (by omega) hmd hd hk hk0

/-- **If `p ∣ a = p a₁` then `p ∣ a₁` or `p ∣ a₁ ∓ d²`.** -/
theorem fiveP {p : ℕ} (hp : IsPrime p) {t : Tr800} (h : RedP p t) {a1 : ℤ}
    (ha : t.a = (p : ℤ) * a1) :
    (p : ℤ) ∣ a1 ∨ (p : ℤ) ∣ a1 - t.d ^ 2 ∨ (p : ℤ) ∣ a1 + t.d ^ 2 :=
  fiveZ (primeZ hp) (b := t.b) (by rw [← ha]; exact h.1.1)

end TDLean.Millennium.BSD.CFp5

/-- info: 'TDLean.Millennium.BSD.CFp5.uclassP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CFp5.uclassP

/-- info: 'TDLean.Millennium.BSD.CFp5.vclassP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CFp5.vclassP

/-- info: 'TDLean.Millennium.BSD.CFp5.fiveP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CFp5.fiveP
