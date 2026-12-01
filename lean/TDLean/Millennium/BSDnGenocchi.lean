import TDLean.Millennium.BSDpGenocchi
import TDLean.Millennium.BSDpMod8

/-!
# Genocchi for two primes: `y² = x³ − (pq)²x` has rank `0` for distinct primes `p, q ≡ 3 (mod 8)`,
choice-free

For distinct primes `p ≡ q ≡ 3 (mod 8)` the only rational points of `E_{pq} : y² = x³ − (pq)²x` are
the 2-torsion points (`pq` is not a congruent number, Genocchi 1874). Projectively, on integers:

**`curve_pointsPQ`**: `Y²Z = X³ − (pq)²XZ²` with `Z ≠ 0` forces `Y = 0` and `X ∈ {0, pqZ, −pqZ}`.

Route (the descent of `BSDpGenocchi`, now with two primes): a point with `Y ≠ 0` gives an integer
right triangle of area `pq·□`; **`triPQ`**: no integer right triangle `a² + b² = c²` has
`ab e² = 2pq r²`, `r, e > 0` (strong induction on `c`). A primitive triangle
`(m² − n², 2mn, m² + n²)` has `(m − n)(m + n) m n = pq r²` with four pairwise coprime factors;
`p` divides one of them and `q` divides one of them (`split4PQ`), the cofactors are squares
(`sq4_dvdPQ`). Sixteen cases:
* `p` and `q` in **different** factors (12 cases): two coefficients are `≡ 3 (mod 8)`, two are
  `≡ 1`, and the relations `m = n + (m − n)`, `m + n = 2n + (m − n)` fail mod 8 (`kill8PQ`);
* `m + n = pq C²`: `A² + B² = pq C²`, impossible since `(−1/p) = −1` (`nonresPQ`);
* `m = pq A²`: `D² + C² = 2pq A²`, the same;
* `m − n = pq D²`: `B² + pq D² = 2 C²`, impossible since `(2/p) = −1` (`p ≡ 3 mod 8`);
* `n = pq B²`: the descent of `BSDpGenocchi`, to a smaller triangle with `st = 2pq B'²`.

Tier `[propext, Quot.sound]`, on integers only. Mathlib's `Module.rank` statement is in
`Audit/BridgeBSDnRank.lean` (classical).
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Factor.Pure (euclid_lemma)

/-! ## 1. Residues and the two nonresidues -/

theorem pq_mod8PQ {p q : ℕ} (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) : (p * q) % 8 = 1 := by
  rw [Nat.mul_mod, hp8, hq8]

/-- **The mod-8 contradiction for `p`, `q` in different factors.** `u = m − n` and `v = m + n` are
odd, `m = n + u`; each of `u, v, m, n` is `c·□` with `c ≡ 1` or `3 (mod 8)` and exactly two `c ≡ 3`. -/
theorem kill8PQ {u v n X Y Z W a b c d : ℕ} (hv : 2 * n + u = v) (hu2 : u % 2 = 1)
    (eu : u = X) (ev : v = Y) (em : n + u = Z) (en : n = W)
    (kX : X % 8 = 0 ∨ X % 8 = a ∨ X % 8 = 4) (kY : Y % 8 = 0 ∨ Y % 8 = b ∨ Y % 8 = 4)
    (kZ : Z % 8 = 0 ∨ Z % 8 = c ∨ Z % 8 = 4) (kW : W % 8 = 0 ∨ W % 8 = d ∨ W % 8 = 4)
    (hpat : (a = 3 ∧ b = 3 ∧ c = 1 ∧ d = 1) ∨ (a = 3 ∧ b = 1 ∧ c = 3 ∧ d = 1) ∨
      (a = 3 ∧ b = 1 ∧ c = 1 ∧ d = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 3 ∧ d = 1) ∨
      (a = 1 ∧ b = 3 ∧ c = 1 ∧ d = 3) ∨ (a = 1 ∧ b = 1 ∧ c = 3 ∧ d = 3)) : False := by
  subst eu ev em en
  rcases hpat with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega

/-- **A nonresidue `c` (`(c/p) = −1`) is not `x²/y²` mod `p`**: `p ∣ x² − c y²` forces `p ∣ y`. -/
theorem nonresPQ {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {c : ℤ} (hc : leg p c = -1) {x y : ℤ}
    (hd : (p : ℤ) ∣ x ^ 2 - c * y ^ 2) : (p : ℤ) ∣ y := by
  rcases Int.decEq (y % (p : ℤ)) 0 with hy | hy
  · exfalso
    have hy' : ¬ (p : ℤ) ∣ y := fun h => hy (Int.emod_eq_zero_of_dvd h)
    have e : leg p (x ^ 2) = leg p (c * y ^ 2) := leg_congr p hd
    rw [show c * y ^ 2 = y ^ 2 * c from Int.mul_comm _ _, leg_sq_mul hp h3 y c hy', hc] at e
    rcases Int.decEq (x % (p : ℤ)) 0 with hx | hx
    · rw [leg_sq hp h3 x (fun h => hx (Int.emod_eq_zero_of_dvd h))] at e
      exact absurd e (by decide)
    · have hx' : (p : ℤ) ∣ x := Int.dvd_of_emod_eq_zero hx
      obtain ⟨k, hk⟩ := hx'
      rw [leg_dvd hp ⟨k * x, by rw [hk]; ring⟩] at e
      exact absurd e (by decide)
  · exact Int.dvd_of_emod_eq_zero hy

theorem leg_neg_onePQ {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) : leg p (-1) = -1 :=
  KM8.CFleg_neg_one hp (by omega) (by omega)

theorem leg_twoPQ {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) : leg p 2 = -1 := by
  rw [MCx.leg_two_mod8 hp (by omega), if_neg (by omega)]

theorem nat_dvd_of_intPQ {p x : ℕ} (h : (p : ℤ) ∣ (x : ℤ)) : p ∣ x := Int.natAbs_dvd_natAbs.mpr h

theorem dvd_sq_ofPQ {p x : ℕ} (h : p ∣ x) : p ∣ x ^ 2 := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k * x, by rw [hk]; ring⟩

theorem copr_contraPQ {p x y : ℕ} (hp2 : 2 ≤ p) (h : Nat.Coprime x y) (hx : p ∣ x) (hy : p ∣ y) :
    False := by
  have h1 := Nat.dvd_gcd hx hy
  rw [Nat.Coprime.gcd_eq_one h] at h1
  have := Nat.le_of_dvd (by decide) h1
  omega

/-- **`x² + y² = p·k` with `p ≡ 3 (mod 8)` forces `p ∣ y`** (`(−1/p) = −1`). -/
theorem sum_sqPQ {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) {x y k : ℕ} (h : x ^ 2 + y ^ 2 = p * k) :
    p ∣ y := by
  have hZ := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at hZ
  exact nat_dvd_of_intPQ (nonresPQ hp (by omega) (leg_neg_onePQ hp h8) (x := (x : ℤ))
    ⟨(k : ℤ), by linear_combination hZ⟩)

/-- **`x² + p·k = 2 y²` with `p ≡ 3 (mod 8)` forces `p ∣ y`** (`(2/p) = −1`). -/
theorem two_sqPQ {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) {x y k : ℕ} (h : x ^ 2 + p * k = 2 * y ^ 2) :
    p ∣ y := by
  have hZ := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at hZ
  exact nat_dvd_of_intPQ (nonresPQ hp (by omega) (leg_twoPQ hp h8) (x := (x : ℤ))
    ⟨-(k : ℤ), by linear_combination hZ⟩)

/-! ## 2. Splitting `pq r²` over four coprime factors -/

/-- **`p` divides one of four factors.** -/
theorem split4PQ {p : ℕ} (hp : IsPrime p) {x1 x2 x3 x4 R : ℕ} (h : x1 * x2 * x3 * x4 = p * R) :
    (∃ f, x1 = p * f ∧ f * x2 * x3 * x4 = R) ∨ (∃ f, x2 = p * f ∧ x1 * f * x3 * x4 = R) ∨
    (∃ f, x3 = p * f ∧ x1 * x2 * f * x4 = R) ∨ (∃ f, x4 = p * f ∧ x1 * x2 * x3 * f = R) := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hd : p ∣ x1 * x2 * x3 * x4 := ⟨R, h⟩
  have canc : ∀ X : ℕ, p * X = p * R → X = R := fun X e => Nat.eq_of_mul_eq_mul_left hp0 e
  rcases euclid_lemma hp _ _ hd with h1 | h4
  · rcases euclid_lemma hp _ _ h1 with h2 | h3
    · rcases euclid_lemma hp _ _ h2 with h1' | h2'
      · obtain ⟨f, rfl⟩ := h1'
        exact Or.inl ⟨f, rfl, canc _ (by rw [← h]; ring)⟩
      · obtain ⟨f, rfl⟩ := h2'
        exact Or.inr (Or.inl ⟨f, rfl, canc _ (by rw [← h]; ring)⟩)
    · obtain ⟨f, rfl⟩ := h3
      exact Or.inr (Or.inr (Or.inl ⟨f, rfl, canc _ (by rw [← h]; ring)⟩))
  · obtain ⟨f, rfl⟩ := h4
    exact Or.inr (Or.inr (Or.inr ⟨f, rfl, canc _ (by rw [← h]; ring)⟩))

/-- Divisors of four pairwise coprime numbers whose product is a square are squares. -/
theorem sq4_dvdPQ {x1 x2 x3 x4 y1 y2 y3 y4 r : ℕ} (h12 : Nat.Coprime x1 x2) (h13 : Nat.Coprime x1 x3)
    (h14 : Nat.Coprime x1 x4) (h23 : Nat.Coprime x2 x3) (h24 : Nat.Coprime x2 x4)
    (h34 : Nat.Coprime x3 x4) (d1 : y1 ∣ x1) (d2 : y2 ∣ x2) (d3 : y3 ∣ x3) (d4 : y4 ∣ x4)
    (h : y1 * y2 * y3 * y4 = r ^ 2) :
    ∃ A B C D, y1 = A ^ 2 ∧ y2 = B ^ 2 ∧ y3 = C ^ 2 ∧ y4 = D ^ 2 :=
  sq4P (Nat.Coprime.coprime_dvd_left d1 (Nat.Coprime.coprime_dvd_right d2 h12))
    (Nat.Coprime.coprime_dvd_left d1 (Nat.Coprime.coprime_dvd_right d3 h13))
    (Nat.Coprime.coprime_dvd_left d1 (Nat.Coprime.coprime_dvd_right d4 h14))
    (Nat.Coprime.coprime_dvd_left d2 (Nat.Coprime.coprime_dvd_right d3 h23))
    (Nat.Coprime.coprime_dvd_left d2 (Nat.Coprime.coprime_dvd_right d4 h24))
    (Nat.Coprime.coprime_dvd_left d3 (Nat.Coprime.coprime_dvd_right d4 h34)) h

theorem dvd_pPQ {p x f : ℕ} (h : x = p * f) : f ∣ x := ⟨p, by rw [h, Nat.mul_comm]⟩

theorem dvd_pqPQ {p q x f g : ℕ} (h : x = p * f) (h' : f = q * g) : g ∣ x :=
  ⟨p * q, by rw [h, h']; ring⟩

/-- `e² ∣ 2pq` forces `e = 1` for distinct odd primes `p, q`. -/
theorem sq_dvd_twoPQ {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    (hpq : p ≠ q) {e : ℕ} (h : e ^ 2 ∣ 2 * (p * q)) : e = 1 := by
  have hp0 : 0 < p := by omega
  have hpe : ¬ p ∣ e := by
    intro hd
    obtain ⟨k, rfl⟩ := hd
    obtain ⟨t, ht⟩ := h
    have e2 : p * (p * (k ^ 2 * t)) = p * (2 * q) := by
      rw [show p * (p * (k ^ 2 * t)) = (p * k) ^ 2 * t by ring, ← ht]; ring
    have h2q : p ∣ 2 * q := ⟨k ^ 2 * t, (Nat.eq_of_mul_eq_mul_left hp0 e2).symm⟩
    rcases euclid_lemma hp _ _ h2q with h2 | h2
    · have := Nat.le_of_dvd (by decide) h2; omega
    · rcases hq.2 p h2 with h3 | h3
      · omega
      · exact hpq h3
  have hcop : Nat.Coprime (e ^ 2) p := by
    rcases hp.2 _ (Nat.gcd_dvd_right (e ^ 2) p) with h1 | h1
    · exact h1
    · exfalso
      have h2 : p ∣ e ^ 2 := by
        have := Nat.gcd_dvd_left (e ^ 2) p
        rw [h1] at this; exact this
      rw [sq] at h2
      rcases euclid_lemma hp _ _ h2 with h3 | h3 <;> exact hpe h3
  have h2 : e ^ 2 ∣ 2 * q := Nat.Coprime.dvd_of_dvd_mul_left hcop (by
    rw [show p * (2 * q) = 2 * (p * q) by ring]; exact h)
  exact sq_dvd_twoP hq (by omega) h2

/-! ## 3. The primitive triangle -/

/-- **The primitive case** for `pq`: a primitive right triangle `a² + (2w)² = c²` with
`a · 2w = 2pq r²` leads to a contradiction (mod 8, or `(−1/p) = (2/p) = −1`) or to a triangle with
smaller hypotenuse. -/
theorem primPQ {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    {c : ℕ}
    (ih : ∀ c' < c, ∀ a b r e : ℕ, a ^ 2 + b ^ 2 = c' ^ 2 → a * b * e ^ 2 = 2 * (p * q) * r ^ 2 →
      0 < r → 0 < e → False)
    {a w r : ℕ} (h : a ^ 2 + (2 * w) ^ 2 = c ^ 2) (hcop : Nat.Coprime a (2 * w))
    (hab : a * (2 * w) = 2 * (p * q) * r ^ 2) (hr : 0 < r) : False := by
  have hp2 : 2 ≤ p := hp.1
  have hq2 : 2 ≤ q := hq.1
  have hN0 : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  have hpos : 0 < 2 * (p * q) * r ^ 2 := Nat.mul_pos (Nat.mul_pos (by decide) hN0) (Nat.pow_pos hr)
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp only [Nat.mul_zero] at hab; omega
    · exact h0
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; rw [Nat.zero_mul] at hab; omega
    · exact h0
  obtain ⟨m, n, hmn, han, hwmn, hc⟩ := pyth_param h hcop hw
  have hmn0 : 0 < m * n := by rw [← hwmn]; exact hw
  have hm0 : 0 < m := Nat.pos_of_mul_pos_right hmn0
  have hn0 : 0 < n := Nat.pos_of_mul_pos_left hmn0
  have hnm : n < m := sq_lt_sq' (by omega)
  obtain ⟨u, rfl⟩ : ∃ u, m = n + u := ⟨m - n, by omega⟩
  have hau : a = u * (2 * n + u) := by
    have e : n ^ 2 + a = n ^ 2 + u * (2 * n + u) := by
      rw [Nat.add_comm, han]; ring
    exact Nat.add_left_cancel e
  generalize hv : 2 * n + u = v at hau
  have hprod : u * v * (n + u) * n = p * (q * r ^ 2) := by
    have e : 2 * (u * v * (n + u) * n) = 2 * (p * (q * r ^ 2)) := by
      rw [show 2 * (p * (q * r ^ 2)) = 2 * (p * q) * r ^ 2 by ring, ← hab, hau, hwmn]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) e
  -- parities
  have hodd_a : a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h0
    · exfalso
      have h2 : 2 ∣ Nat.gcd a (2 * w) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) ⟨w, rfl⟩
      rw [Nat.Coprime.gcd_eq_one hcop] at h2; omega
    · exact h0
  have hu2 : u % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h0
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, u = 2 * k := ⟨u / 2, by omega⟩
      rw [hau, ← hv, hk, show 2 * k * (2 * n + 2 * k) = 2 * (k * (2 * n + 2 * k)) by ring] at hodd_a
      omega
    · exact h0
  -- pairwise coprime factors `u = m − n`, `v = m + n`, `m`, `n`
  have hcopL : ∀ x y : ℕ, x ∣ a → y ∣ 2 * w → Nat.Coprime x y := fun x y hx hy =>
    Nat.Coprime.coprime_dvd_left hx (Nat.Coprime.coprime_dvd_right hy hcop)
  have du : u ∣ a := ⟨v, hau⟩
  have dv : v ∣ a := ⟨u, by rw [hau, Nat.mul_comm]⟩
  have dm : (n + u) ∣ 2 * w := ⟨2 * n, by rw [hwmn]; ring⟩
  have dn : n ∣ 2 * w := ⟨2 * (n + u), by rw [hwmn]; ring⟩
  have cuv : Nat.Coprime u v := by
    change Nat.gcd u v = 1
    have g1 : Nat.gcd u v ∣ u := Nat.gcd_dvd_left u v
    have g2 : Nat.gcd u v ∣ v := Nat.gcd_dvd_right u v
    generalize Nat.gcd u v = g at g1 g2 ⊢
    have g3 : g ∣ 2 * n := by
      rw [← hv, Nat.add_comm] at g2
      exact (Nat.dvd_add_right g1).mp g2
    have g4 : g ∣ 2 * w := Nat.dvd_trans g3 ⟨n + u, by rw [hwmn]; ring⟩
    have := Nat.dvd_gcd (Nat.dvd_trans g1 du) g4
    rw [Nat.Coprime.gcd_eq_one hcop] at this
    exact Nat.eq_one_of_dvd_one this
  have cum := hcopL _ _ du dm
  have cun := hcopL _ _ du dn
  have cvm := hcopL _ _ dv dm
  have cvn := hcopL _ _ dv dn
  have K : ∀ {y1 y2 y3 y4 : ℕ}, y1 ∣ u → y2 ∣ v → y3 ∣ n + u → y4 ∣ n → y1 * y2 * y3 * y4 = r ^ 2 →
      ∃ A B C D, y1 = A ^ 2 ∧ y2 = B ^ 2 ∧ y3 = C ^ 2 ∧ y4 = D ^ 2 :=
    fun d1 d2 d3 d4 h => sq4_dvdPQ cuv cum cun cvm cvn hmn d1 d2 d3 d4 h
  have kp := psq_mod8P hp8
  have kq := psq_mod8P hq8
  -- `p` divides one factor, then `q` divides one factor
  rcases split4PQ hp hprod with ⟨f, hx, e⟩ | ⟨f, hx, e⟩ | ⟨f, hx, e⟩ | ⟨f, hx, e⟩
  · -- `p ∣ u`
    rcases split4PQ hq e with ⟨g, hy, e'⟩ | ⟨g, hy, e'⟩ | ⟨g, hy, e'⟩ | ⟨g, hy, e'⟩
    · -- `u = pq D²`: `B² + pq D² = 2 C²`, `(2/p) = −1`
      obtain ⟨D, B, C, A, h1, h2, h3, h4⟩ :=
        K (dvd_pqPQ hx hy) (dvd_refl _) (dvd_refl _) (dvd_refl _) e'
      have hrel : B ^ 2 + p * (q * D ^ 2) = 2 * C ^ 2 := by
        have e0 : v + u = 2 * (n + u) := by rw [← hv]; ring
        rw [h3, hx, hy, h1, h2] at e0
        exact e0
      have hC := two_sqPQ hp hp8 hrel
      exact copr_contraPQ hp2 cum ⟨q * g, by rw [hx, hy]⟩ (by rw [h3]; exact dvd_sq_ofPQ hC)
    · obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ := K (dvd_pPQ hx) (dvd_pPQ hy) (dvd_refl _) (dvd_refl _) e'
      exact kill8PQ hv hu2 (by rw [hx, h1]) (by rw [hy, h2]) h3 h4 (kp A) (kq B) (sq_mod8P C)
        (sq_mod8P D) (by decide)
    · obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ := K (dvd_pPQ hx) (dvd_refl _) (dvd_pPQ hy) (dvd_refl _) e'
      exact kill8PQ hv hu2 (by rw [hx, h1]) h2 (by rw [hy, h3]) h4 (kp A) (sq_mod8P B) (kq C)
        (sq_mod8P D) (by decide)
    · obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ := K (dvd_pPQ hx) (dvd_refl _) (dvd_refl _) (dvd_pPQ hy) e'
      exact kill8PQ hv hu2 (by rw [hx, h1]) h2 h3 (by rw [hy, h4]) (kp A) (sq_mod8P B) (sq_mod8P C)
        (kq D) (by decide)
  · -- `p ∣ v`
    rcases split4PQ hq e with ⟨g, hy, e'⟩ | ⟨g, hy, e'⟩ | ⟨g, hy, e'⟩ | ⟨g, hy, e'⟩
    · obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ := K (dvd_pPQ hy) (dvd_pPQ hx) (dvd_refl _) (dvd_refl _) e'
      exact kill8PQ hv hu2 (by rw [hy, h1]) (by rw [hx, h2]) h3 h4 (kq A) (kp B) (sq_mod8P C)
        (sq_mod8P D) (by decide)
    · -- `v = pq C²`: `C'² + D² = pq C²`, `(−1/p) = −1`
      obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ :=
        K (dvd_refl _) (dvd_pqPQ hx hy) (dvd_refl _) (dvd_refl _) e'
      have hrel : C ^ 2 + D ^ 2 = p * (q * B ^ 2) := by
        have e0 : v = (n + u) + n := by rw [← hv]; ring
        rw [h3, h4, hx, hy, h2] at e0
        exact e0.symm
      have hD := sum_sqPQ hp hp8 hrel
      exact copr_contraPQ hp2 cvn ⟨q * g, by rw [hx, hy]⟩ (by rw [h4]; exact dvd_sq_ofPQ hD)
    · obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ := K (dvd_refl _) (dvd_pPQ hx) (dvd_pPQ hy) (dvd_refl _) e'
      exact kill8PQ hv hu2 h1 (by rw [hx, h2]) (by rw [hy, h3]) h4 (sq_mod8P A) (kp B) (kq C)
        (sq_mod8P D) (by decide)
    · obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ := K (dvd_refl _) (dvd_pPQ hx) (dvd_refl _) (dvd_pPQ hy) e'
      exact kill8PQ hv hu2 h1 (by rw [hx, h2]) h3 (by rw [hy, h4]) (sq_mod8P A) (kp B) (sq_mod8P C)
        (kq D) (by decide)
  · -- `p ∣ m`
    rcases split4PQ hq e with ⟨g, hy, e'⟩ | ⟨g, hy, e'⟩ | ⟨g, hy, e'⟩ | ⟨g, hy, e'⟩
    · obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ := K (dvd_pPQ hy) (dvd_refl _) (dvd_pPQ hx) (dvd_refl _) e'
      exact kill8PQ hv hu2 (by rw [hy, h1]) h2 (by rw [hx, h3]) h4 (kq A) (sq_mod8P B) (kp C)
        (sq_mod8P D) (by decide)
    · obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ := K (dvd_refl _) (dvd_pPQ hy) (dvd_pPQ hx) (dvd_refl _) e'
      exact kill8PQ hv hu2 h1 (by rw [hy, h2]) (by rw [hx, h3]) h4 (sq_mod8P A) (kq B) (kp C)
        (sq_mod8P D) (by decide)
    · -- `m = pq A²`: `A'² + B² = 2pq A²`, `(−1/p) = −1`
      obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ :=
        K (dvd_refl _) (dvd_refl _) (dvd_pqPQ hx hy) (dvd_refl _) e'
      have hrel : A ^ 2 + B ^ 2 = p * (2 * q * C ^ 2) := by
        have e0 : u + v = 2 * (n + u) := by rw [← hv]; ring
        rw [hx, hy, h3, h1, h2] at e0
        rw [e0]; ring
      have hB := sum_sqPQ hp hp8 hrel
      exact copr_contraPQ hp2 cvm (by rw [h2]; exact dvd_sq_ofPQ hB) ⟨f, hx⟩
    · obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ := K (dvd_refl _) (dvd_refl _) (dvd_pPQ hx) (dvd_pPQ hy) e'
      exact kill8PQ hv hu2 h1 h2 (by rw [hx, h3]) (by rw [hy, h4]) (sq_mod8P A) (sq_mod8P B) (kp C)
        (kq D) (by decide)
  · -- `p ∣ n`
    rcases split4PQ hq e with ⟨g, hy, e'⟩ | ⟨g, hy, e'⟩ | ⟨g, hy, e'⟩ | ⟨g, hy, e'⟩
    · obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ := K (dvd_pPQ hy) (dvd_refl _) (dvd_refl _) (dvd_pPQ hx) e'
      exact kill8PQ hv hu2 (by rw [hy, h1]) h2 h3 (by rw [hx, h4]) (kq A) (sq_mod8P B) (sq_mod8P C)
        (kp D) (by decide)
    · obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ := K (dvd_refl _) (dvd_pPQ hy) (dvd_refl _) (dvd_pPQ hx) e'
      exact kill8PQ hv hu2 h1 (by rw [hy, h2]) h3 (by rw [hx, h4]) (sq_mod8P A) (kq B) (sq_mod8P C)
        (kp D) (by decide)
    · obtain ⟨A, B, C, D, h1, h2, h3, h4⟩ := K (dvd_refl _) (dvd_refl _) (dvd_pPQ hy) (dvd_pPQ hx) e'
      exact kill8PQ hv hu2 h1 h2 (by rw [hy, h3]) (by rw [hx, h4]) (sq_mod8P A) (sq_mod8P B) (kq C)
        (kp D) (by decide)
    · -- `n = pq B²`: the descent
      obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ :=
        K (dvd_refl _) (dvd_refl _) (dvd_refl _) (dvd_pqPQ hx hy) e'
      have hf : n = (p * q) * B ^ 2 := by rw [hx, hy, hB]; ring
      have hv2 : v % 2 = 1 := by omega
      have hNodd : (p * q) % 8 = 1 := pq_mod8PQ hp8 hq8
      generalize p * q = N at hf hN0 ih hNodd
      -- `m` is odd, so `n` is even and `B = 2B'`
      have hmodd : (n + u) % 2 = 1 := by
        have k1 := sq_mod8P D
        have k2 := sq_mod8P C
        have k3 := sq_mod8P A
        rw [hD] at hu2
        rw [hC] at hv2
        have e1 : D ^ 2 + C ^ 2 = 2 * A ^ 2 := by rw [← hD, ← hC, ← hA, ← hv]; ring
        rw [hA]
        generalize D ^ 2 = Y at *
        generalize C ^ 2 = Z at *
        generalize A ^ 2 = W at *
        omega
      have hB2 : B % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one B with h0 | h0
        · exact h0
        · exfalso
          have k := sq_parP B
          have e2 : n % 2 = 1 := by
            rw [hf, Nat.mul_mod, k, h0]; omega
          omega
      obtain ⟨B', rfl⟩ : ∃ B', B = 2 * B' := ⟨B / 2, by omega⟩
      have hB' : 0 < B' := by
        rcases Nat.eq_zero_or_pos B' with h0 | h0
        · subst h0; rw [hf, show N * (2 * 0) ^ 2 = 0 by ring] at hn0
          exact absurd hn0 (Nat.lt_irrefl 0)
        · exact h0
      have hn4 : n = 4 * (N * B' ^ 2) := by rw [hf]; ring
      -- `C = D + 2t`
      have hCD : D ^ 2 + 2 * n = C ^ 2 := by rw [← hD, ← hC, ← hv]; ring
      have hDC : D < C := sq_lt_sq' (by omega)
      obtain ⟨k, hk⟩ : ∃ k, C = D + k := ⟨C - D, by omega⟩
      have hk2 : k % 2 = 0 := by
        have e3 : D ^ 2 + 2 * n = D ^ 2 + 2 * (D * k) + k ^ 2 := by rw [hCD, hk]; ring
        have := sq_parP k
        generalize D ^ 2 = Y at *
        generalize D * k = Z at *
        generalize k ^ 2 = K' at *
        omega
      obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
      subst hk
      have hst : (D + t) * t * 1 ^ 2 = 2 * N * B' ^ 2 := by
        have e4 : D ^ 2 + 2 * n = D ^ 2 + 4 * ((D + t) * t) := by rw [hCD]; ring
        rw [hn4] at e4
        have e5 : 8 * (N * B' ^ 2) = 4 * ((D + t) * t) := by omega
        rw [Nat.one_pow, Nat.mul_one, show 2 * N * B' ^ 2 = 2 * (N * B' ^ 2) by ring]
        generalize N * B' ^ 2 = M at *
        generalize (D + t) * t = T at *
        omega
      have hA2 : (D + t) ^ 2 + t ^ 2 = A ^ 2 := by
        have e6 : 2 * A ^ 2 = 2 * ((D + t) ^ 2 + t ^ 2) := by
          rw [← hA, show 2 * (n + u) = u + v by rw [← hv]; ring, hD, hC]; ring
        exact (Nat.eq_of_mul_eq_mul_left (by decide) e6).symm
      have hlt : A < c := by
        have a1 : A ≤ A ^ 2 := le_sq_self A
        have a2 : A ^ 2 ≤ (A ^ 2) ^ 2 := le_sq_self _
        have a3 : 0 < n ^ 2 := Nat.pow_pos hn0
        rw [hc, hA]; omega
      exact ih A hlt (D + t) t B' 1 hA2 hst hB' (by decide)

/-! ## 4. No right triangle of area `pq·□` -/

/-- **No integer right triangle has area `pq` times a rational square**, `p ≠ q` primes
`≡ 3 (mod 8)`: `a² + b² = c²`, `ab e² = 2pq r²` has no solution with `r, e > 0`. -/
theorem triPQ {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    (hpq : p ≠ q) :
    ∀ c a b r e : ℕ, a ^ 2 + b ^ 2 = c ^ 2 → a * b * e ^ 2 = 2 * (p * q) * r ^ 2 → 0 < r → 0 < e →
      False := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro a b r e h hab hr he
  have hp2 : 2 ≤ p := hp.1
  have hq2 : 2 ≤ q := hq.1
  have hN0 : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  have hpos : 0 < 2 * (p * q) * r ^ 2 := Nat.mul_pos (Nat.mul_pos (by decide) hN0) (Nat.pow_pos hr)
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; rw [Nat.zero_mul, Nat.zero_mul] at hab; omega
    · exact h0
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; rw [Nat.mul_zero, Nat.zero_mul] at hab; omega
    · exact h0
  by_cases hg : Nat.gcd a b = 1
  case neg =>
    have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
    obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
    generalize Nat.gcd a b = g at *
    have hg2 : 2 ≤ g := by omega
    subst ha' hb'
    have hgc : g ∣ c := dvd_of_sq_dvd_sq ⟨a' ^ 2 + b' ^ 2, by rw [← h]; ring⟩
    obtain ⟨c', rfl⟩ := hgc
    have hc'0 : 0 < c' := by
      rcases Nat.eq_zero_or_pos c' with h0 | h0
      · exfalso; subst h0
        have : 0 < (g * a') ^ 2 := Nat.pow_pos ha
        rw [Nat.mul_zero, show (0 : ℕ) ^ 2 = 0 by rfl] at h; omega
      · exact h0
    have hlt : c' < g * c' := by
      have := Nat.mul_le_mul_right c' hg2; omega
    have hg20 : 0 < g ^ 2 := Nat.pow_pos hg0
    refine ih c' hlt a' b' r (g * e) ?_ ?_ hr (Nat.mul_pos hg0 he)
    · exact Nat.eq_of_mul_eq_mul_left hg20 (by rw [show g ^ 2 * (a' ^ 2 + b' ^ 2)
        = (g * a') ^ 2 + (g * b') ^ 2 by ring, h]; ring)
    · rw [← hab]; ring
  case pos =>
  obtain ⟨r', e', hcop, hr', he'⟩ := Nat.exists_coprime r e
  have hd0 : 0 < Nat.gcd r e := Nat.gcd_pos_of_pos_left e hr
  generalize Nat.gcd r e = d at *
  subst hr' he'
  have hd2 : 0 < d ^ 2 := Nat.pow_pos hd0
  have hab' : a * b * e' ^ 2 = 2 * (p * q) * r' ^ 2 :=
    Nat.eq_of_mul_eq_mul_left hd2 (by
      rw [show d ^ 2 * (a * b * e' ^ 2) = a * b * (e' * d) ^ 2 by ring, hab]; ring)
  have he1 : e' = 1 := by
    refine sq_dvd_twoPQ hp hq hp8 hq8 hpq ?_
    exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow 2 2 hcop.symm)
      ⟨a * b, by rw [← hab']; ring⟩
  subst he1
  rw [Nat.one_pow, Nat.mul_one] at hab'
  have hr'0 : 0 < r' := by
    rcases Nat.eq_zero_or_pos r' with h0 | h0
    · subst h0; rw [Nat.zero_mul] at hr; omega
    · exact h0
  obtain ⟨w, hw | hw⟩ := split2 b
  · subst hw
    exact primPQ hp hq hp8 hq8 ih h hg hab' hr'0
  · obtain ⟨w, hw' | hw'⟩ := split2 a
    · subst hw'
      exact primPQ hp hq hp8 hq8 ih (by rw [Nat.add_comm]; exact h) (Nat.Coprime.symm hg)
        (by rw [Nat.mul_comm]; exact hab') hr'0
    · exact legs_not_both_odd h (by omega) (by omega)

/-! ## 5. The curve `y² = x³ − (pq)²x` -/

/-- **A rational point of `y² = x³ − (pq)²x` has `y = 0`**, projectively. -/
theorem curve_Y_zeroPQ {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3)
    (hq8 : q % 8 = 3) (hpq : p ≠ q) {X Y Z : ℤ} (hZ : Z ≠ 0)
    (h : Y ^ 2 * Z = X ^ 3 - ((p * q : ℕ) : ℤ) ^ 2 * X * Z ^ 2) : Y = 0 := by
  by_cases hY : Y = 0
  · exact hY
  exfalso
  generalize hN : p * q = N at h
  have hABC : (X ^ 2 - (N : ℤ) ^ 2 * Z ^ 2) ^ 2 + (2 * (N : ℤ) * X * Z) ^ 2
      = (X ^ 2 + (N : ℤ) ^ 2 * Z ^ 2) ^ 2 := by ring
  have hAB : (X ^ 2 - (N : ℤ) ^ 2 * Z ^ 2) * (2 * (N : ℤ) * X * Z) = 2 * (N : ℤ) * (Z * Y) ^ 2 := by
    linear_combination (-2 * (N : ℤ) * Z) * h
  generalize X ^ 2 - (N : ℤ) ^ 2 * Z ^ 2 = A at *
  generalize 2 * (N : ℤ) * X * Z = B at *
  generalize X ^ 2 + (N : ℤ) ^ 2 * Z ^ 2 = C at *
  have hD : Z * Y ≠ 0 := Int.mul_ne_zero hZ hY
  generalize Z * Y = D at *
  refine triPQ hp hq hp8 hq8 hpq C.natAbs A.natAbs B.natAbs D.natAbs 1 ?_ ?_
    (Int.natAbs_pos.mpr hD) (by decide)
  · apply Int.ofNat.inj
    change ((A.natAbs ^ 2 + B.natAbs ^ 2 : ℕ) : ℤ) = ((C.natAbs ^ 2 : ℕ) : ℤ)
    rw [Int.natCast_add, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow, Int.natAbs_sq,
      Int.natAbs_sq, Int.natAbs_sq]; exact hABC
  · rw [Nat.one_pow, Nat.mul_one, ← Int.natAbs_mul, hAB, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_natCast, hN]
    rfl

/-- **Genocchi: `pq` (`p ≠ q` primes `≡ 3 mod 8`) is not a congruent number**: the integer
projective points of `Y²Z = X³ − (pq)²XZ²` with `Z ≠ 0` are `(0 : 0 : 1)`, `(±pq : 0 : 1)` (up to
scaling); `E_{pq}(ℚ)` is its 2-torsion and has rank `0`. -/
theorem curve_pointsPQ {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3)
    (hq8 : q % 8 = 3) (hpq : p ≠ q) :
    ∀ X Y Z : ℤ, Z ≠ 0 → Y ^ 2 * Z = X ^ 3 - ((p * q : ℕ) : ℤ) ^ 2 * X * Z ^ 2 →
      Y = 0 ∧ (X = 0 ∨ X = ((p * q : ℕ) : ℤ) * Z ∨ X = -((p * q : ℕ) : ℤ) * Z) := by
  intro X Y Z hZ h
  have hY := curve_Y_zeroPQ hp hq hp8 hq8 hpq hZ h
  refine ⟨hY, ?_⟩
  subst hY
  generalize ((p * q : ℕ) : ℤ) = N at h ⊢
  have : X * ((X - N * Z) * (X + N * Z)) = 0 := by linear_combination -h
  rcases Int.mul_eq_zero.mp this with h1 | h1
  · exact Or.inl h1
  rcases Int.mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inr (Or.inl (by linear_combination h2))
  · exact Or.inr (Or.inr (by linear_combination h2))

end TDLean.Millennium.BSD.CF
