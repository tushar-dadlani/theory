import TDLean.Millennium.BSDGaussMod8

/-!
# BSD-3: Gauss's formula for `y² = x³ − x`, in general, choice-free

**`gauss_formula`**: for every prime `p ≡ 1 (mod 4)` and every `p = a² + b²` with `b` even and
`a + b ≡ 1 (mod 4)`, `a_p = 2a` for `E : y² = x³ − x`. With `ap_W32_three` (`a_p = 0` for
`p ≡ 3 (mod 4)`, `BSDGauss.lean`) this is Gauss's theorem (1814) on the point counts of `E`.

Proof, from the three ingredients:

* `jacobsthal` (`BSDGaussJac.lean`): `a_p² + B² = 4p` for some integer `B`;
* `ap_mod8` (`BSDGaussMod8.lean`): `a_p ≡ 3 − p (mod 8)`; so `a_p = 2A` with `A` odd, `B = 2B'`
  and `p = A² + B'²`;
* `two_sq_unique`: a prime has one representation as a sum of two squares, up to order and
  signs (`p ∣ (aB − bA)(aB + bA)` and `(aA ± bB)² + (aB ∓ bA)² = p²`). Parity forces
  `A² = a²`; and `2a ≡ 3 − p (mod 8)` (`sign_mod8`) fixes the sign: `A = a`.

Tier `[propext, Quot.sound]`, no `Classical.choice` (`Audit/MillenniumBSD3.lean`).
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Uniqueness of the two-squares representation -/

theorem k_small {p : ℕ} (hp0 : 0 < p) {X k : ℤ} (h : X * X + (p * k) * (p * k) = (p : ℤ) * p) :
    k = 0 ∨ X = 0 := by
  have hX : 0 ≤ X * X := by
    rcases Int.le_total 0 X with h0 | h0
    · exact Int.mul_nonneg h0 h0
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h0 h0
  have hk := le_sq k
  rw [show k ^ 2 = k * k by ring] at hk
  have hpp : 0 < (p : ℤ) * p := Int.mul_pos (by omega) (by omega)
  -- `p² (1 − k²) = X² ≥ 0`, so `k² ≤ 1`
  have e : (p : ℤ) * p * (1 - k * k) = X * X := by linear_combination -h
  have hk1 : k * k ≤ 1 := by
    rcases Int.lt_or_le 1 (k * k) with hlt | hle
    · exfalso
      have : (p : ℤ) * p * (1 - k * k) < 0 := Int.mul_neg_of_pos_of_neg hpp (by omega)
      omega
    · exact hle
  rcases Int.lt_trichotomy k 0 with hk0 | hk0 | hk0
  · right
    have : k = -1 := by omega
    subst this
    have : X * X = 0 := by linear_combination h
    exact (Int.mul_eq_zero.mp this).elim id id
  · left; exact hk0
  · right
    have : k = 1 := by omega
    subst this
    have : X * X = 0 := by linear_combination h
    exact (Int.mul_eq_zero.mp this).elim id id

/-- **A prime is a sum of two squares in essentially one way.** -/
theorem two_sq_unique {p : ℕ} (hp : IsPrime p) {A B a b : ℤ} (h1 : (p : ℤ) = A ^ 2 + B ^ 2)
    (h2 : (p : ℤ) = a ^ 2 + b ^ 2) : A ^ 2 = a ^ 2 ∨ A ^ 2 = b ^ 2 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hpz : (p : ℤ) ≠ 0 := by omega
  have hd : (p : ℤ) ∣ (a * B - b * A) * (a * B + b * A) :=
    ⟨a ^ 2 - A ^ 2, by linear_combination A ^ 2 * h2 - a ^ 2 * h1⟩
  rcases zdvd_mul hp _ _ hd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hs : (a * A + b * B) * (a * A + b * B) + (p * k) * (p * k) = (p : ℤ) * p := by
      rw [← hk]; linear_combination -(A ^ 2 + B ^ 2) * h2 - (p : ℤ) * h1
    rcases k_small hp0 hs with h0 | h0
    · subst h0
      left
      have : (p : ℤ) * B ^ 2 = p * b ^ 2 := by
        linear_combination B ^ 2 * h2 - b ^ 2 * h1 + (a * B + b * A) * hk
      have hB := Int.eq_of_mul_eq_mul_left hpz this
      linear_combination h2 - h1 - hB
    · right
      have : (p : ℤ) * A ^ 2 = p * b ^ 2 := by
        linear_combination A ^ 2 * h2 - b ^ 2 * h1 + (a * A - b * B) * h0
      exact Int.eq_of_mul_eq_mul_left hpz this
  · have hs : (a * A - b * B) * (a * A - b * B) + (p * k) * (p * k) = (p : ℤ) * p := by
      rw [← hk]; linear_combination -(A ^ 2 + B ^ 2) * h2 - (p : ℤ) * h1
    rcases k_small hp0 hs with h0 | h0
    · subst h0
      left
      have : (p : ℤ) * B ^ 2 = p * b ^ 2 := by
        linear_combination B ^ 2 * h2 - b ^ 2 * h1 + (a * B - b * A) * hk
      have hB := Int.eq_of_mul_eq_mul_left hpz this
      linear_combination h2 - h1 - hB
    · right
      have : (p : ℤ) * A ^ 2 = p * b ^ 2 := by
        linear_combination A ^ 2 * h2 - b ^ 2 * h1 + (a * A + b * B) * h0
      exact Int.eq_of_mul_eq_mul_left hpz this

/-! ## 2. Parities and the sign -/

theorem not_odd_sq_eq_even_sq (s r : ℤ) : (2 * s + 1) ^ 2 ≠ (2 * r) ^ 2 := by
  intro h
  have : 1 = 4 * (r * r - s * s - s) := by linear_combination h
  omega

theorem odd_repr (x : ℤ) (h : x % 2 = 1) : x = 2 * (x / 2) + 1 := by
  have := Int.emod_add_mul_ediv x 2; omega

theorem even_repr (x : ℤ) (h : x % 2 = 0) : x = 2 * (x / 2) := by
  have := Int.emod_add_mul_ediv x 2; omega

/-- `2a ≡ 3 − (a² + b²) (mod 8)` for `b` even and `a + b ≡ 1 (mod 4)`. -/
theorem sign_mod8 (a b : ℤ) (hb : b % 2 = 0) (h4 : (a + b) % 4 = 1) :
    ∃ k : ℤ, 3 - (a ^ 2 + b ^ 2) - 2 * a = 8 * k := by
  have ea := Int.emod_add_mul_ediv a 4
  have eb := Int.emod_add_mul_ediv b 4
  generalize a / 4 = u at ea
  generalize b / 4 = v at eb
  have hcase : (a % 4 = 1 ∧ b % 4 = 0) ∨ (a % 4 = 3 ∧ b % 4 = 2) := by
    have hb4 : b % 4 = 0 ∨ b % 4 = 2 := by omega
    rcases hb4 with hb4 | hb4
    · left; exact ⟨by omega, hb4⟩
    · right; exact ⟨by omega, hb4⟩
  rcases hcase with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
  · rw [ha] at ea; rw [hb'] at eb
    refine ⟨-2 * u * u - 2 * u - 2 * v * v, ?_⟩
    rw [← ea, ← eb]; ring
  · rw [ha] at ea; rw [hb'] at eb
    refine ⟨-2 * u * u - 4 * u - 2 * v * v - 2 * v - 2, ?_⟩
    rw [← ea, ← eb]; ring

/-! ## 3. Gauss's formula -/

/-- **Gauss's formula** for `E : y² = x³ − x`: at every prime `p ≡ 1 (mod 4)`, for every
`p = a² + b²` with `b` even and `a + b ≡ 1 (mod 4)`, `a_p = 2a`. -/
theorem gauss_formula {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1) (a b : ℤ)
    (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (h4 : (a + b) % 4 = 1) :
    apZ W32 p = 2 * a := by
  obtain ⟨B, hB⟩ := jacobsthal hp h1
  obtain ⟨m, hm⟩ := ap_mod8 hp h1
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (p : ℤ) = 4 * q + 1 := ⟨(p : ℤ) / 4, by omega⟩
  -- `a_p = 2A`, `A` odd
  generalize hA : 1 - 2 * q + 4 * m = A
  have hap : apZ W32 p = 2 * A := by rw [hm, hq, ← hA]; ring
  have hAodd : A = 2 * (2 * m - q) + 1 := by rw [← hA]; ring
  -- `B` is even
  have hBe : B % 2 = 0 := by
    by_cases h : B % 2 = 0
    · exact h
    · exfalso
      have e := odd_repr B (by omega)
      generalize B / 2 = t at e
      rw [hap, e] at hB
      have : 1 = 4 * (p - A * A - t * t - t) := by linear_combination hB
      omega
  have e := even_repr B hBe
  generalize B / 2 = B' at e
  rw [hap, e] at hB
  have hp2 : (p : ℤ) = A ^ 2 + B' ^ 2 := by
    have h4p : (4 : ℤ) * p = 4 * (A ^ 2 + B' ^ 2) := by linear_combination -hB
    exact Int.eq_of_mul_eq_mul_left (by decide) h4p
  -- `A² = a²`
  have hbe := even_repr b hb
  generalize b / 2 = r at hbe
  have hsq : A ^ 2 = a ^ 2 := by
    rcases two_sq_unique hp hp2 hab with h | h
    · exact h
    · exfalso
      rw [hAodd, hbe] at h
      exact not_odd_sq_eq_even_sq _ _ h
  -- `a` is odd
  have haodd : a % 2 = 1 := by
    by_cases h : a % 2 = 0
    · exfalso
      have ea := even_repr a h
      generalize a / 2 = s at ea
      rw [ea, hbe] at hab
      have : (p : ℤ) = 4 * (s * s + r * r) := by linear_combination hab
      omega
    · omega
  -- the sign
  have hfac : (A - a) * (A + a) = 0 := by linear_combination hsq
  rcases Int.mul_eq_zero.mp hfac with h | h
  · rw [hap]; linear_combination 2 * h
  · exfalso
    have hAa : A = -a := by linear_combination h
    obtain ⟨k, hk⟩ := sign_mod8 a b hb h4
    rw [← hab] at hk
    -- `2A = a_p = 3 − p + 8m` and `2a = 3 − p − 8k`, `A = −a` ⇒ `4a ≡ 0 (mod 8)`
    have : 4 * a = 8 * (-m - k) := by
      have e1 : 2 * A = 3 - p + 8 * m := by rw [← hap, hm]
      rw [hAa] at e1
      linear_combination -e1 - hk
    omega

/-- **Fermat's two-squares theorem**, choice-free, as a by-product: every prime `p ≡ 1 (mod 4)`
is `a² + b²` with `b` even and `a + b ≡ 1 (mod 4)`, and then `a_p = 2a`. -/
theorem fermat_two_sq {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 ∧ b % 2 = 0 ∧ (a + b) % 4 = 1 ∧ apZ W32 p = 2 * a := by
  obtain ⟨B, hB⟩ := jacobsthal hp h1
  obtain ⟨m, hm⟩ := ap_mod8 hp h1
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (p : ℤ) = 4 * q + 1 := ⟨(p : ℤ) / 4, by omega⟩
  generalize hA : 1 - 2 * q + 4 * m = A
  have hap : apZ W32 p = 2 * A := by rw [hm, hq, ← hA]; ring
  have hAodd : A % 2 = 1 := by omega
  have hBe : B % 2 = 0 := by
    by_cases h : B % 2 = 0
    · exact h
    · exfalso
      have e := odd_repr B (by omega)
      generalize B / 2 = t at e
      rw [hap, e] at hB
      have : 1 = 4 * (p - A * A - t * t - t) := by linear_combination hB
      omega
  have e := even_repr B hBe
  generalize B / 2 = B' at e
  rw [hap, e] at hB
  have hp2 : (p : ℤ) = A ^ 2 + B' ^ 2 := by
    have h4p : (4 : ℤ) * p = 4 * (A ^ 2 + B' ^ 2) := by linear_combination -hB
    exact Int.eq_of_mul_eq_mul_left (by decide) h4p
  have hB'e : B' % 2 = 0 := by
    by_cases h : B' % 2 = 0
    · exact h
    · exfalso
      -- `A`, `B'` both odd would make `p` even
      have ea := odd_repr A hAodd
      have eb := odd_repr B' (by omega)
      generalize A / 2 = s at ea
      generalize B' / 2 = t at eb
      rw [ea, eb] at hp2
      have : (p : ℤ) = 2 * (2 * s * s + 2 * s + 2 * t * t + 2 * t + 1) := by
        linear_combination hp2
      omega
  by_cases hs : (A + B') % 4 = 1
  · exact ⟨A, B', hp2, hB'e, hs, hap⟩
  · have hs' : (-A + B') % 4 = 1 := by omega
    have hg := gauss_formula hp h1 (-A) B' (by rw [hp2]; ring) hB'e hs'
    exact ⟨-A, B', by rw [hp2]; ring, hB'e, hs', hg⟩

/-- **Gauss's theorem for `y² = x³ − x`**, both cases. -/
theorem gauss_theorem {p : ℕ} (hp : IsPrime p) :
    (p % 4 = 3 → apZ W32 p = 0) ∧
    (p % 4 = 1 → ∀ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 → b % 2 = 0 → (a + b) % 4 = 1 →
      apZ W32 p = 2 * a) :=
  ⟨fun h3 => ap_W32_three hp h3, fun h1 a b hab hb h4 => gauss_formula hp h1 a b hab hb h4⟩

end TDLean.Millennium.BSD.CF
