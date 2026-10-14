/-
  TDLean.Spectral.FermatTwoSquares

  ORACLE: spectral-theory/FermatTwoSquares.v

  WHAT IS PROVED. Fermat's two-square theorem by Euler's descent: a prime `p ≡ 1 (mod 4)` is
  `a² + b²` over ℤ (`fermat_two_squares`). Steps: a nearest residue `u ≡ a (mod m)` with
  `|2u| ≤ m` (`nearest_rep`); cancellation (`Zcancel`); for a prime `p`, one descent step
  `m p = a² + b²`, `1 < m < p` ⇒ `r p = A² + B²` with `0 < r < m` (`descent_step`, through
  Brahmagupta–Fibonacci); iterated on a fuel bound (`descent_fuel`) and packaged
  (`fermat_core`: any `m p = a² + b²` with `0 < m < p` forces `p = A² + B²`); the seed
  `p ∣ x² + 1` is wave 5's `SumTwoSquares.neg1_QR`. All 7 Rocq results (with `Hpge2`) are
  ported with the Rocq proofs.

  TRANSCRIPTION. Rocq's `prime p` on `Z` is `PrimeFactorizationN.ZPrime p` (`Prime p ∧ 0 < p`);
  on `Z.of_nat pn` it is `pn.Prime` (`EuclidPrimes.zprime_natCast_iff`). `(m | a)` is `∣`.
  The section variable `p` and hypothesis `Hp` become explicit arguments.

  MATHLIB IDENTIFICATIONS. The conclusion is `SumTwoSquares.sum2 p`
  (`fermat_two_squares_sum2`), which is wave 5's `SumTwoSquares.fermat_sum_two_squares`
  (mathlib's `Nat.Prime.sq_add_sq`, the Gaussian-integer proof); here it is reproved by
  descent and the two are linked (`fermat_two_squares_iff_sq_add_sq`: the same statement as
  `∃ a b : ℕ, a² + b² = p`). `pn % 4 = 1` is exactly mathlib's hypothesis `p % 4 ≠ 3` for odd
  primes (`mod_four_eq_one_iff`).

  FINDINGS. All true as stated; nothing vacuous. The hypothesis `pn % 4 = 1` is not necessary:
  `2 = 1² + 1²` (`two_eq_sum_sq`); the exact condition is `pn % 4 ≠ 3`
  (`SumTwoSquares.sum2_prime_iff`). Rocq "Closed under the global context"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SumTwoSquares
import TDLean.Spectral.PrimeFactorizationN
import TDLean.Spectral.EuclidPrimes

namespace TDLean.Spectral.FermatTwoSquares

open TDLean.Spectral.PrimeFactorizationN TDLean.Spectral.SumTwoSquares

/-- ORACLE: spectral-theory/FermatTwoSquares.v : nearest_rep.
A residue `u ≡ a (mod m)` with `−m ≤ 2u ≤ m`. -/
theorem nearest_rep (m a : ℤ) (hm : 0 < m) : ∃ u, m ∣ a - u ∧ -m ≤ 2 * u ∧ 2 * u ≤ m := by
  have h1 := Int.emod_nonneg a hm.ne'
  have h2 := Int.emod_lt_of_pos a hm
  have hdm := Int.mul_ediv_add_emod a m
  by_cases h : 2 * (a % m) ≤ m
  · exact ⟨a % m, ⟨a / m, by linarith⟩, by omega, h⟩
  · exact ⟨a % m - m, ⟨a / m + 1, by linarith⟩, by omega, by omega⟩

/-- ORACLE: spectral-theory/FermatTwoSquares.v : Zcancel. -/
theorem Zcancel (k x y : ℤ) (hk : k ≠ 0) (h : k * x = k * y) : x = y :=
  mul_left_cancel₀ hk h

section Fermat

variable (p : ℤ) (Hp : ZPrime p)
include Hp

/-- ORACLE: spectral-theory/FermatTwoSquares.v : Hpge2. -/
theorem Hpge2 : 2 ≤ p := by have := Hp.one_lt; omega

/-- A positive divisor of a prime `p` is `1` or `p`. -/
theorem pos_dvd_prime (m : ℤ) (hm : 0 < m) (hd : m ∣ p) : m = 1 ∨ m = p := by
  obtain ⟨k, hk⟩ := hd
  rcases Hp.1.irreducible.isUnit_or_isUnit hk with h | h
  · rcases Int.isUnit_iff.1 h with h | h <;> omega
  · have hp0 := Hp.2
    rcases Int.isUnit_iff.1 h with h | h <;> subst h
    · right; linarith
    · nlinarith

/-- ORACLE: spectral-theory/FermatTwoSquares.v : descent_step.
From `m p = a² + b²`, `1 < m < p`: some `r p = A² + B²` with `0 < r < m`. -/
theorem descent_step (m a b : ℤ) (hm1 : 1 < m) (hmp : m < p) (heq : m * p = a * a + b * b) :
    ∃ r A B, (0 < r ∧ r < m) ∧ r * p = A * A + B * B := by
  have hm0 : 0 < m := by omega
  obtain ⟨u, hu, hub1, hub2⟩ := nearest_rep m a hm0
  obtain ⟨v, hv, hvb1, hvb2⟩ := nearest_rep m b hm0
  have hdr : m ∣ u * u + v * v := by
    have : u * u + v * v = (a * a + b * b) - ((a - u) * (a + u) + (b - v) * (b + v)) := by ring
    rw [this, ← heq]
    exact dvd_sub (dvd_mul_right _ _) (dvd_add (dvd_mul_of_dvd_left hu _)
      (dvd_mul_of_dvd_left hv _))
  have hdA : m ∣ a * u + b * v := by
    have : a * u + b * v = (a * a + b * b) - (a * (a - u) + b * (b - v)) := by ring
    rw [this, ← heq]
    exact dvd_sub (dvd_mul_right _ _) (dvd_add (dvd_mul_of_dvd_right hu _)
      (dvd_mul_of_dvd_right hv _))
  have hdB : m ∣ a * v - b * u := by
    have : a * v - b * u = b * (a - u) - a * (b - v) := by ring
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
  obtain ⟨r, hr⟩ := hdr
  obtain ⟨A, hA⟩ := hdA
  obtain ⟨B, hB⟩ := hdB
  refine ⟨r, A, B, ?_⟩
  have hcancel : m * m * (p * r) = m * m * (A * A + B * B) := by
    have e1 : m * m * (A * A + B * B) = (m * A) * (m * A) + (m * B) * (m * B) := by ring
    have e2 : m * m * (p * r) = (m * p) * (m * r) := by ring
    rw [e1, ← hA, ← hB, e2, ← hr, heq]; ring
  have hprAB : p * r = A * A + B * B := Zcancel _ _ _ (by positivity) hcancel
  have hr0 : 0 ≤ r := by nlinarith
  have hrm : r < m := by nlinarith
  have hrpos : 0 < r := by
    rcases hr0.lt_or_eq with h | h
    · exact h
    exfalso
    subst h
    have hu0 : u = 0 := by nlinarith
    have hv0 : v = 0 := by nlinarith
    subst hu0; subst hv0
    rw [sub_zero] at hu hv
    obtain ⟨ka, hka⟩ := hu
    obtain ⟨kb, hkb⟩ := hv
    have hmp' : m ∣ p := ⟨ka * ka + kb * kb, by
      apply Zcancel m _ _ hm0.ne'
      rw [heq, hka, hkb]; ring⟩
    rcases pos_dvd_prime p Hp m hm0 hmp' with h | h <;> omega
  exact ⟨⟨hrpos, hrm⟩, by rw [← hprAB]; ring⟩

/-- ORACLE: spectral-theory/FermatTwoSquares.v : descent_fuel. -/
theorem descent_fuel (n : ℕ) : ∀ m a b : ℤ, m.toNat ≤ n → 0 < m → m < p →
    m * p = a * a + b * b → ∃ A B, p = A * A + B * B := by
  induction n with
  | zero => intro m a b hn hm0; omega
  | succ n ih =>
    intro m a b hn hm0 hmp heq
    by_cases hE : m = 1
    · subst hE; exact ⟨a, b, by linarith⟩
    · obtain ⟨r, A, B, ⟨hr0, hrm⟩, hrp⟩ := descent_step p Hp m a b (by omega) hmp heq
      exact ih r A B (by omega) hr0 (by omega) hrp

/-- ORACLE: spectral-theory/FermatTwoSquares.v : fermat_core.
Any `m p = a² + b²` with `0 < m < p` forces `p = A² + B²`. -/
theorem fermat_core (m a b : ℤ) (hm0 : 0 < m) (hmp : m < p) (heq : m * p = a * a + b * b) :
    ∃ A B, p = A * A + B * B :=
  descent_fuel p Hp (m.toNat + 1) m a b (by omega) hm0 hmp heq

end Fermat

/-- ORACLE: spectral-theory/FermatTwoSquares.v : fermat_two_squares.
**Fermat's two-square theorem**, by descent: a prime `p ≡ 1 (mod 4)` is `a² + b²`. -/
theorem fermat_two_squares (pn : ℕ) (hp : pn.Prime) (hmod : pn % 4 = 1) :
    ∃ a b : ℤ, (pn : ℤ) = a * a + b * b := by
  have hZ : ZPrime (pn : ℤ) := (EuclidPrimes.zprime_natCast_iff pn).2 hp
  set p : ℤ := (pn : ℤ) with hpdef
  have hp2 : 2 ≤ p := Hpge2 p hZ
  have hdiv4 : 4 ∣ pn - 1 := ⟨pn / 4, by omega⟩
  obtain ⟨x, hx⟩ := neg1_QR pn hp hdiv4
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hx
  have hpX : p ∣ (x : ℤ) * x + 1 := ⟨k, by rw [hpdef]; exact_mod_cast hk⟩
  obtain ⟨u, hu, hub1, hub2⟩ := nearest_rep p x (by omega)
  have hpu : p ∣ u * u + 1 := by
    have : u * u + 1 = ((x : ℤ) * x + 1) - (x - u) * (u + x) := by ring
    rw [this]; exact dvd_sub hpX (dvd_mul_of_dvd_left hu _)
  obtain ⟨m, hm⟩ := hpu
  have hm0 : 0 < m := by nlinarith
  have hmlt : m < p := by nlinarith
  exact fermat_core p hZ m u 1 hm0 hmlt (by linarith)

/-! ## Links -/

/-- The conclusion is wave 5's `sum2` (which `SumTwoSquares.fermat_sum_two_squares` gets from
mathlib's `Nat.Prime.sq_add_sq`). -/
theorem fermat_two_squares_sum2 (pn : ℕ) (hp : pn.Prime) (hmod : pn % 4 = 1) : sum2 pn :=
  fermat_two_squares pn hp hmod

/-- The descent and the Gaussian-integer route give the same theorem:
`fermat_two_squares`'s conclusion is mathlib's `∃ a b : ℕ, a² + b² = p`. -/
theorem fermat_two_squares_iff_sq_add_sq (pn : ℕ) :
    (∃ a b : ℤ, (pn : ℤ) = a * a + b * b) ↔ ∃ a b : ℕ, a ^ 2 + b ^ 2 = pn := by
  change sum2 pn ↔ _
  rw [sum2_natCast_iff_exists]
  exact ⟨fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩, fun ⟨a, b, h⟩ => ⟨a, b, h.symm⟩⟩

/-- For an odd prime, `p % 4 = 1` is mathlib's `p % 4 ≠ 3`. -/
theorem mod_four_eq_one_iff (pn : ℕ) (hp : pn.Prime) (h2 : pn ≠ 2) :
    pn % 4 = 1 ↔ pn % 4 ≠ 3 := by
  have hodd := hp.eq_one_or_self_of_dvd 2
  constructor
  · omega
  · intro h
    have : pn % 2 = 1 := by
      rcases Nat.even_or_odd pn with he | ho
      · exact absurd ((hp.even_iff).1 he) h2
      · exact Nat.odd_iff.1 ho
    omega

/-- `pn % 4 = 1` is not necessary: `2 = 1² + 1²`. -/
theorem two_eq_sum_sq : (2 : ℤ) = 1 * 1 + 1 * 1 ∧ ¬ (2 % 4 = 1) := ⟨by norm_num, by decide⟩

end TDLean.Spectral.FermatTwoSquares
