/-
  TDLean.Spectral.SumTwoSquaresConverse

  ORACLE: spectral-theory/SumTwoSquaresConverse.v

  WHAT IS PROVED. The converse half of the two-squares theorem, and the blocks of the
  characterisation (`sum2 n` is `n = a² + b²` over ℤ, `SumTwoSquares.sum2`):
  * `div4`: the divisors of `4` are `1, 2, 4`;
  * `neg1_not_QR`: for a prime `q ≡ 3 (mod 4)`, no `x` has `q ∣ x² + 1` (over ℕ);
    `neg1_not_QR_Z`: the same over ℤ;
  * `prime3_obstruction`: such a `q` dividing `a² + b²` divides `a` and `b`;
  * `prime3_descent`: such a `q` dividing a positive `sum2 n` has `q² ∣ n` and
    `sum2 (n / q²)`;
  * the sufficiency blocks `sum2_0`, `sum2_1`, `sum2_2`, `sum2_sq`, `sum2_prime1` (Fermat, via
    wave 5's descent `FermatTwoSquares.fermat_two_squares`), and the master conjunction
    `two_squares_characterisation` (which also uses `SumTwoSquares.sum2_mul`).
  All 11 Rocq results ported.

  BEYOND ROCQ. The Rocq header says the "global bookkeeping that stitches these into a single
  valuation-parity iff ... is not done here". It is done here in two ways:
  * from the Rocq necessity engine alone, by strong induction on `n`:
    `even_padicValInt_of_sum2` — if `sum2 n`, `n ≠ 0`, `q ≡ 3 (mod 4)` prime, then
    `v_q(n)` is even;
  * the full characterisation over ℤ, `sum2_iff`:
    `sum2 n ↔ 0 ≤ n ∧ ∀ q prime, q ≡ 3 (mod 4) → Even (v_q |n|)`, from wave 5's
    `SumTwoSquares.sum2_natCast_iff` (mathlib's `Nat.eq_sq_add_sq_iff`).

  MATHLIB IDENTIFICATIONS. Rocq `prime (Z.of_nat q)` is `Nat.Prime q`
  (`EuclidPrimes.zprime_natCast_iff`); the statements here use `Nat.Prime`.
  `neg1_not_QR` is the `p % 4 = 3` half of `ZMod.exists_sq_eq_neg_one_iff` (through
  `SumTwoSquares.neg1_QR_iff`; the Rocq order-4 argument is not needed);
  `prime3_obstruction` is proved in the field `ZMod q` (`a ≠ 0 ⇒ (b/a)² = −1`, contradicting
  `not_isSquare_neg_one`); the valuation statement is `Nat.eq_sq_add_sq_iff`.

  FINDINGS. All true as stated; nothing vacuous. `prime3_descent`'s hypothesis `0 < n` is not
  needed (at `n = 0`, `q² ∣ 0` and `sum2 0`): `prime3_descent'`. Rocq "Closed under the
  global context"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FermatTwoSquares

namespace TDLean.Spectral.SumTwoSquaresConverse

open TDLean.Spectral.SumTwoSquares (sum2 sum2_mul neg1_QR_iff sum2_natCast_iff)

/-! ## 1. `−1` is not a square mod `q ≡ 3 (mod 4)` -/

/-- ORACLE: spectral-theory/SumTwoSquaresConverse.v : div4. -/
theorem div4 (n : ℕ) (hd : n ∣ 4) : n = 1 ∨ n = 2 ∨ n = 4 := by
  have : n ∈ Nat.divisors 4 := Nat.mem_divisors.2 ⟨hd, by norm_num⟩
  have h4 : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [h4] at this
  simpa using this

/-- ORACLE: spectral-theory/SumTwoSquaresConverse.v : neg1_not_QR.
    For a prime `q ≡ 3 (mod 4)`, `q ∤ x² + 1`. -/
theorem neg1_not_QR (q : ℕ) (hq : q.Prime) (hmod : q % 4 = 3) (x : ℕ) :
    (x * x + 1) % q ≠ 0 := fun h => (neg1_QR_iff q hq).1 ⟨x, h⟩ hmod

/-- In `ZMod q`, `−1` is not a square. -/
theorem not_isSquare_neg_one (q : ℕ) (hq : q.Prime) (hmod : q % 4 = 3) :
    ¬ IsSquare (-1 : ZMod q) := by
  haveI := Fact.mk hq
  rw [ZMod.exists_sq_eq_neg_one_iff]; omega

/-- ORACLE: spectral-theory/SumTwoSquaresConverse.v : neg1_not_QR_Z. -/
theorem neg1_not_QR_Z (q : ℕ) (hq : q.Prime) (hmod : q % 4 = 3) (X : ℤ) :
    ¬ (q : ℤ) ∣ X * X + 1 := by
  intro h
  apply not_isSquare_neg_one q hq hmod
  refine ⟨(X : ZMod q), ?_⟩
  have : ((X * X + 1 : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at this
  linear_combination -this

/-! ## 2. The obstruction -/

/-- ORACLE: spectral-theory/SumTwoSquaresConverse.v : prime3_obstruction.
    `q ≡ 3 (mod 4)` prime, `q ∣ a² + b²` ⇒ `q ∣ a` and `q ∣ b`. -/
theorem prime3_obstruction (q : ℕ) (a b : ℤ) (hq : q.Prime) (hmod : q % 4 = 3)
    (hdvd : (q : ℤ) ∣ a * a + b * b) : (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b := by
  haveI := Fact.mk hq
  have h0 : ((a : ZMod q)) * a + (b : ZMod q) * b = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
    push_cast at this; exact this
  have ha : (a : ZMod q) = 0 := by
    by_contra ha
    apply not_isSquare_neg_one q hq hmod
    refine ⟨(b : ZMod q) / a, ?_⟩
    field_simp
    linear_combination -h0
  have hb : (b : ZMod q) = 0 := by
    rw [ha] at h0; simpa using h0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hb⟩

/-! ## 3. The necessity engine -/

/-- `prime3_descent` without `0 < n`. -/
theorem prime3_descent' (q : ℕ) (n : ℤ) (hq : q.Prime) (hmod : q % 4 = 3)
    (hqn : (q : ℤ) ∣ n) (hs : sum2 n) :
    ((q : ℤ) * q ∣ n) ∧ sum2 (n / ((q : ℤ) * q)) := by
  obtain ⟨a, b, hn⟩ := hs
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := prime3_obstruction q a b hq hmod (hn ▸ hqn)
  have hn2 : n = ((q : ℤ) * q) * (a' * a' + b' * b') := by rw [hn, ha', hb']; ring
  have hqq : (q : ℤ) * q ≠ 0 := by
    have := hq.pos; positivity
  refine ⟨⟨_, hn2⟩, a', b', ?_⟩
  rw [hn2, Int.mul_ediv_cancel_left _ hqq]

/-- ORACLE: spectral-theory/SumTwoSquaresConverse.v : prime3_descent. -/
theorem prime3_descent (q : ℕ) (n : ℤ) (hq : q.Prime) (hmod : q % 4 = 3) (_hpos : 0 < n)
    (hqn : (q : ℤ) ∣ n) (hs : sum2 n) :
    ((q : ℤ) * q ∣ n) ∧ sum2 (n / ((q : ℤ) * q)) :=
  prime3_descent' q n hq hmod hqn hs

/-! ## 4. Sufficiency blocks -/

/-- ORACLE: spectral-theory/SumTwoSquaresConverse.v : sum2_0. -/
theorem sum2_0 : sum2 0 := ⟨0, 0, by ring⟩

/-- ORACLE: spectral-theory/SumTwoSquaresConverse.v : sum2_1. -/
theorem sum2_1 : sum2 1 := ⟨1, 0, by ring⟩

/-- ORACLE: spectral-theory/SumTwoSquaresConverse.v : sum2_2. -/
theorem sum2_2 : sum2 2 := ⟨1, 1, by ring⟩

/-- ORACLE: spectral-theory/SumTwoSquaresConverse.v : sum2_sq. -/
theorem sum2_sq (k : ℤ) : sum2 (k * k) := ⟨k, 0, by ring⟩

/-- ORACLE: spectral-theory/SumTwoSquaresConverse.v : sum2_prime1.
    Fermat, through wave 5's descent. -/
theorem sum2_prime1 (q : ℕ) (hq : q.Prime) (hmod : q % 4 = 1) : sum2 q :=
  FermatTwoSquares.fermat_two_squares q hq hmod

/-- ORACLE: spectral-theory/SumTwoSquaresConverse.v : two_squares_characterisation. -/
theorem two_squares_characterisation :
    (∀ (q : ℕ) (a b : ℤ), q.Prime → q % 4 = 3 →
        (q : ℤ) ∣ a * a + b * b → (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b)
    ∧ (∀ (q : ℕ) (n : ℤ), q.Prime → q % 4 = 3 → 0 < n → (q : ℤ) ∣ n → sum2 n →
        ((q : ℤ) * q ∣ n) ∧ sum2 (n / ((q : ℤ) * q)))
    ∧ sum2 2
    ∧ (∀ q : ℕ, q.Prime → q % 4 = 1 → sum2 q)
    ∧ (∀ k, sum2 (k * k))
    ∧ (∀ m n, sum2 m → sum2 n → sum2 (m * n)) :=
  ⟨prime3_obstruction, prime3_descent, sum2_2, sum2_prime1, sum2_sq, sum2_mul⟩

/-! ## Beyond Rocq: the valuation bookkeeping -/

/-- From the necessity engine alone: if `sum2 n`, `n ≠ 0` and `q ≡ 3 (mod 4)` is prime, then
`q` divides `n` to an even power. -/
theorem even_padicValInt_of_sum2 (q : ℕ) (hq : q.Prime) (hmod : q % 4 = 3) :
    ∀ n : ℤ, n ≠ 0 → sum2 n → Even (padicValInt q n) := by
  haveI := Fact.mk hq
  intro n
  induction h : n.natAbs using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    intro hn hs
    by_cases hqn : (q : ℤ) ∣ n
    · obtain ⟨hdvd, hs'⟩ := prime3_descent' q n hq hmod hqn hs
      obtain ⟨m, hm⟩ := hdvd
      have hqq : (q : ℤ) * q ≠ 0 := by have := hq.pos; positivity
      have hm0 : m ≠ 0 := by rintro rfl; exact hn (by simpa using hm)
      rw [hm, Int.mul_ediv_cancel_left _ hqq] at hs'
      have hlt : m.natAbs < k := by
        rw [← h, hm, Int.natAbs_mul]
        have : 1 < ((q : ℤ) * q).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]; nlinarith [hq.two_le]
        have := Int.natAbs_pos.2 hm0
        nlinarith
      have hev := ih _ hlt m rfl hm0 hs'
      rw [hm, padicValInt.mul hqq hm0,
        show ((q : ℤ) * q) = ((q * q : ℕ) : ℤ) by push_cast; rfl,
        padicValInt.of_nat, padicValNat.mul hq.ne_zero hq.ne_zero, padicValNat_self]
      convert even_two.add hev using 1
    · rw [padicValInt.eq_zero_of_not_dvd hqn]; exact ⟨0, rfl⟩

/-- The full characterisation over ℤ: `n = a² + b²` iff `n ≥ 0` and every prime
`q ≡ 3 (mod 4)` divides `n` to an even power. -/
theorem sum2_iff (n : ℤ) :
    sum2 n ↔ 0 ≤ n ∧
      ∀ q ∈ n.natAbs.primeFactors, q % 4 = 3 → Even (padicValNat q n.natAbs) := by
  constructor
  · intro hs
    have h0 : 0 ≤ n := by
      obtain ⟨a, b, rfl⟩ := hs; nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    refine ⟨h0, ?_⟩
    rw [← sum2_natCast_iff]
    rwa [Int.natCast_natAbs, abs_of_nonneg h0]
  · rintro ⟨h0, h⟩
    rw [← sum2_natCast_iff, Int.natCast_natAbs, abs_of_nonneg h0] at h
    exact h

end TDLean.Spectral.SumTwoSquaresConverse
