/-
  TDLean.Spectral.TwoSquaresFull

  ORACLE: spectral-theory/TwoSquaresFull.v

  WHAT IS PROVED. The Fermat–Euler characterisation: for `n > 0`,
  `sum2 n` (`n = a² + b²` over ℤ) iff `q3even n` — every prime `q ≡ 3 (mod 4)` divides `n` to
  an even power, where Rocq's `q3even` speaks of decompositions: `n = q^v · m` with `q ∤ m`
  forces `v` even. Rocq assembles it from the wave-7 blocks (`prime3_descent`, Fermat's
  `sum2_prime1`, `padic_val`) by two strong inductions; the helpers `sum2_pow`,
  `prime_ndvd_pow`, `distinct_prime_ndvd`, `pow_split2`, `even_prime_2`, `prime_mod4`,
  `even_shift2`, the halves `two_squares_nec`, `two_squares_suf`, the transfer
  `q3even_transfer` and the master `two_squares_iff`. All 11 Rocq results and the definition
  `q3even` ported.

  TRANSCRIPTION. Rocq `prime (Z.of_nat q)` is `Nat.Prime q` (`EuclidPrimes.zprime_natCast_iff`,
  as in `SumTwoSquaresConverse`); `Nat.Even` is `Even`; `Z.of_nat v` exponents are `ℕ`
  exponents.

  MATHLIB IDENTIFICATIONS.
  * `q3even_iff_padicValInt`: for `n ≠ 0`, `q3even n ↔ ∀ q prime, q ≡ 3 (4) → Even
    (padicValInt q n)` — Rocq's decomposition wording is exactly mathlib's valuation
    (the decomposition `n = q^v m`, `q ∤ m` has `v = padicValInt q n`: `padicValInt_of_decomp`).
  * `two_squares_iff` is then wave 7's `SumTwoSquaresConverse.sum2_iff`, i.e. mathlib's
    `Nat.eq_sq_add_sq_iff`; the two halves are read off the iff. `q3even_natCast_iff`:
    for `n : ℕ`, `n ≠ 0`, `q3even n ↔ ∃ x y : ℕ, n = x² + y²` directly from
    `Nat.eq_sq_add_sq_iff`.
  * `prime_mod4` is `Nat.Prime.eq_two_or_odd`; `even_prime_2` is
    `Nat.prime_dvd_prime_iff_eq`; `prime_ndvd_pow` is `Prime.dvd_of_dvd_pow`;
    `distinct_prime_ndvd` is `Nat.prime_dvd_prime_iff_eq`.

  FINDINGS. All true as stated; nothing vacuous. The hypothesis `0 < n` of `two_squares_iff`
  can be weakened to `0 ≤ n` (`q3even 0` holds vacuously and `sum2 0`):
  `two_squares_iff_of_nonneg`; it cannot be dropped — `q3even (−1)` holds but `−1` is not a
  sum of two squares (`q3even_neg_one_not_sum2`). Rocq closed under the global context; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SumTwoSquaresConverse
import TDLean.Spectral.PrimeFactorizationExists

namespace TDLean.Spectral.TwoSquaresFull

open TDLean.Spectral.SumTwoSquares (sum2 sum2_mul sum2_natCast_iff)
open TDLean.Spectral.SumTwoSquaresConverse (sum2_1 sum2_iff)

/-- ORACLE: spectral-theory/TwoSquaresFull.v : q3even.
Every prime `q ≡ 3 (mod 4)` divides `n` to an even power: any decomposition `n = q^v · m`
with `q ∤ m` has `v` even. -/
def q3even (n : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → q % 4 = 3 → ∀ (v : ℕ) (m : ℤ), n = (q : ℤ) ^ v * m → ¬ (q : ℤ) ∣ m →
    Even v

/-! ## §1 Small helpers -/

/-- ORACLE: spectral-theory/TwoSquaresFull.v : sum2_pow. -/
theorem sum2_pow (a : ℕ) (k : ℤ) (hk : sum2 k) : sum2 (k ^ a) := by
  induction a with
  | zero => rw [pow_zero]; exact sum2_1
  | succ a ih => rw [pow_succ]; exact sum2_mul _ _ ih hk

/-- ORACLE: spectral-theory/TwoSquaresFull.v : prime_ndvd_pow. -/
theorem prime_ndvd_pow (a q : ℕ) (b : ℤ) (hq : q.Prime) (hb : ¬ (q : ℤ) ∣ b) :
    ¬ (q : ℤ) ∣ b ^ a := fun h => hb ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h)

/-- ORACLE: spectral-theory/TwoSquaresFull.v : distinct_prime_ndvd. -/
theorem distinct_prime_ndvd (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    ¬ (q : ℤ) ∣ (r : ℤ) := by
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hq hr]; exact hne

/-- ORACLE: spectral-theory/TwoSquaresFull.v : pow_split2. -/
theorem pow_split2 (q v : ℕ) (hv : 2 ≤ v) :
    (q : ℤ) ^ v = ((q : ℤ) * q) * (q : ℤ) ^ (v - 2) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hv
  rw [Nat.add_sub_cancel_left, pow_add]; ring

/-- ORACLE: spectral-theory/TwoSquaresFull.v : even_prime_2. -/
theorem even_prime_2 (q : ℕ) (hq : q.Prime) (hd : 2 ∣ q) : q = 2 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 hd).symm

/-- ORACLE: spectral-theory/TwoSquaresFull.v : prime_mod4. -/
theorem prime_mod4 (q : ℕ) (hq : q.Prime) : q = 2 ∨ q % 4 = 1 ∨ q % 4 = 3 := by
  rcases hq.eq_two_or_odd with h | h
  · exact Or.inl h
  · right; omega

/-- ORACLE: spectral-theory/TwoSquaresFull.v : even_shift2. -/
theorem even_shift2 (v : ℕ) (hv : 2 ≤ v) (he : Even (v - 2)) : Even v := by
  obtain ⟨c, hc⟩ := he; exact ⟨c + 1, by omega⟩

/-! ## The bridge to `padicValInt` -/

/-- A decomposition `n = q^v · m`, `q ∤ m`, has `v = padicValInt q n`. -/
theorem padicValInt_of_decomp (q : ℕ) (hq : q.Prime) (v : ℕ) (n m : ℤ)
    (hdec : n = (q : ℤ) ^ v * m) (hqm : ¬ (q : ℤ) ∣ m) : padicValInt q n = v := by
  haveI := Fact.mk hq
  have hm0 : m ≠ 0 := by rintro rfl; exact hqm (dvd_zero _)
  have hqv : (q : ℤ) ^ v ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
  rw [hdec, padicValInt.mul hqv hm0, padicValInt.eq_zero_of_not_dvd hqm,
    show (q : ℤ) ^ v = ((q ^ v : ℕ) : ℤ) by push_cast; rfl, padicValInt.of_nat,
    padicValNat.prime_pow, add_zero]

/-- Rocq's `q3even` is the parity of mathlib's `padicValInt` at every prime `q ≡ 3 (4)`. -/
theorem q3even_iff_padicValInt (n : ℤ) (hn : n ≠ 0) :
    q3even n ↔ ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (padicValInt q n) := by
  constructor
  · intro H q hq hmod
    haveI := Fact.mk hq
    obtain ⟨m, hm⟩ := padicValInt_dvd (p := q) n
    refine H q hq hmod _ m hm fun hd => ?_
    obtain ⟨k, rfl⟩ := hd
    have h1 : (q : ℤ) ^ (padicValInt q n + 1) ∣ n :=
      Dvd.intro k (by rw [pow_succ, mul_assoc]; exact hm.symm)
    rcases (padicValInt_dvd_iff _ n).1 h1 with h | h
    · exact hn h
    · omega
  · intro H q hq hmod v m hdec hqm
    rw [← padicValInt_of_decomp q hq v n m hdec hqm]
    exact H q hq hmod

/-- The valuation condition in `SumTwoSquaresConverse.sum2_iff` (over `primeFactors`, with
`padicValNat` of `|n|`) is the one over all primes, with `padicValInt`. -/
theorem primeFactors_cond_iff (n : ℤ) (hn : n ≠ 0) :
    (∀ q ∈ n.natAbs.primeFactors, q % 4 = 3 → Even (padicValNat q n.natAbs)) ↔
      ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (padicValInt q n) := by
  constructor
  · intro H q hq hmod
    by_cases hmem : q ∈ n.natAbs.primeFactors
    · exact H q hmem hmod
    · rw [Nat.mem_primeFactors, not_and_or, not_and_or] at hmem
      rcases hmem with h | h | h
      · exact absurd hq h
      · rw [padicValInt, padicValNat.eq_zero_of_not_dvd h]; exact ⟨0, rfl⟩
      · exact absurd (Int.natAbs_eq_zero.1 (not_not.1 h)) hn
  · intro H q hmem hmod
    exact H q (Nat.prime_of_mem_primeFactors hmem) hmod

/-- `two_squares_iff` for every `n ≥ 0`. -/
theorem two_squares_iff_of_nonneg (n : ℤ) (hn : 0 ≤ n) : sum2 n ↔ q3even n := by
  rcases hn.lt_or_eq with hpos | rfl
  · rw [sum2_iff, q3even_iff_padicValInt n hpos.ne', ← primeFactors_cond_iff n hpos.ne']
    exact ⟨fun h => h.2, fun h => ⟨hn, h⟩⟩
  · refine ⟨fun _ q _ _ v m hdec hqm => ?_, fun _ => SumTwoSquaresConverse.sum2_0⟩
    have hq0 : (q : ℤ) ^ v ≠ 0 := pow_ne_zero _ (by omega)
    have : m = 0 := by
      rcases mul_eq_zero.1 hdec.symm with h | h
      · exact absurd h hq0
      · exact h
    exact absurd (this ▸ dvd_zero _) hqm

/-- The hypothesis `0 ≤ n` cannot be dropped: `q3even (−1)` but `−1` is not a sum of two
squares. -/
theorem q3even_neg_one_not_sum2 : q3even (-1) ∧ ¬ sum2 (-1) := by
  refine ⟨(q3even_iff_padicValInt (-1) (by norm_num)).2 fun q _ _ => ?_, ?_⟩
  · rw [padicValInt, show (-1 : ℤ).natAbs = 1 from rfl, padicValNat.one]; exact ⟨0, rfl⟩
  · rintro ⟨a, b, h⟩; nlinarith [mul_self_nonneg a, mul_self_nonneg b]

/-- For natural `n ≠ 0`, `q3even n` iff `n = x² + y²` in ℕ (mathlib's `Nat.eq_sq_add_sq_iff`). -/
theorem q3even_natCast_iff (n : ℕ) (hn : n ≠ 0) :
    q3even n ↔ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
  have h : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  rw [Nat.eq_sq_add_sq_iff, q3even_iff_padicValInt _ h, ← primeFactors_cond_iff _ h,
    Int.natAbs_natCast]

/-! ## §2–§5 The Rocq results -/

/-- ORACLE: spectral-theory/TwoSquaresFull.v : two_squares_iff.
For `n > 0`: `n = a² + b²` iff every prime `q ≡ 3 (mod 4)` divides `n` to an even power. -/
theorem two_squares_iff (n : ℤ) (hn : 0 < n) : sum2 n ↔ q3even n :=
  two_squares_iff_of_nonneg n hn.le

/-- ORACLE: spectral-theory/TwoSquaresFull.v : two_squares_nec. -/
theorem two_squares_nec (n : ℤ) (hn : 0 < n) (hs : sum2 n) : q3even n :=
  (two_squares_iff n hn).1 hs

/-- ORACLE: spectral-theory/TwoSquaresFull.v : two_squares_suf. -/
theorem two_squares_suf (n : ℤ) (hn : 0 < n) (h : q3even n) : sum2 n :=
  (two_squares_iff n hn).2 h

/-- ORACLE: spectral-theory/TwoSquaresFull.v : q3even_transfer.
Removing the full `q0`-part of `n` preserves `q3even`. -/
theorem q3even_transfer (q0 a : ℕ) (m' : ℤ) (hq0 : q0.Prime) (hnd : ¬ (q0 : ℤ) ∣ m')
    (h : q3even ((q0 : ℤ) ^ a * m')) : q3even m' := by
  intro q hq hmod v s hdec hqs
  by_cases hqq : q = q0
  · subst hqq
    have : v = 0 := by
      rcases v with _ | v
      · rfl
      · exact absurd ⟨(q : ℤ) ^ v * s, by rw [hdec, pow_succ]; ring⟩ hnd
    exact this ▸ ⟨0, rfl⟩
  · refine h q hq hmod v ((q0 : ℤ) ^ a * s) (by rw [hdec]; ring) fun hd => ?_
    rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hd with h1 | h1
    · exact prime_ndvd_pow a q q0 hq (distinct_prime_ndvd q q0 hq hq0 hqq) h1
    · exact hqs h1

end TDLean.Spectral.TwoSquaresFull
