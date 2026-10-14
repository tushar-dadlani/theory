/-
  TDLean.Spectral.OrderPrimeMod

  ORACLE: spectral-theory/OrderPrimeMod.v

  WHAT IS PROVED. The order lemma: if a prime `q` divides `a^n − 1` but no `a^d − 1` for a
  proper divisor `d` of `n` (and `q ∤ a`, `n ≥ 1`), then the order of `a` mod `q` is exactly
  `n`, hence `n ∣ q − 1` (`order_prime_mod`). Two helper lemmas: for `q ≥ 2`, `x ≥ 1`,
  `q ∣ x − 1 ↔ x mod q = 1` (`dvd_pred_iff`); `pw q (a mod q) k = a^k mod q` (`pw_a_pow`).
  All 3 Rocq results are ported.

  TRANSCRIPTION. Rocq `prime (Z.of_nat q)` is `q.Prime` (`EuclidPrimes.zprime_natCast_iff`);
  `Nat.divide` is `∣`; `-` is truncated subtraction on `ℕ` in both; `pw`, `ord` are wave 3's
  `ZmodOrder.pw`, `ZmodOrder.ord`.

  MATHLIB IDENTIFICATIONS.
  * `q ∣ a^n − 1 ↔ (a : ZMod q)^n = 1` for `q ∤ a` (`dvd_pow_sub_one_iff`).
  * The order the Rocq proof computes, `ord q (a mod q)`, is `orderOf (a : ZMod q)`
    (`ord_mod_eq_orderOf`, via `ZmodOrder.ord_eq_orderOf`), and the lemma's middle step is
    `orderOf (a : ZMod q) = n` (`orderOf_eq_of_primitive`, stated for any monoid as
    `orderOf_eq_of_pow`). The conclusion `n ∣ q − 1` is then mathlib's
    `ZMod.orderOf_dvd_card_sub_one`, and is equivalent to `q ≡ 1 (mod n)`
    (`order_prime_mod_modEq`: `q ≡ 1 [MOD n]`), the form the header names.

  FINDINGS. True as stated; nothing vacuous. The hypothesis `1 ≤ n` is needed only to rule
  out `n = 0` (where `0 ∣ q − 1` fails); the hypothesis `q ∤ a` is implied by `q ∣ a^n − 1`
  when `a ≥ 1` and `n ≥ 1` (`not_dvd_of_dvd_pow_sub_one`), and at `a = 0` the hypotheses
  force `n = 1`; so the theorem holds without it (`order_prime_mod'`). The header calls this "the
  arithmetic core of infinitely many primes ≡ 1 (mod n)"; that theorem (which needs
  cyclotomic polynomials and a prime factor of `Φₙ(a)` not dividing `n`) is not in the file.
  Rocq "axiom-free"; Lean `[propext, Classical.choice, Quot.sound]` or fewer.
-/
import TDLean.Spectral.ZmodOrder
import TDLean.Spectral.ZmodPStar
import TDLean.Spectral.LegendreSymbol

namespace TDLean.Spectral.OrderPrimeMod

open TDLean.Spectral.ZmodOrder TDLean.Spectral.ZmodPStar

/-- ORACLE: spectral-theory/OrderPrimeMod.v : dvd_pred_iff.
For `q ≥ 2` and `x ≥ 1`: `q ∣ x − 1 ↔ x mod q = 1`. -/
theorem dvd_pred_iff (q x : ℕ) (hq : 2 ≤ q) (hx : 1 ≤ x) : q ∣ x - 1 ↔ x % q = 1 := by
  constructor
  · rintro ⟨c, hc⟩
    rw [show x = 1 + q * c by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · intro hm
    exact ⟨x / q, by have := Nat.div_add_mod x q; rw [hm] at this; omega⟩

/-- ORACLE: spectral-theory/OrderPrimeMod.v : pw_a_pow.
The residue power is base-invariant: `pw q (a mod q) k = a^k mod q`. -/
theorem pw_a_pow (q a k : ℕ) : pw q (a % q) k = a ^ k % q := by
  unfold pw; exact (Nat.pow_mod a k q).symm

/-- `q ∣ a^n − 1 ↔ (a : ZMod q)^n = 1` (any `a` with `a^n ≥ 1`, e.g. `a ≥ 1`). -/
theorem dvd_pow_sub_one_iff (q a n : ℕ) (ha : 1 ≤ a ^ n) :
    q ∣ a ^ n - 1 ↔ (a : ZMod q) ^ n = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ha, Nat.cast_pow, Nat.cast_one,
    sub_eq_zero]

/-- In any monoid: if `x^n = 1` (`n ≥ 1`) and `x^d ≠ 1` for every proper divisor `d` of `n`,
then `orderOf x = n`. -/
theorem orderOf_eq_of_pow {M : Type*} [Monoid M] (x : M) (n : ℕ) (hn : 1 ≤ n)
    (hpow : x ^ n = 1) (hprim : ∀ d, d ∣ n → d < n → x ^ d ≠ 1) : orderOf x = n := by
  have hdvd : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hpow
  by_contra hne
  have hle : orderOf x ≤ n := Nat.le_of_dvd (by omega) hdvd
  exact hprim _ hdvd (by omega) (pow_orderOf_eq_one x)

private theorem one_le_pow_of_not_dvd {q a : ℕ} (hnd : ¬ q ∣ a) (k : ℕ) : 1 ≤ a ^ k := by
  have : a ≠ 0 := by rintro rfl; exact hnd (dvd_zero q)
  exact Nat.one_le_pow _ _ (by omega)

/-- The middle step of `order_prime_mod` in mathlib's language: `orderOf (a : ZMod q) = n`. -/
theorem orderOf_eq_of_primitive (q a n : ℕ) (hnd : ¬ q ∣ a) (hn : 1 ≤ n)
    (hdvd : q ∣ a ^ n - 1) (hprim : ∀ d, d ∣ n → d < n → ¬ q ∣ a ^ d - 1) :
    orderOf (a : ZMod q) = n := by
  refine orderOf_eq_of_pow _ n hn ((dvd_pow_sub_one_iff q a n
    (one_le_pow_of_not_dvd hnd n)).mp hdvd) fun d hd hlt h => hprim d hd hlt ?_
  exact (dvd_pow_sub_one_iff q a d (one_le_pow_of_not_dvd hnd d)).mpr h

/-- The order computed in the Rocq proof, `ord q (a mod q)`, is `orderOf (a : ZMod q)`. -/
theorem ord_mod_eq_orderOf (q a : ℕ) (hq : q.Prime) (hnd : ¬ q ∣ a) :
    ord q (a % q) = orderOf (a : ZMod q) := by
  have hq2 := hq.two_le
  have hlt := Nat.mod_lt a (show 0 < q by omega)
  have hne : a % q ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  rw [ord_eq_orderOf q _ hq ⟨by omega, by omega⟩, ZMod.natCast_mod]

/-- ORACLE: spectral-theory/OrderPrimeMod.v : order_prime_mod.
If a prime `q` divides `a^n − 1` but no `a^d − 1` for a proper divisor `d` of `n`, then
`n ∣ q − 1`. (Proof as in Rocq: the order of `a` mod `q` is exactly `n`; then mathlib's
`ZMod.orderOf_dvd_card_sub_one`.) -/
theorem order_prime_mod (q a n : ℕ) (hq : q.Prime) (hnd : ¬ q ∣ a) (hn : 1 ≤ n)
    (hdvd : q ∣ a ^ n - 1) (hprim : ∀ d, d ∣ n → d < n → ¬ q ∣ a ^ d - 1) : n ∣ q - 1 := by
  haveI := Fact.mk hq
  rw [← orderOf_eq_of_primitive q a n hnd hn hdvd hprim]
  exact ZMod.orderOf_dvd_card_sub_one (natCast_ne_zero hnd)

/-- The same through the Rocq search-based order: `ord q (a mod q) = n`. -/
theorem ord_eq_of_primitive (q a n : ℕ) (hq : q.Prime) (hnd : ¬ q ∣ a) (hn : 1 ≤ n)
    (hdvd : q ∣ a ^ n - 1) (hprim : ∀ d, d ∣ n → d < n → ¬ q ∣ a ^ d - 1) :
    ord q (a % q) = n := by
  rw [ord_mod_eq_orderOf q a hq hnd, orderOf_eq_of_primitive q a n hnd hn hdvd hprim]

/-- The header's form of the conclusion: `q ≡ 1 (mod n)`. -/
theorem order_prime_mod_modEq (q a n : ℕ) (hq : q.Prime) (hnd : ¬ q ∣ a) (hn : 1 ≤ n)
    (hdvd : q ∣ a ^ n - 1) (hprim : ∀ d, d ∣ n → d < n → ¬ q ∣ a ^ d - 1) :
    q ≡ 1 [MOD n] := by
  have h := order_prime_mod q a n hq hnd hn hdvd hprim
  have hq1 := hq.one_le
  exact (Nat.modEq_iff_dvd' hq1).mpr h |>.symm

/-- The hypothesis `q ∤ a` only excludes `a = 0`: for `a ≥ 1`, `q ∣ a^n − 1` with `n ≥ 1`
already forces `q ∤ a`. (At `a = 0`, truncated `0^n − 1 = 0` is divisible by every `q`.) -/
theorem not_dvd_of_dvd_pow_sub_one (q a n : ℕ) (hq : q.Prime) (ha1 : 1 ≤ a) (hn : 1 ≤ n)
    (hdvd : q ∣ a ^ n - 1) : ¬ q ∣ a := by
  intro ha
  have h0 : q ∣ a ^ n := dvd_pow ha (by omega)
  have hpos : 1 ≤ a ^ n := Nat.one_le_pow _ _ (by omega)
  have : q ∣ a ^ n - (a ^ n - 1) := Nat.dvd_sub h0 hdvd
  rw [show a ^ n - (a ^ n - 1) = 1 by omega] at this
  exact hq.one_lt.ne' (Nat.dvd_one.mp this)

/-- `order_prime_mod` without the hypothesis `q ∤ a`, which is redundant: for `a ≥ 1` it
follows from `q ∣ a^n − 1`; for `a = 0` the hypotheses force `n = 1` (`d = 1` would be a proper
divisor with `q ∣ 0^1 − 1 = 0`), and `1 ∣ q − 1`. -/
theorem order_prime_mod' (q a n : ℕ) (hq : q.Prime) (hn : 1 ≤ n)
    (hdvd : q ∣ a ^ n - 1) (hprim : ∀ d, d ∣ n → d < n → ¬ q ∣ a ^ d - 1) : n ∣ q - 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hn1 : n = 1 := by
      by_contra hne
      exact hprim 1 (one_dvd n) (by omega) (by simp)
    rw [hn1]; exact one_dvd _
  · exact order_prime_mod q a n hq (not_dvd_of_dvd_pow_sub_one q a n hq ha hn hdvd) hn hdvd hprim

end TDLean.Spectral.OrderPrimeMod
