/-
  TDLean.NumberTheory.TrialDivision -- the factorisers of `crypto/`: trial division is
  `Nat.minFac`, and four false Rocq statements.

  ORACLE: crypto/triadic_semiprime_factorizer.v, crypto/triadic_factorizer_classical.v,
          crypto/PrimeFactorizationTriadic.v, crypto/triadic_sqrt_factor.v

  WHAT THE ROCQ FILES PROVE. `smallest_divisor_from n d fuel` tries `d, d+1, …` while
  `d² ≤ n` and returns the first divisor, else `n`; `factor n = (sd n, n / sd n)`.
  `triadic_semiprime_factorizer.v` proves `factor_correct` (`fst · snd = n`) and bounds;
  `prime_smallest_divisor` (`sd p = p` for primes) is Admitted. `triadic_factorizer_classical.v`
  repeats the same function verbatim as `least_div_from` / `f` (a duplicate) and Admits
  `prime_lpd`, `f_projection`, `f_minimality`, `f_ordered`, `semiprime_i_phase`. No file proves
  that the output is prime, or that the factorisation is nontrivial, or any complexity bound.

  HERE. `smallest_divisor_eq_minFac`: for `n ≥ 1` the Rocq function IS `Nat.minFac`, so
  everything follows from mathlib: it is the least prime factor (`smallest_divisor_prime`),
  `prime_smallest_divisor` holds (Admitted in Rocq), and for composite `n` it is `≤ √n`.

  FALSE IN ROCQ (each refuted below by a named theorem):
  * `f_minimality` (`fst(f n)² ≤ n` for `n ≥ 4`) and `f_ordered` (`fst ≤ snd`): false at every
    prime `≥ 5`, e.g. `f 5 = (5, 1)`. True for composite `n` (`minimality_composite`).
  * `semiprime_i_phase` (`liouville n n = true` when both parts of `f n` are `≥ 2`): the
    hypothesis says "composite", not "semiprime"; false at `n = 8 = 2 · 4`. True for genuine
    semiprimes `pq` (`liouville_semiprime`), and in general `liouville n n = true ↔ Ω(n)` even.
  * `PrimeFactorizationTriadic.v : prime_gcd_trivial` (Admitted; assumes only `p ≥ 2`): false
    at `p = 6, k = 1` (`gcd(3, 6) = 3`). True for prime `p`, for any `a` (`prime_gcd_trivial`).
    The file's banner says "ZERO Admitted".
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.GCD

namespace TDLean.NumberTheory.TrialDivision

/-! ## Trial division is `Nat.minFac` -/

/-- ORACLE: triadic_semiprime_factorizer.v : smallest_divisor_from (with `divides d n =
  (n mod d =? 0)` inlined), verbatim. Identical to triadic_factorizer_classical.v :
  least_div_from. -/
def smallestDivisorFrom (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | f + 1 => if d * d ≤ n then (if n % d = 0 then d else smallestDivisorFrom n (d + 1) f) else n

/-- ORACLE: triadic_semiprime_factorizer.v : smallest_divisor (= triadic_factorizer_classical.v
  : least_prime_divisor), verbatim. -/
def smallestDivisor (n : ℕ) : ℕ := smallestDivisorFrom n 2 n

theorem le_minFac_of_no_small {n d : ℕ} (hn : 2 ≤ n) (hno : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) :
    d ≤ n.minFac := by
  by_contra h
  exact hno _ (Nat.minFac_prime (by omega)).two_le (by omega) (Nat.minFac_dvd n)

theorem minFac_eq_self_of_no_small {n d : ℕ} (hn : 2 ≤ n)
    (hno : ∀ k, 2 ≤ k → k < d → ¬ k ∣ n) (hdd : n < d * d) : n.minFac = n := by
  by_contra h
  have h1 := Nat.minFac_sq_le_self (by omega) (fun hp => h hp.minFac_eq)
  have h2 := le_minFac_of_no_small hn hno
  have : d * d ≤ n.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul h2 h2
  omega

/-- The loop invariant: no divisor below `d`, and enough fuel. -/
theorem smallestDivisorFrom_eq_minFac {n : ℕ} (hn : 2 ≤ n) :
    ∀ fuel d, 2 ≤ d → (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) → n + 2 ≤ fuel + d →
      smallestDivisorFrom n d fuel = n.minFac
  | 0, d, _, hno, hf => by
    rw [smallestDivisorFrom,
      minFac_eq_self_of_no_small hn hno (lt_of_lt_of_le (by omega) (Nat.le_mul_self d))]
  | f + 1, d, hd, hno, hf => by
    rw [smallestDivisorFrom]
    split_ifs with h1 h2
    · exact le_antisymm (le_minFac_of_no_small hn hno)
        (Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero h2))
    · refine smallestDivisorFrom_eq_minFac hn f (d + 1) (by omega) (fun k hk hkd hdiv => ?_)
        (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hkd with h | h
      · exact hno k hk h hdiv
      · subst h; exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
    · exact (minFac_eq_self_of_no_small hn hno (Nat.lt_of_not_le h1)).symm

/-- The Rocq trial division computes `Nat.minFac` (for `n ≥ 1`; at `n = 0` it returns `0`,
  `minFac 0 = 2`). -/
theorem smallest_divisor_eq_minFac {n : ℕ} (hn : 1 ≤ n) : smallestDivisor n = n.minFac := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [Nat.minFac_one]; decide
  · exact smallestDivisorFrom_eq_minFac h n 2 le_rfl (fun k hk hk2 => absurd hk2 (by omega))
      (by omega)

/-- It is the least prime factor. Not stated in Rocq. -/
theorem smallest_divisor_prime {n : ℕ} (hn : 2 ≤ n) : (smallestDivisor n).Prime := by
  rw [smallest_divisor_eq_minFac (by omega)]; exact Nat.minFac_prime (by omega)

/-- ORACLE: triadic_semiprime_factorizer.v : factor (= triadic_factorizer_classical.v : f),
  verbatim. -/
def factor (n : ℕ) : ℕ × ℕ := (smallestDivisor n, n / smallestDivisor n)

/-- ORACLE: triadic_semiprime_factorizer.v : factor_correct (= triadic_factorizer_classical.v
  : f_projection, Admitted there), verbatim. -/
theorem factor_correct (n : ℕ) (hn : 2 ≤ n) : (factor n).1 * (factor n).2 = n := by
  simp only [factor, smallest_divisor_eq_minFac (by omega : 1 ≤ n)]
  exact Nat.mul_div_cancel' (Nat.minFac_dvd n)

/-- ORACLE: triadic_semiprime_factorizer.v : nat_prime, verbatim. -/
def NatPrime (n : ℕ) : Prop := n ≥ 2 ∧ ∀ d, d ≥ 2 → d < n → ¬ ∃ k, n = d * k

theorem natPrime_iff (n : ℕ) : NatPrime n ↔ n.Prime := by
  rw [Nat.prime_def_lt']; rfl

/-- ORACLE: triadic_semiprime_factorizer.v : prime_smallest_divisor -- Admitted there.
  (Also triadic_factorizer_classical.v : prime_lpd, Admitted, with trial-division primality.) -/
theorem prime_smallest_divisor (p : ℕ) (hp : NatPrime p) : smallestDivisor p = p := by
  have hp' := (natPrime_iff p).1 hp
  rw [smallest_divisor_eq_minFac hp'.one_le, hp'.minFac_eq]

/-- ORACLE: triadic_factorizer_classical.v : f_minimality -- Admitted there, and false:
  `f 5 = (5, 1)`, `25 > 5`. -/
theorem f_minimality_false : ¬ ∀ n, n ≥ 4 → (factor n).1 * (factor n).1 ≤ n := fun h => by
  have := h 5 (by norm_num); revert this; decide

/-- ORACLE: triadic_factorizer_classical.v : f_ordered -- Admitted there, and false at `5`. -/
theorem f_ordered_false : ¬ ∀ n, n ≥ 4 → (factor n).1 ≤ (factor n).2 := fun h => by
  have := h 5 (by norm_num); revert this; decide

/-- ORACLE: triadic_factorizer_classical.v : f_minimality, f_ordered -- corrected: they hold
  for composite `n`. -/
theorem minimality_composite {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    (factor n).1 * (factor n).1 ≤ n ∧ (factor n).1 ≤ (factor n).2 := by
  simp only [factor, smallest_divisor_eq_minFac (by omega : 1 ≤ n)]
  have h := Nat.minFac_sq_le_self (by omega) hc
  rw [sq] at h
  exact ⟨h, (Nat.le_div_iff_mul_le (Nat.minFac_pos n)).2 h⟩

/-! ## The Liouville recursion -/

open ArithmeticFunction in
/-- ORACLE: triadic_factorizer_classical.v : liouville, verbatim (`true` is `+1`). -/
def liouville : ℕ → ℕ → Bool
  | _, 0 => true
  | n, f + 1 =>
    if n ≤ 1 then true
    else if smallestDivisor n = n then false
    else !(liouville (n / smallestDivisor n) f)

open ArithmeticFunction in
/-- With enough fuel the recursion computes Liouville's `λ(n) = (−1)^{Ω(n)}`. -/
theorem liouville_iff : ∀ fuel n, 1 ≤ n → n ≤ fuel →
    (liouville n fuel = true ↔ Even (cardFactors n))
  | 0, n, h1, h2 => by omega
  | f + 1, n, h1, h2 => by
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      simp [liouville]
    · have hsd := smallest_divisor_eq_minFac (by omega : 1 ≤ n)
      have hprime := Nat.minFac_prime (show n ≠ 1 by omega)
      simp only [liouville, if_neg (show ¬ n ≤ 1 by omega), hsd]
      split_ifs with hp
      · rw [← hp, cardFactors_apply_prime hprime]; simp
      · have hdvd := Nat.minFac_dvd n
        have hm : n / n.minFac < n := Nat.div_lt_self (by omega) hprime.one_lt
        have hm1 : 1 ≤ n / n.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hprime.pos
        have hn : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' hdvd).symm
        have hΩ : cardFactors n = cardFactors (n / n.minFac) + 1 := by
          conv_lhs => rw [hn]
          rw [cardFactors_mul hprime.ne_zero (by omega), cardFactors_apply_prime hprime, add_comm]
        rw [hΩ, Nat.even_add_one, Bool.not_eq_true', ← Bool.not_eq_true,
          liouville_iff f _ hm1 (by omega)]

open ArithmeticFunction in
/-- ORACLE: triadic_factorizer_classical.v : semiprime_i_phase, corrected: a genuine semiprime
  `pq` (two primes, not necessarily distinct) has `λ = +1`. -/
theorem liouville_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    liouville (p * q) (p * q) = true := by
  rw [liouville_iff _ _ (Nat.mul_pos hp.pos hq.pos) le_rfl,
    cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_apply_prime hp, cardFactors_apply_prime hq]
  decide

/-- ORACLE: triadic_factorizer_classical.v : semiprime_i_phase -- Admitted there, and false:
  `f 8 = (2, 4)` has both parts `≥ 2`, but `Ω(8) = 3` and `liouville 8 8 = false`. -/
theorem semiprime_i_phase_false :
    ¬ ∀ n, n ≥ 4 → (factor n).1 ≥ 2 → (factor n).2 ≥ 2 → liouville n n = true := fun h => by
  have := h 8 (by norm_num); revert this; decide

/-! ## `PrimeFactorizationTriadic.v`, `triadic_sqrt_factor.v` -/

/-- ORACLE: PrimeFactorizationTriadic.v : prime_gcd_trivial -- Admitted there, and false as
  stated (it assumes only `p ≥ 2`): `gcd(2¹ + 1, 6) = 3`. -/
theorem prime_gcd_trivial_false :
    ¬ ∀ p k : ℕ, p ≥ 2 → Nat.gcd (2 ^ k + 1) p = 1 ∨ Nat.gcd (2 ^ k + 1) p = p := fun h => by
  have := h 6 1 (by norm_num); norm_num at this

/-- ORACLE: PrimeFactorizationTriadic.v : prime_gcd_trivial, corrected: for prime `p` and
  any `a` (not only `2^k + 1`), `gcd(a, p) ∈ {1, p}`. -/
theorem prime_gcd_trivial {p : ℕ} (hp : p.Prime) (a : ℕ) :
    Nat.gcd a p = 1 ∨ Nat.gcd a p = p := by
  rcases Nat.coprime_or_dvd_of_prime hp a with h | h
  · exact Or.inl (Nat.Coprime.symm h)
  · exact Or.inr (Nat.gcd_eq_right h)

/-- ORACLE: crypto/triadic_sqrt_factor.v : prime_mod3, verbatim (primality by trial division). -/
theorem prime_mod3 (p : ℕ) (hp : p > 3) (hprime : ∀ d, 2 ≤ d → d < p → p % d ≠ 0) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have := hprime 3 (by norm_num) hp; omega

/-- ORACLE: triadic_sqrt_factor.v : prime_sq_mod3_is_1, verbatim. -/
theorem prime_sq_mod3_is_1 (p : ℕ) (h : p % 3 = 1 ∨ p % 3 = 2) : (p * p) % 3 = 1 := by
  rw [Nat.mul_mod]; rcases h with h | h <;> rw [h]

end TDLean.NumberTheory.TrialDivision
