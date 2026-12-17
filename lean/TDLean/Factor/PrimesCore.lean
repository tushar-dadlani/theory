/-
  TDLean.Factor.PrimesCore -- **the enumeration of the primes, without Mathlib** (core layer).

  The Mathlib-free part of `TDLean.Factor.Primes`, under the same names. Primality is
  `TDLean.Factor.EuclidLoop.IsPrime` (`2 ≤ p` and every divisor is `1` or `p`):
  * `bfind`: the least witness of a Boolean predicate in a range (`bfind_spec`, `bfind_least`);
  * `primeB`, `primeB_spec`: a Boolean primality test equivalent to `IsPrime`;
  * `isPrime_dvd_mul`: Euclid's lemma;
  * `ldiv`, `ldiv_isPrime`: the least divisor `≥ 2` is prime;
  * `nextPrime`: the least prime above `n`, searched in `(n, n + 1 + n!]` (`EuclidLoop.fact`);
    `nthPrime`: `p₀ = 2`, `pᵢ₊₁ = nextPrime pᵢ`;
  * `nthPrime_isPrime`, `nthPrime_strictMono`, `nthPrime_injective`, `nthPrime_ge`, and
    exhaustion `nthPrime_surj_core : IsPrime p → ∃ i, nthPrime i = p`.

  `TDLean.Factor.Primes` imports this file and states the same facts over Mathlib's `Nat.Prime`.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Factor.EuclidLoop

namespace TDLean.Factor

open TDLean.Factor.EuclidLoop (IsPrime fact fact_pos dvd_fact)

/-! ## Bounded search -/

/-- The least `k ∈ [a, a + f]` with `P k`, or `a + f`. -/
def bfind (P : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => a
  | f + 1 => if P a then a else bfind P (a + 1) f

theorem bfind_ge (P : Nat → Bool) : ∀ (f a : Nat), a ≤ bfind P a f
  | 0, a => Nat.le_refl a
  | f + 1, a => by
    unfold bfind; split
    · exact Nat.le_refl a
    · exact Nat.le_trans (Nat.le_succ a) (bfind_ge P f (a + 1))

theorem bfind_least (P : Nat → Bool) : ∀ (f a k : Nat), a ≤ k → k < bfind P a f → P k = false
  | 0, a, k, h1, h2 => absurd h2 (by show ¬ k < a; omega)
  | f + 1, a, k, h1, h2 => by
    unfold bfind at h2; split at h2
    · omega
    · rename_i hPa
      by_cases hk : k = a
      · rw [hk]; exact Bool.eq_false_iff.mpr hPa
      · exact bfind_least P f (a + 1) k (by omega) h2

theorem bfind_spec (P : Nat → Bool) : ∀ (f a k : Nat), a ≤ k → k ≤ a + f → P k = true →
    P (bfind P a f) = true ∧ bfind P a f ≤ k
  | 0, a, k, h1, h2, hk => by
    have : k = a := by omega
    subst this; exact ⟨hk, Nat.le_refl _⟩
  | f + 1, a, k, h1, h2, hk => by
    unfold bfind; split
    · rename_i hPa; exact ⟨hPa, h1⟩
    · rename_i hPa
      have hka : k ≠ a := fun e => hPa (e ▸ hk)
      exact bfind_spec P f (a + 1) k (by omega) (by omega) hk

/-! ## Primality, choice-free -/

/-- `2 ≤ k` and no `m ∈ [2, k)` divides `k`. -/
def primeB (k : Nat) : Bool := decide (2 ≤ k) && (List.range k).all (fun m => decide (m < 2) || k % m != 0)

/-- `primeB` decides `IsPrime`. -/
theorem primeB_spec (k : Nat) : primeB k = true ↔ IsPrime k := by
  unfold primeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    have hle : d ≤ k := Nat.le_of_dvd (by omega) hd
    rcases Nat.lt_or_ge d k with hlt | hge
    · rcases h d hlt with h' | h'
      · have : d ≠ 0 := by rintro rfl; rw [Nat.zero_dvd] at hd; omega
        exact Or.inl (by omega)
      · exact absurd (Nat.mod_eq_zero_of_dvd hd) h'
    · exact Or.inr (by omega)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm => ?_⟩
    by_cases hm2 : m < 2
    · exact Or.inl hm2
    · refine Or.inr fun h0 => ?_
      rcases h m (Nat.dvd_of_mod_eq_zero h0) with e | e <;> omega

theorem isPrime_two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

/-- **Euclid's lemma**, choice-free. -/
theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · refine Or.inr ?_
    have hg : Nat.gcd p a = 1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left p a) with h1 | h1
      · exact h1
      · exact absurd (h1 ▸ Nat.gcd_dvd_right p a) ha
    exact Nat.Coprime.dvd_of_dvd_mul_left hg h

/-! ## The least divisor and a prime above `n` -/

/-- The least divisor `≥ 2` of `N` (for `N ≥ 2`). -/
def ldiv (N : Nat) : Nat := bfind (fun d => N % d == 0) 2 (N - 2)

theorem ldiv_spec {N : Nat} (hN : 2 ≤ N) : N % ldiv N = 0 ∧ 2 ≤ ldiv N ∧ ldiv N ≤ N := by
  have h := bfind_spec (fun d => N % d == 0) (N - 2) 2 N hN (by omega) (by show (N % N == 0) = true; rw [Nat.mod_self]; rfl)
  simp only [beq_iff_eq] at h
  exact ⟨h.1, bfind_ge _ _ _, h.2⟩

theorem ldiv_isPrime {N : Nat} (hN : 2 ≤ N) : IsPrime (ldiv N) := by
  obtain ⟨hd, h2, _⟩ := ldiv_spec hN
  refine ⟨h2, fun m hmd => ?_⟩
  have hpos : 0 < ldiv N := by omega
  have hle : m ≤ ldiv N := Nat.le_of_dvd hpos hmd
  rcases Nat.lt_or_ge m (ldiv N) with hm | hm
  · by_cases hm2 : 2 ≤ m
    · have hmN : N % m = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hmd (Nat.dvd_of_mod_eq_zero hd))
      have := bfind_least (fun d => N % d == 0) (N - 2) 2 m hm2 hm
      simp only [beq_eq_false_iff_ne, ne_eq] at this
      exact absurd hmN this
    · have : m ≠ 0 := by
        rintro rfl; rw [Nat.zero_dvd] at hmd; omega
      exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- **Euclid**: the least divisor of `n! + 1` is a prime above `n`. -/
theorem exists_isPrime_gt (n : Nat) : IsPrime (ldiv (fact n + 1)) ∧ n < ldiv (fact n + 1) ∧
    ldiv (fact n + 1) ≤ fact n + 1 := by
  have hN : 2 ≤ fact n + 1 := Nat.succ_le_succ (fact_pos n)
  have hp := ldiv_isPrime hN
  obtain ⟨hd, h2, hle⟩ := ldiv_spec hN
  refine ⟨hp, ?_, hle⟩
  refine Nat.lt_of_not_le fun hq => ?_
  have h1 : ldiv (fact n + 1) ∣ fact n := dvd_fact n _ (by omega) hq
  have h2' := (Nat.dvd_add_right h1).mp (Nat.dvd_of_mod_eq_zero hd)
  have := Nat.le_of_dvd (by decide) h2'
  omega

/-! ## The enumeration -/

/-- **The least prime above `n`**: searched in `(n, n + 1 + n!]`. -/
def nextPrime (n : Nat) : Nat := bfind primeB (n + 1) (fact n)

theorem nextPrime_isPrime (n : Nat) : IsPrime (nextPrime n) ∧ n < nextPrime n := by
  obtain ⟨hp, hgt, hle⟩ := exists_isPrime_gt n
  have h := bfind_spec primeB (fact n) (n + 1) _ hgt (by omega) ((primeB_spec _).mpr hp)
  exact ⟨(primeB_spec _).mp h.1, bfind_ge _ _ _⟩

/-- No prime lies strictly between `n` and `nextPrime n`. -/
theorem nextPrime_least_core {n q : Nat} (h1 : n < q) (h2 : q < nextPrime n) : ¬ IsPrime q := fun hq => by
  have := bfind_least primeB (fact n) (n + 1) q h1 h2
  rw [(primeB_spec q).mpr hq] at this
  exact Bool.noConfusion this

/-- **The `i`-th prime**: `p₀ = 2`, `pᵢ₊₁ = nextPrime pᵢ`. -/
def nthPrime : Nat → Nat
  | 0 => 2
  | i + 1 => nextPrime (nthPrime i)

theorem nthPrime_isPrime : ∀ i, IsPrime (nthPrime i)
  | 0 => (primeB_spec 2).mp rfl
  | i + 1 => (nextPrime_isPrime _).1

theorem nthPrime_lt_succ (i : Nat) : nthPrime i < nthPrime (i + 1) := (nextPrime_isPrime _).2

theorem nthPrime_strictMono {i j : Nat} (h : i < j) : nthPrime i < nthPrime j := by
  induction j with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · exact Nat.lt_trans (ih h') (nthPrime_lt_succ j)
    · rw [h']; exact nthPrime_lt_succ j

theorem nthPrime_injective {i j : Nat} (h : nthPrime i = nthPrime j) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd h (Nat.ne_of_lt (nthPrime_strictMono hij))
  · exact hij
  · exact absurd h.symm (Nat.ne_of_lt (nthPrime_strictMono hij))

theorem nthPrime_ge (i : Nat) : i + 2 ≤ nthPrime i := by
  induction i with
  | zero => exact Nat.le_refl 2
  | succ i ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (nthPrime_lt_succ i))

/-- **Exhaustion**: every prime is some `pᵢ`. -/
theorem nthPrime_surj_core {p : Nat} (hp : IsPrime p) : ∃ i, nthPrime i = p := by
  have key : ∀ k, (∃ i, nthPrime i = p) ∨ nthPrime k ≤ p := by
    intro k
    induction k with
    | zero => exact Or.inr hp.1
    | succ k ih =>
      rcases ih with h | h
      · exact Or.inl h
      · by_cases he : nthPrime k = p
        · exact Or.inl ⟨k, he⟩
        · refine Or.inr (Nat.le_of_not_lt fun hlt => ?_)
          exact nextPrime_least_core (n := nthPrime k) (Nat.lt_of_le_of_ne h he) hlt hp
  rcases key p with h | h
  · exact h
  · exact absurd h (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self p)
      (Nat.le_trans (Nat.le_succ _) (nthPrime_ge p))))

/-- The first primes, as a sanity check. -/
example : nthPrime 0 = 2 ∧ nthPrime 1 = 3 ∧ nthPrime 2 = 5 ∧ nthPrime 3 = 7 := by decide

end TDLean.Factor
