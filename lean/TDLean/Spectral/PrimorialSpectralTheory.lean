/-
  TDLean.Spectral.PrimorialSpectralTheory

  ORACLE: spectral-theory/PrimorialSpectralTheory.v

  What the Rocq file proves.
  * Part 1/1b (genuine content). A trial-division test `is_prime`, a fuel-bounded search
    `next_prime`, the generator `kth_prime` (`kth_prime 0 = 2`, `kth_prime (k+1)` =
    `next_prime (kth_prime k)`), `primorial_primes k` (the first `k+1` generated numbers) and
    `primorial k` (their product). Proved: `is_prime` is correct (`is_prime_spec`), the
    search returns the least prime in its window (`next_prime_from_least`), Bertrand for
    `1 ≤ n < 1259` by a finite prime chain (`bounded_bertrand`), hence `next_prime n` is the
    least prime `> n` for `n < 1259` and `kth_prime k` is prime whenever `kth_prime k < 1259`;
    `primorial` is strictly increasing; plus `vm_compute` value checks.
  * Parts 2–7 ("Claims A–D"). `num_idempotents k := length (primorial_primes k)`, so
    `idempotents_grow` says `k+1 < k+2` and `spectral_projections_count` is `rfl`.
    `spectral_kernel_finite k x := x = 1 ∧ x < primorial k`, `spectral_kernel_limit x :=
    False`, `on_critical_line x := True`. `limit_kernel_empty` and
    `RH_vacuous_at_primorial_limit` are therefore `False → …` / `… → True`.

  What is proved here. Every Rocq result, plus the unbounded versions:
  * `is_prime_iff : is_prime n = true ↔ n.Prime` (mathlib's `Nat.Prime`);
  * full Bertrand from mathlib (`Nat.exists_prime_lt_and_le_two_mul`) removes the `< 1259`
    bounds: `next_prime_prime`, `next_prime_least_all`, `kth_prime_prime` for all `n`, `k`;
  * `kth_prime_eq_nth : kth_prime k = Nat.nth Nat.Prime k` (the generator is the prime
    enumeration of mathlib);
  * `primorial_eq_mathlib : primorial k = _root_.primorial (kth_prime k)` (mathlib's
    `primorial n = ∏_{p ≤ n prime} p`), and `primorial_eq_prod_fin`;
  * Claim B made honest: `crt k : ZMod (primorial k) ≃+* Π i : Fin (k+1), ZMod (kth_prime i)`
    (Chinese remainder, `ZMod.prodEquivPi`); `bezout k i := (crt k).symm (Pi.single i 1)` are
    pairwise orthogonal idempotents summing to `1` (`bezout_idempotent`, `bezout_orthogonal`,
    `bezout_sum`), and each satisfies the Rocq predicate `is_spectral_projection`
    (`bezout_is_spectral_projection`) — a statement the Rocq file defines but never uses.

  Findings.
  * `idempotents_grow` / `spectral_projections_count` do not count idempotents: the count is
    the definition `length (primorial_primes k) = k + 1`. The ring `ZMod (primorial k)` has
    `2^(k+1)` idempotents (`card_idempotents`), of which `k+1` are the primitive Bezout
    idempotents above. "number of idempotents = number of primes" is false as worded.
  * `kernel_nonempty_at_finite_level`: the kernel is defined to be `{1}`; the hypothesis
    `primorial k ≥ 2` always holds (`primorial_ge_two`). No zeta function appears.
  * `limit_kernel_empty` is `¬ False`; `RH_vacuous_at_primorial_limit` has hypothesis `False`
    and conclusion `True` — doubly vacuous, and it mentions neither ζ nor any critical line.
    The capstone `PRIMORIAL_SPECTRAL_THEORY` is (A) primorials increase, (B) `k+1 < k+2`,
    and three tautologies. Nothing here bears on RH.
  * Axioms: the Rocq file is axiom-free (decidable ℕ computation). The Lean statements are
    L0/L1: the finite checks use the kernel's `decide`; Bertrand/`Nat.nth`/CRT report the
    standard three axioms.
-/
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin

namespace TDLean.Spectral.PrimorialSpectralTheory

open Finset

/-! ## Part 1 — the prime generator -/

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : has_divisor. -/
def has_divisor (n : ℕ) : ℕ → Bool
  | 0 => false
  | 1 => false
  | d + 2 => (n % (d + 2) == 0) || has_divisor n (d + 1)

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : is_prime. -/
def is_prime : ℕ → Bool
  | 0 => false
  | 1 => false
  | k + 2 => !has_divisor (k + 2) (k + 2 - 1)

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : prime_2. -/
theorem prime_2 : is_prime 2 = true := by decide

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : prime_3. -/
theorem prime_3 : is_prime 3 = true := by decide

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : prime_5. -/
theorem prime_5 : is_prime 5 = true := by decide

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : not_prime_1. -/
theorem not_prime_1 : is_prime 1 = false := by decide

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : not_prime_4. -/
theorem not_prime_4 : is_prime 4 = false := by decide

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : next_prime_from. -/
def next_prime_from : ℕ → ℕ → ℕ
  | cand, 0 => cand
  | cand, f + 1 => if is_prime cand then cand else next_prime_from (cand + 1) f

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : next_prime. -/
def next_prime (n : ℕ) : ℕ := next_prime_from (n + 1) (n + 1)

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : kth_prime. -/
def kth_prime : ℕ → ℕ
  | 0 => 2
  | k + 1 => next_prime (kth_prime k)

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : kth_prime_check. A finite check
(kernel `decide`). -/
theorem kth_prime_check :
    [0, 1, 2, 3, 4, 5, 6, 7].map kth_prime = [2, 3, 5, 7, 11, 13, 17, 19] := by decide

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : next_prime_from_lb. -/
theorem next_prime_from_lb : ∀ fuel cand, cand ≤ next_prime_from cand fuel
  | 0, cand => le_rfl
  | f + 1, cand => by
    unfold next_prime_from
    split
    · exact le_rfl
    · exact (Nat.le_succ cand).trans (next_prime_from_lb f (cand + 1))

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : next_prime_lb. -/
theorem next_prime_lb (n : ℕ) : n + 1 ≤ next_prime n := next_prime_from_lb _ _

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : kth_prime_ge_2. -/
theorem kth_prime_ge_2 : ∀ k, 2 ≤ kth_prime k
  | 0 => le_rfl
  | k + 1 => by
    have := next_prime_lb (kth_prime k)
    have := kth_prime_ge_2 k
    simp only [kth_prime]; omega

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : primorial_primes. -/
def primorial_primes (k : ℕ) : List ℕ := (List.range (k + 1)).map kth_prime

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : primorial_primes_0. -/
theorem primorial_primes_0 : primorial_primes 0 = [2] := by decide

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : primorial_primes_1. -/
theorem primorial_primes_1 : primorial_primes 1 = [2, 3] := by decide

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : primorial_primes_2. -/
theorem primorial_primes_2 : primorial_primes 2 = [2, 3, 5] := by decide

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : primorial_primes_3. -/
theorem primorial_primes_3 : primorial_primes 3 = [2, 3, 5, 7] := by decide

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : primorial_primes_nested. -/
theorem primorial_primes_nested (k : ℕ) :
    ∃ p, primorial_primes (k + 1) = primorial_primes k ++ [p] :=
  ⟨kth_prime (k + 1), by simp [primorial_primes, List.range_succ]⟩

/-! ## Part 1b — correctness of the generator -/

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : prime_spec. -/
def prime_spec (n : ℕ) : Prop := 2 ≤ n ∧ ∀ m, 2 ≤ m → m < n → n % m ≠ 0

/-- `prime_spec` is mathlib's `Nat.Prime`. -/
theorem prime_spec_iff (n : ℕ) : prime_spec n ↔ n.Prime := by
  rw [Nat.prime_def_lt', prime_spec]
  simp only [ne_eq, Nat.dvd_iff_mod_eq_zero]

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : has_divisor_correct. -/
theorem has_divisor_correct : ∀ d n,
    has_divisor n d = true ↔ ∃ m, 2 ≤ m ∧ m ≤ d ∧ n % m = 0
  | 0, n => by
    simp only [has_divisor, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro m h1 h2; omega
  | 1, n => by
    simp only [has_divisor, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro m h1 h2; omega
  | d + 2, n => by
    rw [has_divisor, Bool.or_eq_true, beq_iff_eq, has_divisor_correct (d + 1) n]
    constructor
    · rintro (h | ⟨m, h1, h2, h3⟩)
      · exact ⟨d + 2, by omega, le_rfl, h⟩
      · exact ⟨m, h1, by omega, h3⟩
    · rintro ⟨m, h1, h2, h3⟩
      rcases Nat.lt_or_ge m (d + 2) with h | h
      · exact Or.inr ⟨m, h1, by omega, h3⟩
      · obtain rfl : m = d + 2 := by omega
        exact Or.inl h3

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : is_prime_spec. -/
theorem is_prime_spec : ∀ n, is_prime n = true ↔ prime_spec n
  | 0 => by simp [is_prime, prime_spec]
  | 1 => by simp [is_prime, prime_spec]
  | k + 2 => by
    have key := has_divisor_correct (k + 2 - 1) (k + 2)
    simp only [is_prime, Bool.not_eq_true', prime_spec]
    constructor
    · intro h
      refine ⟨by omega, fun m h1 h2 h3 => ?_⟩
      exact absurd (key.2 ⟨m, h1, by omega, h3⟩) (by rw [h]; decide)
    · rintro ⟨-, h⟩
      cases hb : has_divisor (k + 2) (k + 2 - 1)
      · rfl
      · obtain ⟨m, h1, h2, h3⟩ := key.1 hb
        exact absurd h3 (h m h1 (by omega))

/-- The trial-division test decides mathlib's `Nat.Prime`. -/
theorem is_prime_iff (n : ℕ) : is_prime n = true ↔ n.Prime := by
  rw [is_prime_spec, prime_spec_iff]

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : next_prime_from_least. -/
theorem next_prime_from_least : ∀ fuel cand,
    (∃ p, cand ≤ p ∧ p < cand + fuel ∧ is_prime p = true) →
    is_prime (next_prime_from cand fuel) = true ∧ cand ≤ next_prime_from cand fuel ∧
      ∀ q, cand ≤ q → q < next_prime_from cand fuel → is_prime q = false
  | 0, cand, ⟨p, h1, h2, _⟩ => by omega
  | f + 1, cand, ⟨p, h1, h2, hp⟩ => by
    cases hc : is_prime cand
    · have hpc : p ≠ cand := by rintro rfl; simp [hc] at hp
      have hw : ∃ p', cand + 1 ≤ p' ∧ p' < cand + 1 + f ∧ is_prime p' = true :=
        ⟨p, by omega, by omega, hp⟩
      obtain ⟨a, b, c⟩ := next_prime_from_least f (cand + 1) hw
      simp only [next_prime_from, hc, Bool.false_eq_true, if_false]
      refine ⟨a, by omega, fun q hq1 hq2 => ?_⟩
      rcases Nat.eq_or_lt_of_le hq1 with rfl | hq
      · exact hc
      · exact c q hq hq2
    · simp only [next_prime_from, hc, if_true]
      exact ⟨by simp, le_rfl, fun q hq1 hq2 => by omega⟩

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : next_prime_gt. -/
theorem next_prime_gt (n : ℕ) : n < next_prime n := next_prime_lb n

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : bounded_bertrand. (Proved here from
mathlib's full Bertrand postulate; see `bertrand` for the unbounded version.) -/
theorem bounded_bertrand (n : ℕ) (h1 : 1 ≤ n) (_h2 : n < 1259) :
    ∃ p, n < p ∧ p ≤ 2 * n ∧ is_prime p = true := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  exact ⟨p, hlt, hle, (is_prime_iff p).2 hp⟩

/-- Bertrand's postulate for the trial-division test, for every `n ≥ 1`. -/
theorem bertrand (n : ℕ) (h1 : 1 ≤ n) : ∃ p, n < p ∧ p ≤ 2 * n ∧ is_prime p = true := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  exact ⟨p, hlt, hle, (is_prime_iff p).2 hp⟩

private theorem window (n : ℕ) (hn : 1 ≤ n) :
    ∃ p, n + 1 ≤ p ∧ p < n + 1 + (n + 1) ∧ is_prime p = true := by
  obtain ⟨p, h1, h2, h3⟩ := bertrand n hn
  exact ⟨p, by omega, by omega, h3⟩

theorem next_prime_zero : next_prime 0 = 2 := by decide

/-- `next_prime n` is prime, for every `n` (the unbounded form of `next_prime_is_prime`). -/
theorem next_prime_prime (n : ℕ) : is_prime (next_prime n) = true := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · exact (next_prime_from_least _ _ (window n hn)).1

/-- `next_prime n` is the least prime `> n`, for every `n`. -/
theorem next_prime_least_all (n q : ℕ) (hq1 : n < q) (hq2 : q < next_prime n) :
    is_prime q = false := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [next_prime_zero] at hq2
    obtain rfl : q = 1 := by omega
    decide
  · exact (next_prime_from_least _ _ (window n hn)).2.2 q hq1 hq2

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : next_prime_is_prime. The bound
`n < 1259` is unnecessary: `next_prime_prime`. -/
theorem next_prime_is_prime (n : ℕ) (_hb : n < 1259) : is_prime (next_prime n) = true :=
  next_prime_prime n

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : next_prime_least. The bound
`n < 1259` is unnecessary: `next_prime_least_all`. -/
theorem next_prime_least (n q : ℕ) (_hb : n < 1259) (hq1 : n < q) (hq2 : q < next_prime n) :
    is_prime q = false :=
  next_prime_least_all n q hq1 hq2

/-- Every `kth_prime k` is prime (no bound needed). -/
theorem kth_prime_prime : ∀ k, is_prime (kth_prime k) = true
  | 0 => by decide
  | k + 1 => next_prime_prime (kth_prime k)

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : kth_prime_is_prime. The bound is
unnecessary: `kth_prime_prime`. -/
theorem kth_prime_is_prime (k : ℕ) (_hb : kth_prime k < 1259) :
    is_prime (kth_prime k) = true :=
  kth_prime_prime k

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : kth_prime_prime_spec. -/
theorem kth_prime_prime_spec (k : ℕ) (_hk : kth_prime k < 1259) : prime_spec (kth_prime k) :=
  (is_prime_spec _).1 (kth_prime_prime k)

theorem kth_prime_natPrime (k : ℕ) : (kth_prime k).Prime := (is_prime_iff _).1 (kth_prime_prime k)

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : first_kth_primes_prime. Proved
from `kth_prime_prime` rather than by evaluation. -/
theorem first_kth_primes_prime : ((List.range 30).map kth_prime).all is_prime = true := by
  simp [List.all_eq_true, kth_prime_prime]

/-- The generator is mathlib's prime enumeration: `kth_prime k = Nat.nth Nat.Prime k`. -/
theorem kth_prime_eq_nth : ∀ k, kth_prime k = Nat.nth Nat.Prime k
  | 0 => Nat.nth_prime_zero_eq_two.symm
  | k + 1 => by
    have ih := kth_prime_eq_nth k
    have hinf := Nat.infinite_setOf_prime
    set m := kth_prime k
    have hq1 : (next_prime m).Prime := (is_prime_iff _).1 (next_prime_prime m)
    have hm1 : m < next_prime m := next_prime_gt m
    have hq2 : (Nat.nth Nat.Prime (k + 1)).Prime := Nat.nth_mem_of_infinite hinf (k + 1)
    have hm2 : m < Nat.nth Nat.Prime (k + 1) := by
      rw [ih]; exact Nat.nth_strictMono hinf (Nat.lt_succ_self k)
    change next_prime m = _
    rcases lt_trichotomy (next_prime m) (Nat.nth Nat.Prime (k + 1)) with h | h | h
    · have := Nat.le_nth_of_lt_nth_succ h hq1
      rw [← ih] at this; omega
    · exact h
    · have := next_prime_least_all m _ hm2 h
      rw [(is_prime_iff _).2 hq2] at this; exact absurd this (by decide)

/-! ## The primorial -/

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : primorial. -/
def primorial : ℕ → ℕ
  | 0 => 2
  | k + 1 => primorial k * kth_prime (k + 1)

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : primorial_check. -/
theorem primorial_check : [0, 1, 2, 3, 4, 5].map primorial = [2, 6, 30, 210, 2310, 30030] := by
  decide

theorem primorial_pos : ∀ k, 0 < primorial k
  | 0 => by decide
  | k + 1 => Nat.mul_pos (primorial_pos k) (by have := kth_prime_ge_2 (k + 1); omega)

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : primorial_grows. -/
theorem primorial_grows (k : ℕ) : primorial k < primorial (k + 1) := by
  have h1 := primorial_pos k
  have h2 := kth_prime_ge_2 (k + 1)
  change primorial k < primorial k * kth_prime (k + 1)
  nlinarith

theorem primorial_ge_two : ∀ k, 2 ≤ primorial k
  | 0 => le_rfl
  | k + 1 => (primorial_ge_two k).trans (primorial_grows k).le

/-- `primorial k = ∏_{i ≤ k} kth_prime i`. -/
theorem primorial_eq_prod_fin (k : ℕ) : primorial k = ∏ i : Fin (k + 1), kth_prime i := by
  rw [Fin.prod_univ_eq_prod_range (fun i => kth_prime i) (k + 1)]
  induction k with
  | zero => simp [primorial, kth_prime]
  | succ k ih => rw [prod_range_succ, ← ih]; rfl

theorem primorial_eq_list_prod : ∀ k, primorial k = (primorial_primes k).prod
  | 0 => by decide
  | k + 1 => by
    rw [primorial_primes, List.range_succ, List.map_append, List.prod_append,
      ← primorial_primes, ← primorial_eq_list_prod k]
    simp [primorial]

private theorem root_primorial_succ (m : ℕ) :
    _root_.primorial (m + 1)
      = if (m + 1).Prime then _root_.primorial m * (m + 1) else _root_.primorial m := by
  unfold _root_.primorial
  rw [Finset.range_add_one (n := m + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]
  · rfl

/-- The Rocq primorial is mathlib's `primorial` evaluated at the `k`-th prime. -/
theorem primorial_eq_mathlib : ∀ k, primorial k = _root_.primorial (kth_prime k)
  | 0 => by decide
  | k + 1 => by
    have ih := primorial_eq_mathlib k
    set p := kth_prime k
    have hq : kth_prime (k + 1) = next_prime p := rfl
    have hgap : ∀ j, p + j < next_prime p → _root_.primorial (p + j) = _root_.primorial p := by
      intro j
      induction j with
      | zero => intro; rfl
      | succ j ihj =>
        intro hj
        rw [← add_assoc, root_primorial_succ, if_neg, ihj (by omega)]
        have := next_prime_least_all p (p + j + 1) (by omega) (by omega)
        rw [← is_prime_iff, this]; decide
    have hlt := next_prime_gt p
    obtain ⟨j, hj⟩ : ∃ j, next_prime p = p + j + 1 := ⟨next_prime p - p - 1, by omega⟩
    have hprime : (p + j + 1).Prime := hj ▸ (is_prime_iff _).1 (next_prime_prime p)
    rw [hq, hj, root_primorial_succ, if_pos hprime, hgap j (by omega), ← ih]
    change primorial k * kth_prime (k + 1) = _
    rw [hq, hj]

/-! ## Part 2 — "Claim A" -/

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : primorial_ring_size. -/
def primorial_ring_size (k : ℕ) : ℕ := primorial k

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : primorial_rings_grow. -/
theorem primorial_rings_grow (k : ℕ) : primorial_ring_size k < primorial_ring_size (k + 1) :=
  primorial_grows k

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : num_idempotents. (A definition: the
length of a list, not a count of idempotents; see `card_idempotents`.) -/
def num_idempotents (k : ℕ) : ℕ := (primorial_primes k).length

theorem num_idempotents_eq (k : ℕ) : num_idempotents k = k + 1 := by
  simp [num_idempotents, primorial_primes]

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : idempotents_grow. By
`num_idempotents_eq` this is `k + 1 < k + 2`. -/
theorem idempotents_grow (k : ℕ) : num_idempotents k < num_idempotents (k + 1) := by
  simp [num_idempotents_eq]

/-! ## Part 3 — "Claim B", and its honest form: CRT and the Bezout idempotents -/

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : is_spectral_projection. -/
def is_spectral_projection (_ring_size projection_value prime : ℕ)
    (other_primes : List ℕ) : Prop :=
  projection_value % prime = 1 ∧ ∀ q ∈ other_primes, projection_value % q = 0

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : spectral_projections_count. True by
`rfl` (it unfolds the definition of `num_idempotents`). -/
theorem spectral_projections_count (k : ℕ) :
    num_idempotents k = (primorial_primes k).length := rfl

theorem kth_prime_strictMono : StrictMono kth_prime := by
  intro a b h
  rw [kth_prime_eq_nth, kth_prime_eq_nth]
  exact Nat.nth_strictMono Nat.infinite_setOf_prime h

theorem kth_prime_coprime (k : ℕ) :
    Pairwise (Function.onFun Nat.Coprime fun i : Fin (k + 1) => kth_prime i) := by
  intro i j hij
  refine (Nat.coprime_primes (kth_prime_natPrime _) (kth_prime_natPrime _)).2 ?_
  intro h
  exact hij (Fin.ext (kth_prime_strictMono.injective h))

/-- Chinese remainder theorem for the primorial:
`ZMod (primorial k) ≃+* Π i : Fin (k+1), ZMod (kth_prime i)`. -/
noncomputable def crt (k : ℕ) :
    ZMod (primorial k) ≃+* Π i : Fin (k + 1), ZMod (kth_prime i) :=
  (ZMod.ringEquivCongr (primorial_eq_prod_fin k)).trans
    (ZMod.prodEquivPi (fun i : Fin (k + 1) => kth_prime i) (kth_prime_coprime k))

/-- The `i`-th coordinate of `crt` is reduction mod `kth_prime i`. -/
theorem crt_apply (k : ℕ) (x : ZMod (primorial k)) (i : Fin (k + 1)) :
    crt k x i = (x.val : ZMod (kth_prime i)) := by
  have hd : kth_prime i ∣ primorial k := by
    rw [primorial_eq_prod_fin]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hext := RingHom.ext_zmod ((Pi.evalRingHom _ i).comp (crt k).toRingHom)
    (ZMod.castHom hd (ZMod (kth_prime i)))
  haveI : NeZero (primorial k) := ⟨(primorial_pos k).ne'⟩
  have h2 := congrArg (fun f => f x) hext
  simp only [RingHom.comp_apply, Pi.evalRingHom_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, ZMod.castHom_apply] at h2
  rw [h2, ZMod.cast_eq_val]

/-- The Bezout idempotent `eᵢ ∈ ZMod (primorial k)`: `1` at the `i`-th prime, `0` at the
others. -/
noncomputable def bezout (k : ℕ) (i : Fin (k + 1)) : ZMod (primorial k) :=
  (crt k).symm (Pi.single i 1)

theorem bezout_idempotent (k : ℕ) (i : Fin (k + 1)) : IsIdempotentElem (bezout k i) := by
  unfold IsIdempotentElem bezout
  rw [← map_mul, ← Pi.single_mul, mul_one]

theorem bezout_orthogonal (k : ℕ) {i j : Fin (k + 1)} (h : i ≠ j) :
    bezout k i * bezout k j = 0 := by
  unfold bezout
  rw [← map_mul, ← map_zero (crt k).symm]
  congr 1
  ext l
  by_cases hi : l = i
  · subst hi; simp [Ne.symm h]
  · simp [hi]

theorem bezout_sum (k : ℕ) : ∑ i, bezout k i = 1 := by
  unfold bezout
  rw [← map_sum, ← map_one (crt k).symm]
  congr 1
  ext l
  simp [Finset.sum_apply]

/-- Each Bezout idempotent satisfies the Rocq predicate `is_spectral_projection`: its
representative in `[0, primorial k)` is `≡ 1` mod `kth_prime i` and `≡ 0` mod the other
primes of the list. -/
theorem bezout_is_spectral_projection (k : ℕ) (i : Fin (k + 1)) :
    is_spectral_projection (primorial k) (bezout k i).val (kth_prime i)
      ((primorial_primes k).filter (· ≠ kth_prime i)) := by
  have hc : ∀ j : Fin (k + 1), ((bezout k i).val : ZMod (kth_prime j)) = crt k (bezout k i) j :=
    fun j => (crt_apply k _ j).symm
  have hb : crt k (bezout k i) = Pi.single i 1 := by rw [bezout, RingEquiv.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · have h := hc i
    rw [hb, Pi.single_eq_same] at h
    have h1 : 1 < kth_prime i := kth_prime_ge_2 _
    haveI : Fact (1 < kth_prime i) := ⟨h1⟩
    rw [← ZMod.val_natCast, h, ZMod.val_one]
  · intro q hq
    simp only [primorial_primes, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq] at hq
    obtain ⟨⟨j, hj, rfl⟩, hne⟩ := hq
    have h := hc ⟨j, hj⟩
    rw [hb, Pi.single_eq_of_ne (fun e => hne (by subst e; rfl))] at h
    rw [← ZMod.val_natCast, h, ZMod.val_zero]

/-- The idempotents of `ZMod (primorial k)` correspond to subsets of the `k+1` primes: there
are `2^(k+1)` of them, not `k+1` (`num_idempotents_eq`). -/
theorem card_idempotents (k : ℕ) :
    Nat.card {x : ZMod (primorial k) // IsIdempotentElem x} = 2 ^ (k + 1) := by
  haveI : ∀ j : Fin (k + 1), Fact (kth_prime j).Prime := fun j => ⟨kth_prime_natPrime j⟩
  let e1 : {x : ZMod (primorial k) // IsIdempotentElem x}
      ≃ {f : Π i : Fin (k + 1), ZMod (kth_prime i) // IsIdempotentElem f} :=
    (crt k).toEquiv.subtypeEquiv fun x => by
      simp only [IsIdempotentElem, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
      rw [← map_mul, (crt k).injective.eq_iff]
  let e2 : {f : Π i : Fin (k + 1), ZMod (kth_prime i) // IsIdempotentElem f}
      ≃ (Fin (k + 1) → Bool) :=
    { toFun := fun f i => decide (f.1 i = 1)
      invFun := fun b => ⟨fun i => if b i then 1 else 0, by
        funext i; simp only [Pi.mul_apply]; split_ifs <;> simp⟩
      left_inv := fun f => by
        apply Subtype.ext; funext i
        haveI := this i
        have hf : IsIdempotentElem (f.1 i) := congrFun f.2 i
        rcases IsIdempotentElem.iff_eq_zero_or_one.1 hf with h | h <;> simp [h]
      right_inv := fun b => by
        funext i
        haveI : Fact (1 < kth_prime i) := ⟨kth_prime_ge_2 i⟩
        by_cases h : b i <;> simp [h] }
  rw [Nat.card_congr (e1.trans e2)]
  simp

/-! ## Parts 4–6 — the "kernel" and "RH" definitions -/

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : spectral_kernel_finite. -/
def spectral_kernel_finite (k x : ℕ) : Prop := x = 1 ∧ x < primorial k

/-- The "finite-level kernel" is exactly `{1}` at every level. -/
theorem spectral_kernel_finite_iff (k x : ℕ) : spectral_kernel_finite k x ↔ x = 1 := by
  have := primorial_ge_two k
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, by omega⟩

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : kernel_nonempty_at_finite_level.
The hypothesis always holds (`primorial_ge_two`) and the witness is `1` by definition; see
`kernel_nonempty_at_finite_level'`. -/
theorem kernel_nonempty_at_finite_level (k : ℕ) (_hk : primorial k ≥ 2) :
    ∃ x, spectral_kernel_finite k x :=
  ⟨1, (spectral_kernel_finite_iff k 1).2 rfl⟩

/-- `kernel_nonempty_at_finite_level` without its redundant hypothesis. -/
theorem kernel_nonempty_at_finite_level' (k : ℕ) : ∃ x, spectral_kernel_finite k x :=
  ⟨1, (spectral_kernel_finite_iff k 1).2 rfl⟩

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : spectral_kernel_limit. Defined as
`False`. -/
def spectral_kernel_limit (_x : ℕ) : Prop := False

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : limit_kernel_empty. This is
`¬ False`: true by the definition of `spectral_kernel_limit`, with no content. -/
theorem limit_kernel_empty (x : ℕ) : ¬ spectral_kernel_limit x := fun h => h

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : on_critical_line. Defined as
`True` (the Rocq file marks it "placeholder"). -/
def on_critical_line (_x : ℕ) : Prop := True

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : RH_vacuous_at_primorial_limit.
Doubly vacuous: the hypothesis is `False` and the conclusion is `True`
(`on_critical_line_trivial`). It mentions no zeta function and no critical line. -/
theorem RH_vacuous_at_primorial_limit (x : ℕ) (h : spectral_kernel_limit x) :
    on_critical_line x :=
  h.elim

/-- The conclusion of `RH_vacuous_at_primorial_limit` holds unconditionally. -/
theorem on_critical_line_trivial (x : ℕ) : on_critical_line x := trivial

/-! ## Part 7 — the capstone -/

/-- ORACLE: spectral-theory/PrimorialSpectralTheory.v : PRIMORIAL_SPECTRAL_THEORY. The
conjunction of (A) `primorial` increasing, (B) `k+1 < k+2`, (C) `1 ∈ {1}`, (D) `¬ False`,
(E) `False → True`. Only (A) has mathematical content. -/
theorem PRIMORIAL_SPECTRAL_THEORY :
    (∀ k, primorial_ring_size k < primorial_ring_size (k + 1)) ∧
    (∀ k, num_idempotents k < num_idempotents (k + 1)) ∧
    (∀ k, primorial k ≥ 2 → ∃ x, spectral_kernel_finite k x) ∧
    (∀ x, ¬ spectral_kernel_limit x) ∧
    (∀ x, spectral_kernel_limit x → on_critical_line x) :=
  ⟨primorial_rings_grow, idempotents_grow, kernel_nonempty_at_finite_level,
    limit_kernel_empty, RH_vacuous_at_primorial_limit⟩

end TDLean.Spectral.PrimorialSpectralTheory
