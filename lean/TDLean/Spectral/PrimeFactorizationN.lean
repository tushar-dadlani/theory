/-
  TDLean.Spectral.PrimeFactorizationN

  ORACLE: spectral-theory/PrimeFactorizationN.v

  WHAT IS PROVED. For a list `ps` of integers and a list `ks` of exponents,
  `code ps ks = ∏ᵢ psᵢ ^ ksᵢ ∈ ℤ` (truncated to the shorter list). For `ps` duplicate-free
  positive primes (Rocq's `Znumtheory.prime` on `ℤ`, here `Prime p ∧ 0 < p`, as in
  `FreeDivMeet`) and `ks` of the same length, Rocq proves: `code` is an order embedding,
  `code ps as ∣ code ps bs ↔ Forall₂ (≤) as bs` (`code_order_iso_N`), and injective
  (`code_inj`); the core is `prime_pow_cancel` (`p^a X = p^b Y`, `X, Y` coprime to `p` ⇒
  `a = b ∧ X = Y`). All 11 Rocq results are ported.

  MATHLIB IDENTIFICATIONS (over `ℕ`, `codeN ps ks = ∏ᵢ psᵢ ^ ksᵢ`; `code_natCast`).
  * `Nat.factorization (codeN ps ks) = Σᵢ single psᵢ ksᵢ` for primes `ps`
    (`codeN_factorization`), and the exponent tuple is read back by `Nat.factorization`:
    `ps.map (codeN ps ks).factorization = ks` (`factorization_codeN`).
  * `Nat.primeFactorsList (codeN ps ks)` is a permutation of `ps₀^{k₀} ⋯` written out with
    multiplicity (`primeFactorsList_codeN`, from `Nat.primeFactorsList_unique`).
  * The half the Rocq trailer leaves open, EXISTENCE, is proved: every nonzero `n` whose prime
    divisors lie in `ps` is `codeN ps (ps.map n.factorization)` (`eq_codeN_factorization`,
    from `Nat.factorization_prod_pow_eq_self`). With `factorization_codeN` this makes `codeN ps`
    a bijection from length-`|ps|` exponent tuples onto the nonzero `ps`-smooth numbers.

  FINDINGS. All true as stated; nothing vacuous. The header's "first n primes" is any finite
  set of distinct primes. `coprime_code` does not need the length hypothesis (kept, unused).
  Rocq "Closed under the global context"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FreeDivMeetIso
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Factorization.Basic

namespace TDLean.Spectral.PrimeFactorizationN

open TDLean.Spectral.FreeDivMeet TDLean.Spectral.FreeDivMeetIso

/-- Rocq's `Znumtheory.prime p` on `ℤ`: a positive prime. -/
def ZPrime (p : ℤ) : Prop := Prime p ∧ 0 < p

/-- Rocq `code ps ks = ∏ psᵢ ^ ksᵢ` over the paired lists. -/
def code : List ℤ → List ℕ → ℤ
  | p :: ps, k :: ks => p ^ k * code ps ks
  | _, _ => 1

@[simp] theorem code_nil_left (ks : List ℕ) : code [] ks = 1 := by cases ks <;> rfl
@[simp] theorem code_nil_right (ps : List ℤ) : code ps [] = 1 := by cases ps <;> rfl
@[simp] theorem code_cons (p : ℤ) (ps : List ℤ) (k : ℕ) (ks : List ℕ) :
    code (p :: ps) (k :: ks) = p ^ k * code ps ks := rfl

theorem ZPrime.one_lt {p : ℤ} (h : ZPrime p) : 1 < p := by
  have := h.1.ne_one; have := h.2; omega

/-- ORACLE: spectral-theory/PrimeFactorizationN.v : distinct_primes_coprime. -/
theorem distinct_primes_coprime (p q : ℤ) (hp : ZPrime p) (hq : ZPrime q) (hpq : p ≠ q) :
    IsCoprime p q := pq_coprime p q hp.1 hp.2 hq.1 hq.2 hpq

/-- ORACLE: spectral-theory/PrimeFactorizationN.v : coprime_code. -/
theorem coprime_code (p : ℤ) (ps : List ℤ) (ks : List ℕ) (hp : ZPrime p)
    (hps : ∀ q ∈ ps, ZPrime q) (hnin : p ∉ ps) (_hlen : ps.length = ks.length) :
    IsCoprime p (code ps ks) := by
  clear _hlen
  induction ps generalizing ks with
  | nil => simp [isCoprime_one_right]
  | cons q ps ih =>
    cases ks with
    | nil => simp [isCoprime_one_right]
    | cons k ks =>
      rw [code_cons]
      refine IsCoprime.mul_right ?_ ?_
      · exact (distinct_primes_coprime p q hp (hps q (by simp))
          (fun h => hnin (by simp [h]))).pow_right
      · exact ih ks (fun r hr => hps r (by simp [hr])) (fun h => hnin (by simp [h]))

/-- ORACLE: spectral-theory/PrimeFactorizationN.v : rel_prime_ndvd. -/
theorem rel_prime_ndvd (p X : ℤ) (hp : 1 < p) (h : IsCoprime p X) : ¬ p ∣ X := by
  intro hd
  have hu : IsUnit p := h.isUnit_of_dvd' dvd_rfl hd
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega

/-- ORACLE: spectral-theory/PrimeFactorizationN.v : no_extra_p. -/
theorem no_extra_p (p X Y : ℤ) (a b : ℕ) (hp : 1 < p) (h : IsCoprime p X)
    (heq : p ^ a * X = p ^ b * Y) : b ≤ a := by
  by_contra hab
  obtain ⟨c, rfl⟩ : ∃ c, b = a + (c + 1) := ⟨b - a - 1, by omega⟩
  have hpa : p ^ a ≠ 0 := pow_ne_zero _ (by omega)
  rw [pow_add, mul_assoc] at heq
  have hX := mul_left_cancel₀ hpa heq
  exact rel_prime_ndvd p X hp h ⟨p ^ c * Y, by rw [hX, pow_succ]; ring⟩

/-- ORACLE: spectral-theory/PrimeFactorizationN.v : prime_pow_cancel. -/
theorem prime_pow_cancel (p X Y : ℤ) (a b : ℕ) (hp : 1 < p) (hX : IsCoprime p X)
    (hY : IsCoprime p Y) (heq : p ^ a * X = p ^ b * Y) : a = b ∧ X = Y := by
  have h1 := no_extra_p p X Y a b hp hX heq
  have h2 := no_extra_p p Y X b a hp hY heq.symm
  obtain rfl : a = b := le_antisymm h2 h1
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero _ (by omega)) heq⟩

/-- ORACLE: spectral-theory/PrimeFactorizationN.v : code_inj.
    Uniqueness of the exponent tuple. -/
theorem code_inj (ps : List ℤ) (as_ bs : List ℕ) (hps : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup)
    (hla : ps.length = as_.length) (hlb : ps.length = bs.length)
    (heq : code ps as_ = code ps bs) : as_ = bs := by
  induction ps generalizing as_ bs with
  | nil =>
    cases as_ <;> cases bs <;> simp_all
  | cons p ps ih =>
    obtain ⟨a, as', rfl⟩ : ∃ a as', as_ = a :: as' := by
      cases as_ with
      | nil => simp at hla
      | cons a as' => exact ⟨a, as', rfl⟩
    obtain ⟨b, bs', rfl⟩ : ∃ b bs', bs = b :: bs' := by
      cases bs with
      | nil => simp at hlb
      | cons b bs' => exact ⟨b, bs', rfl⟩
    simp only [List.length_cons, add_left_inj] at hla hlb
    rw [List.nodup_cons] at hnd
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, ZPrime q := fun q hq => hps q (by simp [hq])
    rw [code_cons, code_cons] at heq
    obtain ⟨rfl, ht⟩ := prime_pow_cancel p _ _ a b hp.one_lt
      (coprime_code p ps as' hp hps' hnd.1 hla) (coprime_code p ps bs' hp hps' hnd.1 hlb) heq
    rw [ih as' bs' hps' hnd.2 hla hlb ht]

/-- ORACLE: spectral-theory/PrimeFactorizationN.v : mul_dvd. -/
theorem mul_dvd (a b c d : ℤ) (h1 : a ∣ b) (h2 : c ∣ d) : a * c ∣ b * d := mul_dvd_mul h1 h2

/-- ORACLE: spectral-theory/PrimeFactorizationN.v : code_mono_N.
    Pointwise order ⇒ divisibility. -/
theorem code_mono_N (ps : List ℤ) (as_ bs : List ℕ) (_hlen : ps.length = as_.length)
    (h : List.Forall₂ (· ≤ ·) as_ bs) : code ps as_ ∣ code ps bs := by
  induction h generalizing ps with
  | nil => simp
  | cons hab _ ih =>
    cases ps with
    | nil => simp
    | cons p ps =>
      rw [code_cons, code_cons]
      exact mul_dvd _ _ _ _ (pow_dvd p _ _ hab) (ih ps (by simp_all))

/-- ORACLE: spectral-theory/PrimeFactorizationN.v : code_faithful_N.
    Divisibility ⇒ pointwise order (the substantive direction). -/
theorem code_faithful_N (ps : List ℤ) (as_ bs : List ℕ) (hps : ∀ p ∈ ps, ZPrime p)
    (hnd : ps.Nodup) (hla : ps.length = as_.length) (hlb : ps.length = bs.length)
    (hd : code ps as_ ∣ code ps bs) : List.Forall₂ (· ≤ ·) as_ bs := by
  induction ps generalizing as_ bs with
  | nil =>
    cases as_ <;> cases bs <;> simp_all
  | cons p ps ih =>
    obtain ⟨a, as', rfl⟩ : ∃ a as', as_ = a :: as' := by
      cases as_ with
      | nil => simp at hla
      | cons a as' => exact ⟨a, as', rfl⟩
    obtain ⟨b, bs', rfl⟩ : ∃ b bs', bs = b :: bs' := by
      cases bs with
      | nil => simp at hlb
      | cons b bs' => exact ⟨b, bs', rfl⟩
    simp only [List.length_cons, add_left_inj] at hla hlb
    rw [List.nodup_cons] at hnd
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, ZPrime q := fun q hq => hps q (by simp [hq])
    have hX := coprime_code p ps as' hp hps' hnd.1 hla
    have hY := coprime_code p ps bs' hp hps' hnd.1 hlb
    rw [code_cons, code_cons] at hd
    refine List.Forall₂.cons ?_ (ih as' bs' hps' hnd.2 hla hlb ?_)
    · apply pow_dvd_le p a b (by have := hp.one_lt; omega)
      have h1 : p ^ a ∣ p ^ b * code ps bs' := (dvd_mul_right _ _).trans hd
      exact (hY.pow_left (m := a)).dvd_of_dvd_mul_right h1
    · have h1 : code ps as' ∣ p ^ b * code ps bs' := (dvd_mul_left _ _).trans hd
      exact (hX.symm.pow_right (n := b)).dvd_of_dvd_mul_left h1

/-- ORACLE: spectral-theory/PrimeFactorizationN.v : code_order_iso_N. -/
theorem code_order_iso_N (ps : List ℤ) (as_ bs : List ℕ) (hps : ∀ p ∈ ps, ZPrime p)
    (hnd : ps.Nodup) (hla : ps.length = as_.length) (hlb : ps.length = bs.length) :
    code ps as_ ∣ code ps bs ↔ List.Forall₂ (· ≤ ·) as_ bs :=
  ⟨code_faithful_N ps as_ bs hps hnd hla hlb, code_mono_N ps as_ bs hla⟩

/-- ORACLE: spectral-theory/PrimeFactorizationN.v : unique_factorization_first_n_primes. -/
theorem unique_factorization_first_n_primes (ps : List ℤ) (as_ bs : List ℕ)
    (hps : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup) (hla : ps.length = as_.length)
    (hlb : ps.length = bs.length) :
    (code ps as_ ∣ code ps bs ↔ List.Forall₂ (· ≤ ·) as_ bs)
    ∧ (code ps as_ = code ps bs → as_ = bs) :=
  ⟨code_order_iso_N ps as_ bs hps hnd hla hlb, code_inj ps as_ bs hps hnd hla hlb⟩

/-! ## Over `ℕ`: `Nat.factorization` and `Nat.primeFactorsList` -/

/-- `code` over `ℕ`. -/
def codeN : List ℕ → List ℕ → ℕ
  | p :: ps, k :: ks => p ^ k * codeN ps ks
  | _, _ => 1

@[simp] theorem codeN_nil_left (ks : List ℕ) : codeN [] ks = 1 := by cases ks <;> rfl
@[simp] theorem codeN_cons (p : ℕ) (ps : List ℕ) (k : ℕ) (ks : List ℕ) :
    codeN (p :: ps) (k :: ks) = p ^ k * codeN ps ks := rfl

/-- `code` of natural primes is the cast of `codeN`. -/
theorem code_natCast (ps ks : List ℕ) : code (ps.map (↑)) ks = (codeN ps ks : ℤ) := by
  induction ps generalizing ks with
  | nil => simp
  | cons p ps ih => cases ks with
    | nil => rfl
    | cons k ks => simp [ih]

theorem codeN_ne_zero (ps ks : List ℕ) (hps : ∀ p ∈ ps, p.Prime) : codeN ps ks ≠ 0 := by
  induction ps generalizing ks with
  | nil => simp
  | cons p ps ih => cases ks with
    | nil => exact one_ne_zero
    | cons k ks =>
      rw [codeN_cons]
      exact mul_ne_zero (pow_ne_zero _ (hps p (by simp)).ne_zero)
        (ih ks fun q hq => hps q (by simp [hq]))

/-- `Nat.factorization (codeN ps ks) = Σᵢ single psᵢ ksᵢ`. -/
theorem codeN_factorization (ps ks : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    (codeN ps ks).factorization = ((ps.zip ks).map fun pk => Finsupp.single pk.1 pk.2).sum := by
  induction ps generalizing ks with
  | nil => simp
  | cons p ps ih => cases ks with
    | nil => simp [codeN]
    | cons k ks =>
      have hp := hps p (by simp)
      have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
      rw [codeN_cons, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (codeN_ne_zero ps ks hps'),
        hp.factorization_pow, ih ks hps']
      simp

theorem codeN_coprime (p : ℕ) (ps ks : List ℕ) (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime)
    (hnin : p ∉ ps) : Nat.Coprime p (codeN ps ks) := by
  induction ps generalizing ks with
  | nil => simp
  | cons q ps ih => cases ks with
    | nil => exact Nat.coprime_one_right p
    | cons k ks =>
      rw [codeN_cons]
      refine Nat.Coprime.mul_right ?_ (ih ks (fun r hr => hps r (by simp [hr]))
        (fun h => hnin (by simp [h])))
      exact ((Nat.coprime_primes hp (hps q (by simp))).mpr
        (fun h => hnin (by simp [h]))).pow_right k

/-- The exponent tuple is read back by `Nat.factorization` (explicit inverse of `codeN ps`). -/
theorem factorization_codeN (ps ks : List ℕ) (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hlen : ps.length = ks.length) : ps.map (codeN ps ks).factorization = ks := by
  induction ps generalizing ks with
  | nil => cases ks <;> simp_all
  | cons p ps ih =>
    obtain ⟨k, ks, rfl⟩ : ∃ k ks', ks = k :: ks' := by
      cases ks with
      | nil => simp at hlen
      | cons k ks' => exact ⟨k, ks', rfl⟩
    simp only [List.length_cons, add_left_inj] at hlen
    rw [List.nodup_cons] at hnd
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    have hR := codeN_ne_zero ps ks hps'
    have hf : (codeN (p :: ps) (k :: ks)).factorization =
        Finsupp.single p k + (codeN ps ks).factorization := by
      rw [codeN_cons, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hR, hp.factorization_pow]
    rw [List.map_cons, hf]
    congr 1
    · have : (codeN ps ks).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd
          ((Nat.Prime.coprime_iff_not_dvd hp).mp (codeN_coprime p ps ks hp hps' hnd.1))
      simp [this]
    · refine (List.map_congr_left fun q hq => ?_).trans (ih ks hps' hnd.2 hlen)
      have hqp : q ≠ p := fun h => hnd.1 (h ▸ hq)
      simp [Ne.symm hqp]

theorem codeN_map (ps : List ℕ) (f : ℕ → ℕ) :
    codeN ps (ps.map f) = (ps.map fun p => p ^ f p).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih]

/-- EXISTENCE (left open in Rocq): a nonzero number whose prime divisors lie in the
duplicate-free list `ps` is `codeN ps` of its exponents. -/
theorem eq_codeN_factorization (n : ℕ) (ps : List ℕ) (hn : n ≠ 0) (hnd : ps.Nodup)
    (hsub : ∀ p, p.Prime → p ∣ n → p ∈ ps) : n = codeN ps (ps.map n.factorization) := by
  rw [codeN_map, ← List.prod_toFinset _ hnd]
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn]
  refine Finsupp.prod_of_support_subset _ (fun p hp => ?_) _ (fun _ _ => pow_zero _)
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact List.mem_toFinset.mpr (hsub p hp.1 hp.2.1)

theorem prod_flatMap_replicate (ps ks : List ℕ) :
    ((ps.zip ks).flatMap fun pk => List.replicate pk.2 pk.1).prod = codeN ps ks := by
  induction ps generalizing ks with
  | nil => simp
  | cons p ps ih => cases ks with
    | nil => simp [codeN]
    | cons k ks => simp [List.prod_append, ih]

/-- `Nat.primeFactorsList (codeN ps ks)` is `ps` written out with multiplicities `ks`. -/
theorem primeFactorsList_codeN (ps ks : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    ((ps.zip ks).flatMap fun pk => List.replicate pk.2 pk.1).Perm
      (codeN ps ks).primeFactorsList := by
  refine Nat.primeFactorsList_unique (prod_flatMap_replicate ps ks) fun p hp => ?_
  obtain ⟨pk, hpk, hp⟩ := List.mem_flatMap.mp hp
  rw [List.eq_of_mem_replicate hp]
  exact hps _ (List.of_mem_zip hpk).1

end TDLean.Spectral.PrimeFactorizationN
