/-
  TDLean.Spectral.PrimorialWaveSieve

  ORACLE: spectral-theory/PrimorialWaveSieve.v

  WHAT IS PROVED. The sieve of Eratosthenes, written with sines. With the "prime wave"
  `pw p n = sin(π n / p)` and the sieve wave `SWl ps n = Π_{p ∈ ps} pw p n`:
  * `pw_zero_iff`: `pw p n = 0 ↔ p ∣ n` (`p ≥ 1`), and `pw_nonzero_iff`;
  * `SWl_nil`, `SWl_cons`, `SWl_app`; `SWl_nonzero_iff`: `SWl ps n ≠ 0` iff no `p ∈ ps`
    divides `n` (all `p ≥ 1`);
  * the tower: `pp_snoc` (the list of the first `k+2` primes is the first `k+1` plus the next),
    `SW_base` (`SWl [2] = pw 2`), `SW_step` (each level multiplies in the next prime's wave);
  * `composite_has_sqrt_factor`: a composite `n > 1` has a prime factor `q` with `q² ≤ n`;
  * `primes_via_wave`: for `n > 1`, `n` is prime iff `pw p n ≠ 0` for every prime `p` with
    `p² ≤ n` (trial division up to `√n`);
  * master `primorial_wave_sieve`, and the four `Example`s (`pw2_node4`, `pw3_no_node4`,
    `sw6_survive5`, `sw6_node6`). All 16 Rocq results ported.

  MATHLIB / REPOSITORY IDENTIFICATIONS. Rocq `prime (Z.of_nat n)` is `Nat.Prime n`
  (`EuclidPrimes.zprime_natCast_iff`); the Rocq-literal forms (`…_Z`) are stated with
  `PrimeFactorizationN.ZPrime` as well. `pw_zero_iff` is `Real.sin_eq_zero_iff`.
  `SWl_nonzero_iff` on the primorial tower is coprimality to the primorial:
  `SWl (primorial_primes k) n ≠ 0 ↔ Nat.Coprime (primorial k) n` (`SW_nonzero_iff_coprime`),
  with `PrimorialSpectralTheory.primorial k = _root_.primorial (p_k)` (`primorial_eq_mathlib`).
  `primes_via_wave` is mathlib's `Nat.prime_def_minFac`/`Nat.minFac_sq_le_self` trial-division
  criterion read through `pw_zero_iff`.

  FINDINGS. All true as stated, none vacuous. Nothing here is a wave equation: the only
  property of `sin` used is its zero set `πℤ`; any function vanishing exactly on `πℤ` gives
  the same theorems. `primes_via_wave` is trial division, not a faster test. Rocq: the four
  classical-Reals axioms; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimorialSpectralTheory
import TDLean.Spectral.EuclidPrimes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace TDLean.Spectral.PrimorialWaveSieve

open Real TDLean.Spectral.PrimorialSpectralTheory
open TDLean.Spectral.PrimeFactorizationN (ZPrime)
open TDLean.Spectral.EuclidPrimes (zprime_natCast_iff)

/-- Rocq `pw p n = sin(π n / p)`, the prime-`p` wave. -/
noncomputable def pw (p n : ℕ) : ℝ := Real.sin (π * n / p)

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : pw_zero_iff. `pw p n = 0 ↔ p ∣ n`. -/
theorem pw_zero_iff (p n : ℕ) (hp : 1 ≤ p) : pw p n = 0 ↔ p ∣ n := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [pw, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : (n : ℝ) = k * p := by
      have := congrArg (· * (p : ℝ) / π) hk
      simp only at this
      field_simp at this
      linarith
    have h2 : (n : ℤ) = k * p := by exact_mod_cast h1
    exact Int.natCast_dvd_natCast.mp ⟨k, by rw [h2, mul_comm]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    push_cast; field_simp

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : pw_nonzero_iff. -/
theorem pw_nonzero_iff (p n : ℕ) (hp : 1 ≤ p) : pw p n ≠ 0 ↔ ¬ p ∣ n :=
  (pw_zero_iff p n hp).not

/-- Rocq `SWl ps n = Π_{p ∈ ps} pw p n`, the sieve wave. -/
noncomputable def SWl (ps : List ℕ) (n : ℕ) : ℝ := (ps.map fun p => pw p n).prod

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : SWl_nil. -/
theorem SWl_nil (n : ℕ) : SWl [] n = 1 := rfl

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : SWl_cons. -/
theorem SWl_cons (q : ℕ) (ps : List ℕ) (n : ℕ) : SWl (q :: ps) n = pw q n * SWl ps n := by
  simp [SWl]

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : SWl_app. -/
theorem SWl_app (ps qs : List ℕ) (n : ℕ) : SWl (ps ++ qs) n = SWl ps n * SWl qs n := by
  simp [SWl]

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : SWl_nonzero_iff.
    Survivors of the sieve wave: numbers no listed `p` divides. -/
theorem SWl_nonzero_iff (ps : List ℕ) (n : ℕ) (hall : ∀ p ∈ ps, 1 ≤ p) :
    SWl ps n ≠ 0 ↔ ∀ p ∈ ps, ¬ p ∣ n := by
  induction ps with
  | nil => simp [SWl_nil]
  | cons q ps ih =>
    have hq := hall q List.mem_cons_self
    rw [SWl_cons, mul_ne_zero_iff, pw_nonzero_iff q n hq,
      ih fun p hp => hall p (List.mem_cons_of_mem q hp), List.forall_mem_cons]

/-! ## The tower `2^∞ → 6^∞ → 30^∞ → …` -/

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : pp_snoc. -/
theorem pp_snoc (k : ℕ) :
    primorial_primes (k + 1) = primorial_primes k ++ [kth_prime (k + 1)] := by
  simp [primorial_primes, List.range_succ]

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : SW_base. -/
theorem SW_base (n : ℕ) : SWl (primorial_primes 0) n = pw 2 n := by
  rw [primorial_primes_0, SWl_cons, SWl_nil, mul_one]

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : SW_step. -/
theorem SW_step (k n : ℕ) :
    SWl (primorial_primes (k + 1)) n = SWl (primorial_primes k) n * pw (kth_prime (k + 1)) n := by
  rw [pp_snoc, SWl_app, SWl_cons, SWl_nil, mul_one]

/-- The survivors at level `k` are exactly the numbers coprime to the primorial `p_0 ⋯ p_k`. -/
theorem SW_nonzero_iff_coprime (k n : ℕ) :
    SWl (primorial_primes k) n ≠ 0 ↔ Nat.Coprime (PrimorialSpectralTheory.primorial k) n := by
  induction k with
  | zero =>
    rw [SW_base, pw_nonzero_iff 2 n (by norm_num), PrimorialSpectralTheory.primorial,
      Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  | succ k ih =>
    rw [SW_step, mul_ne_zero_iff, ih, PrimorialSpectralTheory.primorial, Nat.coprime_mul_iff_left,
      pw_nonzero_iff _ _ (by have := kth_prime_ge_2 (k + 1); omega),
      Nat.Prime.coprime_iff_not_dvd (kth_prime_natPrime (k + 1))]

/-- The same with mathlib's `primorial` of the `k`-th prime. -/
theorem SW_nonzero_iff_coprime_primorial (k n : ℕ) :
    SWl (primorial_primes k) n ≠ 0 ↔ Nat.Coprime (_root_.primorial (kth_prime k)) n := by
  rw [SW_nonzero_iff_coprime, primorial_eq_mathlib]

/-! ## Eratosthenes -/

/-- mathlib form of `composite_has_sqrt_factor` (`q = n.minFac`). -/
theorem composite_has_sqrt_factor_nat (n : ℕ) (hn : 1 < n) (hnp : ¬ n.Prime) :
    ∃ q, q.Prime ∧ q * q ≤ n ∧ q ∣ n :=
  ⟨n.minFac, Nat.minFac_prime (by omega),
    by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp, Nat.minFac_dvd n⟩

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : composite_has_sqrt_factor.
    (Rocq-literal: `prime (Z.of_nat ·)`.) -/
theorem composite_has_sqrt_factor (n : ℕ) (hn : 1 < n) (hnp : ¬ ZPrime (n : ℤ)) :
    ∃ q : ℕ, ZPrime (q : ℤ) ∧ q * q ≤ n ∧ q ∣ n := by
  rw [zprime_natCast_iff] at hnp
  obtain ⟨q, hq, h1, h2⟩ := composite_has_sqrt_factor_nat n hn hnp
  exact ⟨q, (zprime_natCast_iff q).mpr hq, h1, h2⟩

/-- mathlib form of `primes_via_wave`. -/
theorem primes_via_wave_nat (n : ℕ) (hn : 1 < n) :
    n.Prime ↔ ∀ p : ℕ, p.Prime → p * p ≤ n → pw p n ≠ 0 := by
  constructor
  · intro hprime p hp hpp
    rw [pw_nonzero_iff p n hp.one_lt.le]
    intro hpd
    have := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hpd
    subst this; nlinarith
  · intro hno
    by_contra hnp
    obtain ⟨q, hq, hqq, hqd⟩ := composite_has_sqrt_factor_nat n hn hnp
    exact hno q hq hqq ((pw_zero_iff q n hq.one_lt.le).mpr hqd)

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : primes_via_wave.
    `n > 1` is prime iff it is a node of no prime wave `pw p`, `p² ≤ n`. -/
theorem primes_via_wave (n : ℕ) (hn : 1 < n) :
    ZPrime (n : ℤ) ↔ ∀ p : ℕ, ZPrime (p : ℤ) → p * p ≤ n → pw p n ≠ 0 := by
  simp only [zprime_natCast_iff]; exact primes_via_wave_nat n hn

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : primorial_wave_sieve. -/
theorem primorial_wave_sieve :
    (∀ p n : ℕ, 1 ≤ p → (pw p n = 0 ↔ p ∣ n))
    ∧ (∀ (ps : List ℕ) (n : ℕ), (∀ p ∈ ps, 1 ≤ p) → (SWl ps n ≠ 0 ↔ ∀ p ∈ ps, ¬ p ∣ n))
    ∧ (∀ n, SWl (primorial_primes 0) n = pw 2 n)
    ∧ (∀ k n, SWl (primorial_primes (k + 1)) n
        = SWl (primorial_primes k) n * pw (kth_prime (k + 1)) n)
    ∧ (∀ n : ℕ, 1 < n →
        (ZPrime (n : ℤ) ↔ ∀ p : ℕ, ZPrime (p : ℤ) → p * p ≤ n → pw p n ≠ 0)) :=
  ⟨pw_zero_iff, SWl_nonzero_iff, SW_base, SW_step, primes_via_wave⟩

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : pw2_node4. -/
theorem pw2_node4 : pw 2 4 = 0 := (pw_zero_iff 2 4 (by norm_num)).mpr (by norm_num)

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : pw3_no_node4. -/
theorem pw3_no_node4 : pw 3 4 ≠ 0 := (pw_nonzero_iff 3 4 (by norm_num)).mpr (by norm_num)

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : sw6_survive5. -/
theorem sw6_survive5 : SWl [2, 3] 5 ≠ 0 :=
  (SWl_nonzero_iff [2, 3] 5 (by simp)).mpr (by simp)

/-- ORACLE: spectral-theory/PrimorialWaveSieve.v : sw6_node6. -/
theorem sw6_node6 : SWl [2, 3] 6 = 0 := by
  rw [SWl_cons, (pw_zero_iff 2 6 (by norm_num)).mpr (by norm_num), zero_mul]

end TDLean.Spectral.PrimorialWaveSieve
