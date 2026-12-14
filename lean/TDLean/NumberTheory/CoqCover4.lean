/-
  TDLean.NumberTheory.CoqCover4 -- coverage of unnamed results in `crypto/`.

  Phase-2 accounting (agNS). Each theorem restates one or more unnamed Coq
  results from `crypto/` in Lean objects and proves it from mathlib / earlier
  TDLean work; the Coq names it discharges are listed in an `ORACLE:` line.

  Headline: `crypto/` contains no cryptography (confirmed, LEDGER §3.5). The
  genuine mathematics here is elementary number theory: trial division
  (= `Nat.minFac`), square/divisibility identities, integer square roots, a
  mod-3/2 residue classification, and a tiny 3-element "triadic phase" monoid
  ({F,I,N} with N·N = I). The "factorizer"/"SHA-256 break"/"phantom" theorems
  are phase-tag manipulations with no cryptographic content (see the write-up).
-/
import TDLean.NumberTheory.TrialDivision
import TDLean.Core.NatLogSqrt

namespace TDLean.NumberTheory.CoqCover4

/-! ### Trial division = `Nat.minFac` (semiprime factorizer & classical factorizer) -/

/-- `d ∣ n` stated as `n % d = 0 ↔ d * (n / d) = n`.
    ORACLE: crypto/triadic_semiprime_factorizer.v : divides_correct -/
theorem divides_iff (d n : ℕ) (hd : 0 < d) : n % d = 0 ↔ d * (n / d) = n := by
  constructor
  · intro h; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
  · intro h; exact Nat.mod_eq_zero_of_dvd ⟨n / d, h.symm⟩

/-- The smallest divisor `≥ 2` of `n ≥ 2` divides `n` (it is `Nat.minFac`).
    ORACLE: crypto/triadic_semiprime_factorizer.v : sdf_divides smallest_divisor_divides factor_p_divides
    ORACLE: crypto/triadic_factorizer_classical.v : f_projection -/
theorem minFac_mul_div (n : ℕ) (h : 2 ≤ n) :
    Nat.minFac n * (n / Nat.minFac n) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)

/-- `n % minFac n = 0`.
    ORACLE: crypto/triadic_semiprime_factorizer.v : factor_p_divides -/
theorem minFac_mod (n : ℕ) : n % Nat.minFac n = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)

/-- `minFac n > 0`.
    ORACLE: crypto/triadic_semiprime_factorizer.v : smallest_divisor_pos -/
theorem minFac_pos (n : ℕ) : 0 < Nat.minFac n := Nat.minFac_pos n

/-- `minFac n ≥ 2` for `n ≥ 2`.
    ORACLE: crypto/triadic_semiprime_factorizer.v : sdf_ge2 smallest_divisor_ge2 factor_p_ge2 -/
theorem minFac_ge_two (n : ℕ) (h : 2 ≤ n) : 2 ≤ Nat.minFac n := by
  have hn1 : n ≠ 1 := Nat.ne_of_gt h
  exact (Nat.minFac_prime hn1).two_le

/-- `minFac n ≤ n` for `n ≥ 2`.
    ORACLE: crypto/triadic_semiprime_factorizer.v : sdf_le_n -/
theorem minFac_le (n : ℕ) (h : 2 ≤ n) : Nat.minFac n ≤ n := Nat.minFac_le (by omega)

/-- Every `n ≥ 2` factors as `p * q` with `p ≥ 2`, `q ≥ 1` (trial division terminates).
    ORACLE: crypto/triadic_semiprime_factorizer.v : factorizer_terminates factor_q_ge1 -/
theorem factor_exists (n : ℕ) (h : 2 ≤ n) :
    ∃ p q, p * q = n ∧ 2 ≤ p ∧ 1 ≤ q := by
  refine ⟨Nat.minFac n, n / Nat.minFac n, minFac_mul_div n h, minFac_ge_two n h, ?_⟩
  have := minFac_mul_div n h
  rcases Nat.eq_zero_or_pos (n / Nat.minFac n) with h0 | h0
  · simp [h0] at this; omega
  · omega

/-- The least prime divisor of a prime is itself.
    ORACLE: crypto/triadic_factorizer_classical.v : prime_lpd -/
theorem prime_minFac_eq (p : ℕ) (hp : p.Prime) : Nat.minFac p = p := hp.minFac_eq

/-! ### Square / divisibility identities (triadic_sqrt_factor) -/

/-- `(p q)² = p² q²`.
    ORACLE: crypto/triadic_sqrt_factor.v : semiprime_square_factors -/
theorem sq_mul (p q : ℕ) : (p * q) * (p * q) = (p * p) * (q * q) := by ring

/-- `p ∣ n → p ∣ n²`.
    ORACLE: crypto/triadic_sqrt_factor.v : factor_divides_square -/
theorem dvd_sq (p n : ℕ) (h : p ∣ n) : p ∣ n * n := Dvd.dvd.mul_right h n

/-- `p ∣ n → p² ∣ n²`.
    ORACLE: crypto/triadic_sqrt_factor.v : prime_sq_divides_sq -/
theorem sq_dvd_sq (p n : ℕ) (h : p ∣ n) : (p * p) ∣ (n * n) := mul_dvd_mul h h

/-- `√(p²) = p` (perfect-square detection / integer square root).
    ORACLE: crypto/triadic_sqrt_factor.v : perfect_square_correct sqrt_perfect_square -/
theorem sqrt_sq (p : ℕ) : Nat.sqrt (p * p) = p := by
  exact TDLean.Core.NatLogSqrt.sqrt_eq p

/-- `(p q)² / q² = p²` for `q > 0`.
    ORACLE: crypto/triadic_sqrt_factor.v : square_factor_identity -/
theorem square_factor_identity (p q : ℕ) (hq : 0 < q) :
    (p * q) * (p * q) / (q * q) = p * p := by
  rw [sq_mul]; exact Nat.mul_div_cancel _ (Nat.mul_pos hq hq)

/-- `n = p * q`, `p > 0` ⇒ `n / p = q`.
    ORACLE: crypto/triadic_sqrt_factor.v : other_factor_correct -/
theorem other_factor (n p q : ℕ) (h : n = p * q) (hp : 0 < p) : n / p = q := by
  subst h; exact Nat.mul_div_cancel_left q hp

/-! ### `sqrt_factor_3step` is FALSE (confirmed false, LEDGER §3.5)

`sqrt_factor_3step` squares `n`, divides by 3 up to three times, then takes an
integer square root and `n / p`. The Coq `sqrt_3step_correct` (Admitted) claims
`p * q = n` for every `n = p·q` with `1 < p ≤ q`. It fails at `n = 27 = 3·9`:
`27² = 729 → 243 → 81 → 27`, `√27 = 5`, `27 / 5 = 5`, and `5 * 5 = 25 ≠ 27`. -/

/-- The Coq `sqrt_factor_3step` transliterated. -/
def sqrtFactor3 (n : ℕ) : ℕ × ℕ :=
  let n2 := n * n
  let r1 := if n2 % 3 = 0 then n2 / 3 else n2
  let r2 := if r1 % 3 = 0 then r1 / 3 else r1
  let r3 := if r2 % 3 = 0 then r2 / 3 else r2
  let p := Nat.sqrt r3
  (p, n / p)

/-- `sqrt_3step_correct` is false: at `n = 27` the algorithm returns `(5, 5)`.
    ORACLE: crypto/triadic_sqrt_factor.v : sqrt_3step_correct -/
theorem sqrt_3step_correct_false :
    ¬ (∀ n p q : ℕ, n = p * q → 1 < p → 1 < q → p ≤ q →
        (sqrtFactor3 n).1 * (sqrtFactor3 n).2 = n) := by
  intro h
  have hs : Nat.sqrt 27 = 5 := TDLean.Core.NatLogSqrt.eq_sqrt_of (by decide) (by decide)
  have := h 27 3 9 rfl (by decide) (by decide) (by decide)
  have e : sqrtFactor3 27 = (Nat.sqrt 27, 27 / Nat.sqrt 27) := rfl
  rw [e, hs] at this
  exact absurd this (by decide)

/-! ### The triadic phase monoid {F, I, N} (N·N = I) -/

/-- Triadic phase: `F` absorbing (zero), `I` identity, `N` the order-2 generator. -/
inductive TPhase where
  | I : TPhase
  | N : TPhase
  | F : TPhase
deriving DecidableEq

/-- Coq `phase_mul`: `F` absorbs, `N·N = I`, `I` is the unit. -/
def phaseMul : TPhase → TPhase → TPhase
  | .F, _ => .F
  | _, .F => .F
  | .I, .I => .I
  | .N, .N => .I
  | .I, .N => .N
  | .N, .I => .N

/-- A triadic number: a value and a phase. -/
structure TNum where
  val : ℕ
  ph : TPhase
deriving DecidableEq

/-- Coq `tmul`: multiply values, multiply phases, `F` collapses to `⟨0, F⟩`. -/
def tmul (a b : TNum) : TNum :=
  match a.ph, b.ph with
  | .F, _ => ⟨0, .F⟩
  | _, .F => ⟨0, .F⟩
  | p, q => ⟨a.val * b.val, phaseMul p q⟩

/-- `N · N = I` (two half-steps return to the identity).
    ORACLE: crypto/triadic_sqrt_factor.v : two_n_steps_return_to_I -/
theorem phase_NN : phaseMul .N .N = .I := rfl

/-- `I · I = I` and `N · N = I` (the phase flip squares to the identity).
    ORACLE: crypto/triadic_sqrt_factor.v : phase_flip_at_sqrt -/
theorem phase_II_NN : phaseMul .I .I = .I ∧ phaseMul .N .N = .I := ⟨rfl, rfl⟩

/-- `N` count of a phase (0 or 1), for the parity law. -/
def countN : TPhase → ℕ
  | .N => 1
  | _ => 0

/-- Phase parity law: for non-`F` phases, the product is `I` iff an even number of
    `N`-factors appear.
    ORACLE: crypto/triadic_semiprime_factorizer.v : phase_parity_general -/
theorem phase_parity (a b : TPhase) (ha : a ≠ .F) (hb : b ≠ .F) :
    phaseMul a b = if (countN a + countN b) % 2 = 0 then .I else .N := by
  cases a <;> cases b <;> simp_all [phaseMul, countN]

/-- The four triadic factorizations of `p * q`: correct value, correct phase.
    ORACLE: crypto/triadic_semiprime_factorizer.v : gen_triadic_correct gen_triadic_phase_correct all_species_phase_parity phantom_factorization phantom_same_magnitude
    ORACLE: crypto/triadic_sqrt_factor.v : phase_flip_at_sqrt -/
theorem triadic_four (p q : ℕ) :
    tmul ⟨p, .I⟩ ⟨q, .I⟩ = ⟨p * q, .I⟩ ∧
    tmul ⟨p, .N⟩ ⟨q, .N⟩ = ⟨p * q, .I⟩ ∧
    tmul ⟨p, .I⟩ ⟨q, .N⟩ = ⟨p * q, .N⟩ ∧
    tmul ⟨p, .N⟩ ⟨q, .I⟩ = ⟨p * q, .N⟩ := ⟨rfl, rfl, rfl, rfl⟩

/-- For a trial-division factorization of `n ≥ 2`, the four triadic products are
    all value-correct and phase-correct (`triadic_factor_master` without the
    decorative list length).
    ORACLE: crypto/triadic_semiprime_factorizer.v : triadic_factor_correct triadic_factor_master phantom_always_exists -/
theorem triadic_factor_master (n : ℕ) (h : 2 ≤ n) :
    let p := Nat.minFac n; let q := n / Nat.minFac n
    p * q = n ∧ tmul ⟨p, .N⟩ ⟨q, .N⟩ = ⟨n, .I⟩ := by
  intro p q
  have hpq : p * q = n := minFac_mul_div n h
  exact ⟨hpq, by simp only [tmul, phaseMul]; rw [hpq]⟩

/-- Concrete semiprime factorizations (the `triadic_15/21/35/77_correct` table).
    ORACLE: crypto/triadic_semiprime_factorizer.v : triadic_15_correct triadic_21_correct triadic_35_correct triadic_77_correct -/
theorem factor_examples :
    (15 = 3 * 5) ∧ (21 = 3 * 7) ∧ (35 = 5 * 7) ∧ (77 = 7 * 11) := by decide

/-! ### Mod-3/2 residue classification of primes (PrimeFactorizationTriadic) -/

/-- Coq `field_class`: `0` if `3 ∣ n`, else `1` if `2 ∣ n`, else `2`. -/
def fieldClass (n : ℕ) : ℕ :=
  if n % 3 = 0 then 0 else if n % 2 = 0 then 1 else 2

/-- The classification is total.
    ORACLE: crypto/PrimeFactorizationTriadic.v : prime_structure_master -/
theorem fieldClass_total (n : ℕ) : fieldClass n = 0 ∨ fieldClass n = 1 ∨ fieldClass n = 2 := by
  unfold fieldClass; split_ifs <;> simp

/-- `field_class 3 = 0`.
    ORACLE: crypto/PrimeFactorizationTriadic.v : prime_3_is_F_class -/
theorem fieldClass_3 : fieldClass 3 = 0 := by decide

/-- `field_class 2 = 1`.
    ORACLE: crypto/PrimeFactorizationTriadic.v : prime_2_is_I_class -/
theorem fieldClass_2 : fieldClass 2 = 1 := by decide

/-- A number `≢ 0 (mod 3)` and odd is `N`-class.
    ORACLE: crypto/PrimeFactorizationTriadic.v : prime_gt3_is_N_class -/
theorem fieldClass_coprime6 (p : ℕ) (h3 : p % 3 ≠ 0) (h2 : p % 2 = 1) : fieldClass p = 2 := by
  unfold fieldClass; rw [if_neg h3, if_neg (by omega)]

/-- `1² + 1² = 2` (Gaussian norm of `1 + i`).
    ORACLE: crypto/PrimeFactorizationTriadic.v : prime_2_factors_gaussian -/
theorem gaussian_11 : 1 * 1 + 1 * 1 = 2 := by decide

/-- `2² + 2·1 + 1² = 7` (the arithmetic identity in `prime_7_eisenstein_norm`).
    ORACLE: crypto/PrimeFactorizationTriadic.v : prime_7_eisenstein_norm -/
theorem eisenstein_7 : 2 * 2 + 2 * 1 + 1 * 1 = 7 := by decide

/-- `3 ∣ n → gcd(n, 3) = 3` (the `F`-class "absorption").
    ORACLE: crypto/PrimeFactorizationTriadic.v : F_prime_absorption -/
theorem f_absorption (n : ℕ) (h : n % 3 = 0) : Nat.gcd n 3 = 3 := by
  rw [Nat.gcd_comm]; exact Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero h)

/-- `gcd(2, 2) = 2` (`I`-class self-stability).
    ORACLE: crypto/PrimeFactorizationTriadic.v : I_prime_self_stable -/
theorem gcd_22 : Nat.gcd 2 2 = 2 := by decide

end TDLean.NumberTheory.CoqCover4
