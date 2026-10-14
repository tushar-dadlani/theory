/-
  TDLean.Spectral.SieveDensity

  ORACLE: spectral-theory/SieveDensity.v

  What is proved. For an arbitrary real sequence `P` with `P i ≥ 2` (the Coq section
  variable; nothing requires the `P i` to be primes), with the recursive products
    `primorial k = ∏_{i<k} P i`, `denom k = ∏_{i<k} (P i − 1)`,
    `sieve_density k = ∏_{i<k} (1 − 1/P i)`, `euler_prod k = ∏_{i<k} P i/(P i − 1)`:
    * `primorial_pos`, `sieve_density_rec` (definitional);
    * `sieve_density_eq`: `sieve_density k = denom k / primorial k`;
    * `sieve_counting_inverse`: `sieve_density k · euler_prod k = 1`;
    * `sieve_picture`: the conjunction.
  All are finite-product algebra; `(1 − 1/p) · p/(p − 1) = 1` for `p ∉ {0, 1}`.

  Mathlib identification (what the Coq prose asserts but never proves). Agreement with
  `Finset.prod` (`primorial_eq_prod`, …), and:
    * `denom_eq_totient`: if `P i = p i` for an injective prime-valued `p : ℕ → ℕ`, then
      `denom k = φ(primorial k)` (`Nat.totient`) — the "survivors in one period" reading;
    * so `sieve_density_eq_totient`: `sieve_density k = φ(N)/N` for `N = ∏_{i<k} p i`.

  Findings. True as stated. The Coq file proves nothing about sieving or about
  `ζ`/`1/ζ = Σ μ(n) n^{-s}`; those readings are prose. The "Euler product" here is at `s = 1`
  and finite. The prime-ness used in the Coq comments is not a hypothesis there (any
  `P i ≥ 2` works); it enters only in the totient identification proved here.
-/
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.BigOperators

namespace TDLean.Spectral.SieveDensity

open Finset

variable (P : ℕ → ℝ)

/-- Sieve modulus. -/
def primorial : ℕ → ℝ
  | 0 => 1
  | k + 1 => primorial k * P k

/-- Survivors per period. -/
def denom : ℕ → ℝ
  | 0 => 1
  | k + 1 => denom k * (P k - 1)

/-- Fraction surviving. -/
noncomputable def sieve_density : ℕ → ℝ
  | 0 => 1
  | k + 1 => sieve_density k * (1 - (P k)⁻¹)

/-- Finite Euler product at `s = 1`. -/
noncomputable def euler_prod : ℕ → ℝ
  | 0 => 1
  | k + 1 => euler_prod k * (P k / (P k - 1))

theorem primorial_eq_prod (k : ℕ) : primorial P k = ∏ i ∈ range k, P i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [primorial, ih, prod_range_succ]

theorem denom_eq_prod (k : ℕ) : denom P k = ∏ i ∈ range k, (P i - 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [denom, ih, prod_range_succ]

theorem sieve_density_eq_prod (k : ℕ) :
    sieve_density P k = ∏ i ∈ range k, (1 - (P i)⁻¹) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sieve_density, ih, prod_range_succ]

variable {P}

/-- ORACLE: spectral-theory/SieveDensity.v : primorial_pos. -/
theorem primorial_pos (HP : ∀ i, 2 ≤ P i) (k : ℕ) : 0 < primorial P k := by
  induction k with
  | zero => simp [primorial]
  | succ k ih => rw [primorial]; exact mul_pos ih (by linarith [HP k])

/-- ORACLE: spectral-theory/SieveDensity.v : sieve_density_rec. -/
theorem sieve_density_rec (k : ℕ) :
    sieve_density P (k + 1) = sieve_density P k * (1 - (P k)⁻¹) := rfl

/-- ORACLE: spectral-theory/SieveDensity.v : sieve_density_eq. -/
theorem sieve_density_eq (HP : ∀ i, 2 ≤ P i) (k : ℕ) :
    sieve_density P k = denom P k / primorial P k := by
  induction k with
  | zero => simp [sieve_density, denom, primorial]
  | succ k ih =>
    have hp : P k ≠ 0 := by linarith [HP k]
    have hpk := (primorial_pos HP k).ne'
    rw [sieve_density, denom, primorial, ih]
    field_simp

/-- ORACLE: spectral-theory/SieveDensity.v : sieve_counting_inverse. -/
theorem sieve_counting_inverse (HP : ∀ i, 2 ≤ P i) (k : ℕ) :
    sieve_density P k * euler_prod P k = 1 := by
  induction k with
  | zero => simp [sieve_density, euler_prod]
  | succ k ih =>
    have hp : P k ≠ 0 := by linarith [HP k]
    have hp1 : P k - 1 ≠ 0 := by linarith [HP k]
    rw [sieve_density, euler_prod]
    have : (1 - (P k)⁻¹) * (P k / (P k - 1)) = 1 := by field_simp
    calc sieve_density P k * (1 - (P k)⁻¹) * (euler_prod P k * (P k / (P k - 1)))
        = (sieve_density P k * euler_prod P k) * ((1 - (P k)⁻¹) * (P k / (P k - 1))) := by ring
      _ = 1 := by rw [ih, this, one_mul]

/-- ORACLE: spectral-theory/SieveDensity.v : sieve_picture. Conjunction. -/
theorem sieve_picture (HP : ∀ i, 2 ≤ P i) :
    (∀ k, sieve_density P (k + 1) = sieve_density P k * (1 - (P k)⁻¹)) ∧
    (∀ k, sieve_density P k = denom P k / primorial P k) ∧
    (∀ k, sieve_density P k * euler_prod P k = 1) :=
  ⟨sieve_density_rec, sieve_density_eq HP, sieve_counting_inverse HP⟩

/-! ### The totient identification -/

/-- For distinct primes, `∏ (p − 1) = φ(∏ p)`. -/
theorem totient_prod_range {p : ℕ → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (k : ℕ) : (∏ i ∈ range k, p i).totient = ∏ i ∈ range k, (p i - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, Nat.totient_mul, ih, Nat.totient_prime (hp k)]
    refine Nat.Coprime.prod_left fun i hi => ?_
    refine (Nat.coprime_primes (hp i) (hp k)).2 fun h => ?_
    have := hinj h
    simp at hi; omega

/-- `denom k = φ(primorial k)` when `P` enumerates distinct primes. -/
theorem denom_eq_totient {p : ℕ → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (k : ℕ) : denom (fun i => (p i : ℝ)) k = ((∏ i ∈ range k, p i).totient : ℝ) := by
  rw [denom_eq_prod, totient_prod_range hp hinj, Nat.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (hp i).one_le, Nat.cast_one]

/-- The sieve density is `φ(N)/N` for `N = ∏_{i<k} p i`. -/
theorem sieve_density_eq_totient {p : ℕ → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (k : ℕ) :
    sieve_density (fun i => (p i : ℝ)) k
      = ((∏ i ∈ range k, p i).totient : ℝ) / ((∏ i ∈ range k, p i : ℕ) : ℝ) := by
  have HP : ∀ i, (2 : ℝ) ≤ (p i : ℝ) := fun i => by exact_mod_cast (hp i).two_le
  rw [sieve_density_eq HP, denom_eq_totient hp hinj, primorial_eq_prod, Nat.cast_prod]

/-- Non-vacuity: with `P = (2, 3)`, the density is `1/3 = φ(6)/6`. -/
theorem sieve_nonvacuous : sieve_density (fun i => (i : ℝ) + 2) 2 = 1 / 3 := by
  simp [sieve_density]; norm_num

end TDLean.Spectral.SieveDensity
