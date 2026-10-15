/-
  TDLean.Spectral.EulerProductAssembly

  ORACLE: spectral-theory/EulerProductAssembly.v

  WHAT IS PROVED. For an abstract sequence `P : ℕ → ℝ` with `P i ≥ 2` (Rocq's section variables
  `P`, `HP`, explicit arguments here), with `pfactor i = P i/(P i − 1)`,
  `euler_prod k = ∏_{i<k} pfactor i`, `primorial k = ∏_{i<k} P i` and
  `denom k = ∏_{i<k} (P i − 1)`:
  * the recursions `euler_prod_rec`, `primorial_rec` (definitional);
  * `pfactor_geom`: `Σ_{k ≤ K} (P i)^{−k} → pfactor i` (the geometric series, from
    `PrimeInfinities.prime_euler_factor`);
  * `denom_pos`, `euler_prod_denom`: `euler_prod k · denom k = primorial k`,
    `euler_prod_eq`: `euler_prod k = primorial k / denom k`;
  * `euler_assembly`: the conjunction of the five.
  All 7 Rocq results and the 4 definitions are ported.

  TRANSCRIPTION. `Un_cv` is `Tendsto … atTop (𝓝 ·)`, `sum_f_R0 f K` is `Σ_{range (K+1)}`.
  Rocq's section-local `primorial` (`primorial k' * P k'`) is `PrimeInfinities.primorial P`
  (`P k' * primorial k'`): the same product, factors commuted (`primorial_rec`).

  MATHLIB IDENTIFICATIONS (beyond Rocq). At the actual primes `P i = Nat.nth Nat.Prime i`:
  * `denom_nth_prime`: `denom k = φ(p_0 ⋯ p_{k−1})` (`Nat.totient`), via
    `totient_prod_nth_prime`;
  * `euler_prod_nth_prime`: `euler_prod k = n / φ(n)` with `n = p_0 ⋯ p_{k−1}`, and
    `euler_prod_nth_prime_succ`: with `n = p_k#` (mathlib's `primorial`), `euler_prod (k+1) =
    p_k# / φ(p_k#)` — the "reduced residue reciprocal density" of the header, made literal.
  * `pfactor_hasSum`: `HasSum (fun k => (P i)⁻¹ ^ k) (pfactor i)`.

  FINDINGS. All true as stated, none vacuous. As in `PrimeInfinities`, nothing uses primality:
  `P` is any sequence `≥ 2` and the Rocq file never instantiates it by the primes (done here).
  The identities `euler_prod_denom`/`euler_prod_eq` are algebra (`p/(p−1)·(p−1) = p`); the
  header's "s = 1 rung of the Euler product ζ(s) = ∏ (1 − p^{−s})^{−1}" is interpretation — no
  limit over `k` is taken (the product diverges at `s = 1`, see
  `EulerProductZetaS.euler_product_one_tendsto_atTop`). `euler_assembly` is a conjunction of
  independent facts. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimeInfinities
import Mathlib.Data.Nat.Totient

namespace TDLean.Spectral.EulerProductAssembly

open Finset Filter Topology

variable (P : ℕ → ℝ)

/-- ORACLE (definition): spectral-theory/EulerProductAssembly.v : pfactor. `P i/(P i − 1)`. -/
noncomputable def pfactor (i : ℕ) : ℝ := P i / (P i - 1)

/-- ORACLE (definition): spectral-theory/EulerProductAssembly.v : euler_prod.
`∏_{i<k} pfactor i`. -/
noncomputable def euler_prod : ℕ → ℝ
  | 0 => 1
  | k + 1 => euler_prod k * pfactor P k

/-- ORACLE (definition): spectral-theory/EulerProductAssembly.v : primorial.
`∏_{i<k} P i`; the same function as `PrimeInfinities.primorial P`. -/
noncomputable abbrev primorial : ℕ → ℝ := PrimeInfinities.primorial P

/-- ORACLE (definition): spectral-theory/EulerProductAssembly.v : denom. `∏_{i<k} (P i − 1)`. -/
noncomputable def denom : ℕ → ℝ
  | 0 => 1
  | k + 1 => denom k * (P k - 1)

/-- ORACLE: spectral-theory/EulerProductAssembly.v : euler_prod_rec. -/
theorem euler_prod_rec (k : ℕ) : euler_prod P (k + 1) = euler_prod P k * pfactor P k := rfl

/-- ORACLE: spectral-theory/EulerProductAssembly.v : primorial_rec. -/
theorem primorial_rec (k : ℕ) : primorial P (k + 1) = primorial P k * P k := by
  rw [primorial, PrimeInfinities.primorial_S, mul_comm]

/-- ORACLE: spectral-theory/EulerProductAssembly.v : pfactor_geom.
`Σ_{k ≤ K} (P i)^{−k} → P i/(P i − 1)`. -/
theorem pfactor_geom (HP : ∀ i, 2 ≤ P i) (i : ℕ) :
    Tendsto (fun K : ℕ => ∑ k ∈ range (K + 1), (P i)⁻¹ ^ k) atTop (𝓝 (pfactor P i)) :=
  PrimeInfinities.prime_euler_factor (P i) (HP i)

/-- `pfactor i` is the sum of the geometric series `Σ (P i)^{−k}` (`HasSum` form). -/
theorem pfactor_hasSum (HP : ∀ i, 2 ≤ P i) (i : ℕ) :
    HasSum (fun k : ℕ => (P i)⁻¹ ^ k) (pfactor P i) :=
  PrimeInfinities.prime_euler_factor_hasSum (P i) (HP i)

/-- ORACLE: spectral-theory/EulerProductAssembly.v : denom_pos. -/
theorem denom_pos (HP : ∀ i, 2 ≤ P i) (k : ℕ) : 0 < denom P k := by
  induction k with
  | zero => simp [denom]
  | succ k ih => rw [denom]; exact mul_pos ih (by linarith [HP k])

/-- ORACLE: spectral-theory/EulerProductAssembly.v : euler_prod_denom.
`euler_prod k · denom k = primorial k`. -/
theorem euler_prod_denom (HP : ∀ i, 2 ≤ P i) (k : ℕ) :
    euler_prod P k * denom P k = primorial P k := by
  induction k with
  | zero => simp [euler_prod, denom, PrimeInfinities.primorial]
  | succ k ih =>
    have hk : P k - 1 ≠ 0 := by linarith [HP k]
    rw [euler_prod, denom, primorial_rec, ← ih, pfactor]
    field_simp

/-- ORACLE: spectral-theory/EulerProductAssembly.v : euler_prod_eq.
`euler_prod k = primorial k / denom k`. -/
theorem euler_prod_eq (HP : ∀ i, 2 ≤ P i) (k : ℕ) :
    euler_prod P k = primorial P k / denom P k := by
  rw [← euler_prod_denom P HP, mul_div_cancel_right₀ _ (denom_pos P HP k).ne']

/-- ORACLE: spectral-theory/EulerProductAssembly.v : euler_assembly.
The conjunction of the five facts above. -/
theorem euler_assembly (HP : ∀ i, 2 ≤ P i) :
    (∀ k, euler_prod P (k + 1) = euler_prod P k * pfactor P k)
    ∧ (∀ k, primorial P (k + 1) = primorial P k * P k)
    ∧ (∀ i, Tendsto (fun K : ℕ => ∑ k ∈ range (K + 1), (P i)⁻¹ ^ k) atTop
        (𝓝 (pfactor P i)))
    ∧ (∀ k, euler_prod P k * denom P k = primorial P k)
    ∧ (∀ k, euler_prod P k = primorial P k / denom P k) :=
  ⟨euler_prod_rec P, primorial_rec P, pfactor_geom P HP, euler_prod_denom P HP,
    euler_prod_eq P HP⟩

/-! ## Beyond Rocq: the actual primes, and Euler's totient -/

/-- The `n`-th prime as a real number. -/
noncomputable abbrev pr (i : ℕ) : ℝ := (Nat.nth Nat.Prime i : ℝ)

theorem nth_prime_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i

theorem two_le_pr (i : ℕ) : 2 ≤ pr i := by
  have := (nth_prime_prime i).two_le
  exact_mod_cast this

/-- `φ(p_0 ⋯ p_{k−1}) = ∏_{i<k} (p_i − 1)`. -/
theorem totient_prod_nth_prime (k : ℕ) :
    Nat.totient (∏ i ∈ range k, Nat.nth Nat.Prime i)
      = ∏ i ∈ range k, (Nat.nth Nat.Prime i - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, Nat.totient_mul, ih,
      Nat.totient_prime (nth_prime_prime k)]
    refine Nat.Coprime.prod_left fun i hi => ?_
    refine (Nat.coprime_primes (nth_prime_prime i) (nth_prime_prime k)).2 ?_
    exact (Nat.nth_strictMono Nat.infinite_setOf_prime (mem_range.1 hi)).ne

/-- At the actual primes, `denom k = φ(p_0 ⋯ p_{k−1})`. -/
theorem denom_nth_prime (k : ℕ) :
    denom pr k = (Nat.totient (∏ i ∈ range k, Nat.nth Nat.Prime i) : ℝ) := by
  rw [totient_prod_nth_prime, Nat.cast_prod]
  induction k with
  | zero => simp [denom]
  | succ k ih =>
    rw [denom, ih, prod_range_succ,
      Nat.cast_sub (nth_prime_prime k).one_le, Nat.cast_one]

/-- At the actual primes, `euler_prod k = n/φ(n)` with `n = p_0 ⋯ p_{k−1}`. -/
theorem euler_prod_nth_prime (k : ℕ) :
    euler_prod pr k = ((∏ i ∈ range k, Nat.nth Nat.Prime i : ℕ) : ℝ)
      / (Nat.totient (∏ i ∈ range k, Nat.nth Nat.Prime i) : ℝ) := by
  rw [euler_prod_eq pr two_le_pr, denom_nth_prime, primorial,
    PrimeInfinities.primorial_eq_prod, Nat.cast_prod]

/-- **The reduced residue reciprocal density**: `euler_prod (k+1) = p_k#/φ(p_k#)`, with
mathlib's `primorial` (the product of the primes `≤ p_k`). -/
theorem euler_prod_nth_prime_succ (k : ℕ) :
    euler_prod pr (k + 1)
      = (_root_.primorial (Nat.nth Nat.Prime k) : ℝ)
        / (Nat.totient (_root_.primorial (Nat.nth Nat.Prime k)) : ℝ) := by
  have h := PrimeInfinities.primorial_nth_prime k
  rw [PrimeInfinities.primorial_eq_prod, ← Nat.cast_prod] at h
  have h' := Nat.cast_injective (R := ℝ) h
  rw [euler_prod_nth_prime, h']

end TDLean.Spectral.EulerProductAssembly
