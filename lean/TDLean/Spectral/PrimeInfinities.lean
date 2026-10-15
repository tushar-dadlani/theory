/-
  TDLean.Spectral.PrimeInfinities
  ORACLE: spectral-theory/PrimeInfinities.v

  WHAT IS PROVED. Elementary limits for a real base `p ≥ 2` and an abstract sequence
  `P : ℕ → ℝ` with `P i ≥ 2`:
  * `pⁿ → +∞` (`prime_pow_cv_infty`), `c/pⁿ → 0` (`over_prime_pow_cv0`);
  * `Σ_{k ≤ K} p^{−k} → p/(p − 1)` (`prime_euler_factor`);
  * `ones k = 1 + … + 1 = k` (`ones_eq`) and `ones k → +∞` (`index_cv_infty`);
  * `primorial k = ∏_{i<k} P i ≥ 2^k`, hence `→ +∞` (`primorial_cv_infty`);
  bundled in `prime_infinity_picture`. All 14 Rocq results and the definitions `ones`,
  `primorial` are ported.

  TRANSCRIPTION. `cv_infty u` is `Tendsto u atTop atTop`, `Un_cv u l` is
  `Tendsto u atTop (𝓝 l)` (`CoqReals.cv_infty_iff`, `Un_cv_iff`); `sum_f_R0 f K` is
  `Σ_{range (K+1)}`; Rocq's section variables `P`, `HP` are explicit arguments.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `prime_euler_factor_hasSum`: `HasSum (fun k => p⁻¹ ^ k) (p/(p−1))` (geometric series;
    `hasSum_geometric_of_lt_one`); `prime_pow_cv_infty` is `tendsto_pow_atTop_atTop_of_one_lt`.
  * `primorial_eq_prod`: `primorial P k = ∏ i ∈ range k, P i`.
  * With the actual primes `P i = Nat.nth Nat.Prime i`: `prod_nth_prime_eq_filter`
    (`∏_{i<k} p_i = ∏_{p < p_k, p prime} p`) and `primorial_nth_prime`
    (`primorial (p_·) (k+1) = (p_k)#`, mathlib's `primorial`).

  FINDINGS. All true as stated, none vacuous. Nothing here uses primality: "prime" means any
  real `p ≥ 2` and the "prime enumeration" is any sequence with `P i ≥ 2`; the Rocq file never
  instantiates `P` by the primes (done here, `primorial_nth_prime`). The "reconciliation" is
  the geometric series `Σ p^{−k} = p/(p−1)`, and `prime_infinity_picture` is a conjunction of
  independent facts. `LogGeomSeries` and `BaselZeta` are imported but unused in Rocq.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CountTwoCollapse
import TDLean.Spectral.LogGeomSeries
import TDLean.Spectral.BaselZeta
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Nth

namespace TDLean.Spectral.PrimeInfinities

open Finset Filter Topology

/-! ## (A) `pⁿ → +∞` for any base `p ≥ 2` -/

/-- ORACLE: spectral-theory/PrimeInfinities.v : prime_pow_ge_Sn. -/
theorem prime_pow_ge_Sn (p : ℝ) (n : ℕ) (Hp : 2 ≤ p) : (n : ℝ) + 1 ≤ p ^ n :=
  (CountTwoCollapse.pow2_ge_Sn n).trans (pow_le_pow_left₀ (by norm_num) Hp n)

/-- ORACLE: spectral-theory/PrimeInfinities.v : prime_pow_cv_infty. -/
theorem prime_pow_cv_infty (p : ℝ) (Hp : 2 ≤ p) : Tendsto (fun n : ℕ => p ^ n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by linarith)

/-- ORACLE: spectral-theory/PrimeInfinities.v : inv_prime_lt1. -/
theorem inv_prime_lt1 (p : ℝ) (Hp : 2 ≤ p) : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)

/-- ORACLE: spectral-theory/PrimeInfinities.v : inv_prime_pow_cv0. -/
theorem inv_prime_pow_cv0 (p : ℝ) (Hp : 2 ≤ p) : Tendsto (fun n : ℕ => p⁻¹ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by linarith)) (inv_prime_lt1 p Hp)

/-- ORACLE: spectral-theory/PrimeInfinities.v : over_prime_pow_cv0. -/
theorem over_prime_pow_cv0 (p c : ℝ) (Hp : 2 ≤ p) :
    Tendsto (fun n : ℕ => c / p ^ n) atTop (𝓝 0) := by
  have h := (inv_prime_pow_cv0 p Hp).const_mul c
  rw [mul_zero] at h
  exact h.congr fun n => by rw [inv_pow, div_eq_mul_inv]

/-! ## (B) the geometric series `Σ p^{−k} = p/(p − 1)` -/

/-- ORACLE: spectral-theory/PrimeInfinities.v : inv_1_sub_inv. -/
theorem inv_1_sub_inv (p : ℝ) (Hp : 2 ≤ p) : (1 - p⁻¹)⁻¹ = p / (p - 1) := by
  have : p ≠ 0 := by linarith
  have : p - 1 ≠ 0 := by linarith
  field_simp

/-- ORACLE: spectral-theory/PrimeInfinities.v : pow_shift_cv0. -/
theorem pow_shift_cv0 (q : ℝ) (Hq : |q| < 1) : Tendsto (fun K : ℕ => q ^ (K + 1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_abs_lt_one Hq).comp (tendsto_add_atTop_nat 1)

/-- `Σ_k p^{−k} = p/(p − 1)` as a `HasSum` (mathlib's geometric series). -/
theorem prime_euler_factor_hasSum (p : ℝ) (Hp : 2 ≤ p) :
    HasSum (fun k : ℕ => p⁻¹ ^ k) (p / (p - 1)) := by
  rw [← inv_1_sub_inv p Hp]
  exact hasSum_geometric_of_lt_one (inv_nonneg.2 (by linarith)) (inv_prime_lt1 p Hp)

/-- ORACLE: spectral-theory/PrimeInfinities.v : prime_euler_factor.
`Σ_{k ≤ K} p^{−k} → p/(p − 1)`. -/
theorem prime_euler_factor (p : ℝ) (Hp : 2 ≤ p) :
    Tendsto (fun K : ℕ => ∑ k ∈ range (K + 1), p⁻¹ ^ k) atTop (𝓝 (p / (p - 1))) :=
  (prime_euler_factor_hasSum p Hp).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-! ## (D) the count `1 + 1 + … + 1` -/

/-- ORACLE (definition): spectral-theory/PrimeInfinities.v : ones. -/
noncomputable def ones : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 + ones k

/-- ORACLE: spectral-theory/PrimeInfinities.v : ones_eq. -/
theorem ones_eq (k : ℕ) : ones k = k := by
  induction k with
  | zero => simp [ones]
  | succ k ih => rw [ones, ih]; push_cast; ring

/-- ORACLE: spectral-theory/PrimeInfinities.v : index_cv_infty. -/
theorem index_cv_infty : Tendsto ones atTop atTop := by
  have e : ones = fun k : ℕ => (k : ℝ) := funext ones_eq
  rw [e]; exact tendsto_natCast_atTop_atTop

/-! ## (C) the primorial of an abstract sequence `P i ≥ 2` -/

/-- ORACLE (definition): spectral-theory/PrimeInfinities.v : primorial. `∏_{i<k} P i`. -/
noncomputable def primorial (P : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => P k * primorial P k

/-- ORACLE: spectral-theory/PrimeInfinities.v : primorial_S. -/
theorem primorial_S (P : ℕ → ℝ) (k : ℕ) : primorial P (k + 1) = P k * primorial P k := rfl

/-- `primorial P k = ∏ i ∈ range k, P i`. -/
theorem primorial_eq_prod (P : ℕ → ℝ) (k : ℕ) : primorial P k = ∏ i ∈ range k, P i := by
  induction k with
  | zero => simp [primorial]
  | succ k ih => rw [primorial_S, ih, prod_range_succ, mul_comm]

/-- ORACLE: spectral-theory/PrimeInfinities.v : primorial_ge_pow2. -/
theorem primorial_ge_pow2 (P : ℕ → ℝ) (HP : ∀ i, 2 ≤ P i) (k : ℕ) : 2 ^ k ≤ primorial P k := by
  induction k with
  | zero => simp [primorial]
  | succ k ih =>
    rw [primorial_S, pow_succ, mul_comm]
    exact mul_le_mul (HP k) ih (by positivity) (by linarith [HP k])

/-- ORACLE: spectral-theory/PrimeInfinities.v : primorial_cv_infty. -/
theorem primorial_cv_infty (P : ℕ → ℝ) (HP : ∀ i, 2 ≤ P i) :
    Tendsto (primorial P) atTop atTop :=
  tendsto_atTop_mono (primorial_ge_pow2 P HP) CountTwoCollapse.pow2_cv_infty

/-- ORACLE: spectral-theory/PrimeInfinities.v : prime_infinity_picture.
The conjunction of `index_cv_infty`, `prime_pow_cv_infty`, `over_prime_pow_cv0`,
`prime_euler_factor` (at `p = P i`) and `primorial_cv_infty`. -/
theorem prime_infinity_picture (P : ℕ → ℝ) (HP : ∀ i, 2 ≤ P i) (i : ℕ) :
    Tendsto ones atTop atTop
    ∧ Tendsto (fun n : ℕ => P i ^ n) atTop atTop
    ∧ (∀ c, Tendsto (fun n : ℕ => c / P i ^ n) atTop (𝓝 0))
    ∧ Tendsto (fun K : ℕ => ∑ k ∈ range (K + 1), (P i)⁻¹ ^ k) atTop (𝓝 (P i / (P i - 1)))
    ∧ Tendsto (primorial P) atTop atTop :=
  ⟨index_cv_infty, prime_pow_cv_infty _ (HP i), fun c => over_prime_pow_cv0 _ c (HP i),
    prime_euler_factor _ (HP i), primorial_cv_infty P HP⟩

/-- The Rocq form of `prime_infinity_picture`, with `CoqReals.cv_infty` and `Un_cv`. -/
theorem prime_infinity_picture_coq (P : ℕ → ℝ) (HP : ∀ i, 2 ≤ P i) (i : ℕ) :
    CoqReals.cv_infty ones
    ∧ CoqReals.cv_infty (fun n : ℕ => P i ^ n)
    ∧ (∀ c, CoqReals.Un_cv (fun n : ℕ => c / P i ^ n) 0)
    ∧ CoqReals.Un_cv (CoqReals.sum_f_R0 fun k => (P i)⁻¹ ^ k) (P i / (P i - 1))
    ∧ CoqReals.cv_infty (primorial P) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := prime_infinity_picture P HP i
  have e : CoqReals.sum_f_R0 (fun k => (P i)⁻¹ ^ k)
      = fun K => ∑ k ∈ range (K + 1), (P i)⁻¹ ^ k := funext (CoqReals.sum_f_R0_eq _)
  simp only [CoqReals.cv_infty_iff, CoqReals.Un_cv_iff, e]
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## Beyond Rocq: the actual primes and mathlib's `primorial` -/

/-- `p_i = Nat.nth Nat.Prime i` is prime (`Nat.nth_mem_of_infinite`). -/
theorem prime_nth_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i

/-- `∏_{i<k} p_i = ∏_{p < p_k, p prime} p`, with `p_i = Nat.nth Nat.Prime i`. -/
theorem prod_nth_prime_eq_filter (k : ℕ) :
    ∏ i ∈ range k, Nat.nth Nat.Prime i
      = ∏ p ∈ (range (Nat.nth Nat.Prime k)).filter Nat.Prime, p := by
  induction k with
  | zero =>
    have h := Nat.count_nth_zero Nat.Prime
    rw [Nat.count_eq_card_filter_range, card_eq_zero] at h
    rw [h]; simp
  | succ k ih =>
    rw [prod_range_succ, ih, Nat.filter_range_nth_eq_insert_of_infinite Nat.infinite_setOf_prime,
      prod_insert (by simp), mul_comm]

/-- **The Rocq primorial at the actual primes is mathlib's primorial**:
`primorial (p_·) (k+1) = p_0 ⋯ p_k = (p_k)#`. -/
theorem primorial_nth_prime (k : ℕ) :
    primorial (fun i => (Nat.nth Nat.Prime i : ℝ)) (k + 1)
      = (_root_.primorial (Nat.nth Nat.Prime k) : ℕ) := by
  rw [primorial_eq_prod, ← Nat.cast_prod, prod_range_succ, prod_nth_prime_eq_filter,
    _root_.primorial, range_add_one, filter_insert, if_pos (prime_nth_prime k),
    prod_insert (by simp), mul_comm]

/-- The hypothesis `HP` holds for the actual primes. -/
theorem nth_prime_ge_two (i : ℕ) : (2 : ℝ) ≤ (Nat.nth Nat.Prime i : ℕ) := by
  exact_mod_cast (prime_nth_prime i).two_le

end TDLean.Spectral.PrimeInfinities
