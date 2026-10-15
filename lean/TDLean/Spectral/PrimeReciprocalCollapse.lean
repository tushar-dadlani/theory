/-
  TDLean.Spectral.PrimeReciprocalCollapse
  ORACLE: spectral-theory/PrimeReciprocalCollapse.v

  WHAT IS PROVED. For an abstract sequence `P : ℕ → ℝ` with `P i ≥ 2` (Rocq's section
  variables, explicit here) and `primorial k = ∏_{i<k} P i` (the file's own fixpoint, folded on
  the right):
  * `primorial_pos`, `inv_primorial_rec` (`1/primorial (k+1) = 1/primorial k · 1/P k`),
    `primorial_ge_pow2` (`2^k ≤ primorial k`), `inv_primorial_le_pow2`
    (`1/primorial k ≤ (1/2)^k`), `inv_primorial_cv0` (`1/primorial k → 0`);
  * `prime_vs_primorial_reciprocal`: these bundled with `(1/p)^n → 0` for every real `p ≥ 2`.
  All 6 Rocq results and the definition `primorial` are ported.

  TRANSCRIPTION. `Un_cv u l` is `Tendsto u atTop (𝓝 l)` (`CoqReals.Un_cv_iff`);
  `prime_vs_primorial_reciprocal_coq` states the bundle with Rocq's `Un_cv` literally.
  `primorial_eq_PrimeInfinities` identifies this `primorial` with `PrimeInfinities.primorial`
  (folded on the left), and `primorial_eq_prod` with `∏ i ∈ range k, P i`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `primorial_nth_prime`: at the actual primes `P i = Nat.nth Nat.Prime i`,
    `primorial (k+1) = (p_k)#`, mathlib's `primorial`.
  * `hasSum_inv_primorial_le`: `Σ_k 1/primorial k` converges, with sum `≤ 2`.
  * `pow2_div_primorial_tendsto_zero`: the header's claim that breadth "far outruns" the
    depth collapse `(1/2)^k`, which Rocq does not prove: if `P 0 ≥ 2` and `P i ≥ 3` for
    `i ≥ 1`, then `(1/primorial k) / (1/2)^k = 2^k / primorial k → 0`; it holds for the primes
    (`pow2_div_primorial_nth_prime_tendsto_zero`).

  FINDINGS. All true as stated, none vacuous. Nothing uses primality: "prime" is any real
  `≥ 2` and the prime enumeration any sequence with `P i ≥ 2`; with `P i = 2` for all `i` the
  bound `1/primorial k ≤ (1/2)^k` is an equality, so "far outruns" needs more than the Rocq
  hypothesis (`pow2_div_primorial_tendsto_zero`). The link to the Euler product in the header
  is interpretation only. `CountTwoCollapse` is used for `inv2_pow_cv0`, `PrimeInfinities` for
  `inv_prime_pow_cv0`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimeInfinities
import TDLean.Spectral.CountTwoCollapse
import Mathlib.Data.Nat.Prime.Nth

namespace TDLean.Spectral.PrimeReciprocalCollapse

open Finset Filter Topology

section Dual

variable (P : ℕ → ℝ)

/-- ORACLE (definition): spectral-theory/PrimeReciprocalCollapse.v : primorial.
`primorial 0 = 1`, `primorial (k+1) = primorial k · P k`. -/
noncomputable def primorial : ℕ → ℝ
  | 0 => 1
  | k + 1 => primorial k * P k

/-- `primorial P k = ∏ i ∈ range k, P i`. -/
theorem primorial_eq_prod (k : ℕ) : primorial P k = ∏ i ∈ range k, P i := by
  induction k with
  | zero => simp [primorial]
  | succ k ih => rw [primorial, ih, prod_range_succ]

/-- It is `PrimeInfinities.primorial` (which folds on the left). -/
theorem primorial_eq_PrimeInfinities (k : ℕ) :
    primorial P k = PrimeInfinities.primorial P k := by
  rw [primorial_eq_prod, PrimeInfinities.primorial_eq_prod]

variable {P} (HP : ∀ i, 2 ≤ P i)
include HP

/-- ORACLE: spectral-theory/PrimeReciprocalCollapse.v : primorial_pos. -/
theorem primorial_pos (k : ℕ) : 0 < primorial P k := by
  induction k with
  | zero => simp [primorial]
  | succ k ih => rw [primorial]; exact mul_pos ih (by linarith [HP k])

omit HP in
/-- ORACLE: spectral-theory/PrimeReciprocalCollapse.v : inv_primorial_rec.
`1/primorial (k+1) = 1/primorial k · 1/P k` (no hypothesis needed). -/
theorem inv_primorial_rec (k : ℕ) :
    (primorial P (k + 1))⁻¹ = (primorial P k)⁻¹ * (P k)⁻¹ := by
  rw [primorial, mul_inv]

/-- ORACLE: spectral-theory/PrimeReciprocalCollapse.v : primorial_ge_pow2. -/
theorem primorial_ge_pow2 (k : ℕ) : (2 : ℝ) ^ k ≤ primorial P k := by
  rw [primorial_eq_PrimeInfinities]; exact PrimeInfinities.primorial_ge_pow2 P HP k

/-- ORACLE: spectral-theory/PrimeReciprocalCollapse.v : inv_primorial_le_pow2.
`1/primorial k ≤ (1/2)^k`. -/
theorem inv_primorial_le_pow2 (k : ℕ) : (primorial P k)⁻¹ ≤ (2⁻¹ : ℝ) ^ k := by
  rw [inv_pow]; exact inv_anti₀ (by positivity) (primorial_ge_pow2 HP k)

/-- ORACLE: spectral-theory/PrimeReciprocalCollapse.v : inv_primorial_cv0.
`1/primorial k → 0`. -/
theorem inv_primorial_cv0 : Tendsto (fun k => (primorial P k)⁻¹) atTop (𝓝 0) :=
  squeeze_zero (fun k => (inv_pos.2 (primorial_pos HP k)).le) (inv_primorial_le_pow2 HP)
    CountTwoCollapse.inv2_pow_cv0

/-- ORACLE: spectral-theory/PrimeReciprocalCollapse.v : prime_vs_primorial_reciprocal.
Depth `(1/p)^n → 0` for each real `p ≥ 2`; breadth recursion, bound and collapse. -/
theorem prime_vs_primorial_reciprocal :
    (∀ p : ℝ, 2 ≤ p → Tendsto (fun n : ℕ => p⁻¹ ^ n) atTop (𝓝 0))
    ∧ (∀ k, (primorial P (k + 1))⁻¹ = (primorial P k)⁻¹ * (P k)⁻¹)
    ∧ (∀ k, (primorial P k)⁻¹ ≤ (2⁻¹ : ℝ) ^ k)
    ∧ Tendsto (fun k => (primorial P k)⁻¹) atTop (𝓝 0) :=
  ⟨PrimeInfinities.inv_prime_pow_cv0, inv_primorial_rec, inv_primorial_le_pow2 HP,
    inv_primorial_cv0 HP⟩

/-- `prime_vs_primorial_reciprocal` with Rocq's `Un_cv`, literally. -/
theorem prime_vs_primorial_reciprocal_coq :
    (∀ p : ℝ, 2 ≤ p → CoqReals.Un_cv (fun n : ℕ => p⁻¹ ^ n) 0)
    ∧ (∀ k, (primorial P (k + 1))⁻¹ = (primorial P k)⁻¹ * (P k)⁻¹)
    ∧ (∀ k, (primorial P k)⁻¹ ≤ (2⁻¹ : ℝ) ^ k)
    ∧ CoqReals.Un_cv (fun k => (primorial P k)⁻¹) 0 := by
  simp only [CoqReals.Un_cv_iff]; exact prime_vs_primorial_reciprocal HP

/-! ## Beyond Rocq -/

/-- `Σ_k 1/primorial k` converges, with sum at most `Σ (1/2)^k = 2`. -/
theorem hasSum_inv_primorial_le :
    Summable (fun k => (primorial P k)⁻¹) ∧ ∑' k, (primorial P k)⁻¹ ≤ 2 := by
  have hg : HasSum (fun k : ℕ => (2⁻¹ : ℝ) ^ k) 2 := by
    have := hasSum_geometric_two; simpa [one_div] using this
  have hs : Summable (fun k => (primorial P k)⁻¹) :=
    hg.summable.of_nonneg_of_le (fun k => (inv_pos.2 (primorial_pos HP k)).le)
      (inv_primorial_le_pow2 HP)
  exact ⟨hs, hg.tsum_eq ▸ hs.tsum_le_tsum (inv_primorial_le_pow2 HP) hg.summable⟩

omit HP in
/-- If `P 0 ≥ 2` and `P i ≥ 3` for `i ≥ 1`: `2 · 3^k ≤ primorial (k+1)`. -/
theorem primorial_succ_ge (H0 : 2 ≤ P 0) (H3 : ∀ i, 3 ≤ P (i + 1)) (k : ℕ) :
    2 * (3 : ℝ) ^ k ≤ primorial P (k + 1) := by
  induction k with
  | zero => simp [primorial, H0]
  | succ k ih =>
    rw [primorial, pow_succ, ← mul_assoc]
    exact mul_le_mul ih (H3 k) (by norm_num) (le_trans (by positivity) ih)

omit HP in
/-- **Breadth outruns depth** (the header's claim, not proved in Rocq): if `P 0 ≥ 2` and
`P i ≥ 3` for `i ≥ 1`, then `2^k / primorial k → 0`. -/
theorem pow2_div_primorial_tendsto_zero (H0 : 2 ≤ P 0) (H3 : ∀ i, 3 ≤ P (i + 1)) :
    Tendsto (fun k => (2 : ℝ) ^ k / primorial P k) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hpos : ∀ k, 0 < primorial P (k + 1) := fun k =>
    lt_of_lt_of_le (by positivity) (primorial_succ_ge H0 H3 k)
  have hlim : Tendsto (fun k : ℕ => ((2 : ℝ) / 3) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun k => (div_pos (by positivity) (hpos k)).le) (fun k => ?_) hlim
  show (2 : ℝ) ^ (k + 1) / primorial P (k + 1) ≤ (2 / 3) ^ k
  rw [div_le_iff₀ (hpos k)]
  calc (2 : ℝ) ^ (k + 1) = (2 / 3) ^ k * (2 * 3 ^ k) := by
        rw [div_pow]; field_simp; ring
    _ ≤ (2 / 3) ^ k * primorial P (k + 1) :=
        mul_le_mul_of_nonneg_left (primorial_succ_ge H0 H3 k) (by positivity)

end Dual

/-- At the actual primes, `primorial (k+1) = (p_k)#` (mathlib's `primorial`). -/
theorem primorial_nth_prime (k : ℕ) :
    primorial (fun i => (Nat.nth Nat.Prime i : ℝ)) (k + 1)
      = (_root_.primorial (Nat.nth Nat.Prime k) : ℕ) := by
  rw [primorial_eq_PrimeInfinities, PrimeInfinities.primorial_nth_prime]

/-- `p_i ≥ 3` for `i ≥ 1` (`p_i ≠ p_0 = 2`). -/
theorem three_le_nth_prime_succ (i : ℕ) : (3 : ℝ) ≤ (Nat.nth Nat.Prime (i + 1) : ℕ) := by
  have hp := PrimeInfinities.prime_nth_prime (i + 1)
  have hne : Nat.nth Nat.Prime (i + 1) ≠ 2 := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact fun h => by simpa using Nat.nth_injective Nat.infinite_setOf_prime h
  have := hp.two_le
  exact_mod_cast (show 3 ≤ Nat.nth Nat.Prime (i + 1) by omega)

/-- For the primes, `2^k / (p_0 ⋯ p_{k−1}) → 0`: breadth outruns the depth collapse. -/
theorem pow2_div_primorial_nth_prime_tendsto_zero :
    Tendsto (fun k => (2 : ℝ) ^ k / primorial (fun i => (Nat.nth Nat.Prime i : ℝ)) k)
      atTop (𝓝 0) :=
  pow2_div_primorial_tendsto_zero (PrimeInfinities.nth_prime_ge_two 0) three_le_nth_prime_succ

end TDLean.Spectral.PrimeReciprocalCollapse
