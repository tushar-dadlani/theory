/-
  TDLean.Spectral.PrimorialGrid
  ORACLE: spectral-theory/PrimorialGrid.v

  WHAT IS PROVED. For an abstract sequence `P : ℕ → ℝ` with `P i ≥ 2`, the product
  `primorial k = ∏_{i<k} P i` and `dx k = 1/primorial k` satisfy: `dx k · primorial k = 1`
  (`grid_unit`), `(dx k)ⁿ (primorial k)ⁿ = 1` (`grid_unit_n`), `dx k → 0` (`dx_cv0`, via
  `dx k ≤ 2^{−k}`), `primorial k → +∞` (`extent_cv_infty`) and `(dx k)^{n+1} = (dx k)ⁿ dx k`
  (`dx_higher_order`); bundled in `primorial_grid`. All 8 Rocq results and the definitions
  `primorial`, `dx` are ported.

  TRANSCRIPTION. `cv_infty`/`Un_cv` are `Tendsto · atTop atTop` / `Tendsto · atTop (𝓝 ·)`;
  `/ x` is `x⁻¹`; the section variables `P`, `HP` are explicit arguments.

  IDENTIFICATIONS (beyond Rocq). `primorial_eq_prod` (`∏ i ∈ range k, P i`);
  `primorial_eq_primeInfinities`: this `primorial` (multiplying on the right) equals
  `PrimeInfinities.primorial` (multiplying on the left), so at `P i = Nat.nth Nat.Prime i` it
  is mathlib's `primorial` (`primorial_nth_prime`). `dx_le_pow` is the explicit rate
  `dx k ≤ (1/2)^k`.

  FINDINGS. All true, none vacuous, but the content is far below the names. `grid_unit` and
  `grid_unit_n` are `x⁻¹ · x = 1` for `x ≠ 0`, and `dx_higher_order` is `pow_succ` (it needs
  no hypothesis on `P`). No grid, cell, measure, integral, Loeb construction or sieve
  density `φ(primorial)/primorial` is defined or proved; the header's "hyperfinite
  integration grid" reading is commentary. Primality is never used (any `P i ≥ 2`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CountTwoCollapse
import TDLean.Spectral.PrimeInfinities

namespace TDLean.Spectral.PrimorialGrid

open Finset Filter Topology

section Grid

variable (P : ℕ → ℝ)

/-- ORACLE (definition): spectral-theory/PrimorialGrid.v : primorial. -/
noncomputable def primorial : ℕ → ℝ
  | 0 => 1
  | k + 1 => primorial k * P k

/-- ORACLE (definition): spectral-theory/PrimorialGrid.v : dx. The "cell width"
`1/primorial k`. -/
noncomputable def dx (k : ℕ) : ℝ := (primorial P k)⁻¹

/-- `primorial P k = ∏ i ∈ range k, P i`. -/
theorem primorial_eq_prod (k : ℕ) : primorial P k = ∏ i ∈ range k, P i := by
  induction k with
  | zero => simp [primorial]
  | succ k ih => rw [primorial, ih, prod_range_succ]

/-- This `primorial` is `PrimeInfinities.primorial` (the two Rocq files multiply in
opposite orders). -/
theorem primorial_eq_primeInfinities (k : ℕ) :
    primorial P k = PrimeInfinities.primorial P k := by
  rw [primorial_eq_prod, PrimeInfinities.primorial_eq_prod]

/-- At the actual primes, `primorial (p_·) (k+1)` is mathlib's `primorial (p_k)`. -/
theorem primorial_nth_prime (k : ℕ) :
    primorial (fun i => (Nat.nth Nat.Prime i : ℝ)) (k + 1)
      = (_root_.primorial (Nat.nth Nat.Prime k) : ℕ) := by
  rw [primorial_eq_primeInfinities, PrimeInfinities.primorial_nth_prime]

/-- ORACLE: spectral-theory/PrimorialGrid.v : dx_higher_order.
(`pow_succ`; no hypothesis on `P` is used.) -/
theorem dx_higher_order (n k : ℕ) : dx P k ^ (n + 1) = dx P k ^ n * dx P k := pow_succ _ _

variable (HP : ∀ i, 2 ≤ P i)
include HP

/-- ORACLE: spectral-theory/PrimorialGrid.v : primorial_pos. -/
theorem primorial_pos (k : ℕ) : 0 < primorial P k := by
  induction k with
  | zero => simp [primorial]
  | succ k ih => rw [primorial]; exact mul_pos ih (by linarith [HP k])

/-- ORACLE: spectral-theory/PrimorialGrid.v : primorial_ge_pow2. -/
theorem primorial_ge_pow2 (k : ℕ) : 2 ^ k ≤ primorial P k := by
  induction k with
  | zero => simp [primorial]
  | succ k ih =>
    rw [primorial, pow_succ]
    exact mul_le_mul ih (HP k) (by norm_num) (primorial_pos P HP k).le

/-- ORACLE: spectral-theory/PrimorialGrid.v : grid_unit. `dx k · primorial k = 1`. -/
theorem grid_unit (k : ℕ) : dx P k * primorial P k = 1 :=
  inv_mul_cancel₀ (primorial_pos P HP k).ne'

/-- ORACLE: spectral-theory/PrimorialGrid.v : grid_unit_n. `(dx k)ⁿ (primorial k)ⁿ = 1`. -/
theorem grid_unit_n (n k : ℕ) : dx P k ^ n * primorial P k ^ n = 1 := by
  rw [← mul_pow, grid_unit P HP, one_pow]

/-- The explicit rate `dx k ≤ (1/2)^k`. -/
theorem dx_le_pow (k : ℕ) : dx P k ≤ 2⁻¹ ^ k := by
  rw [dx, inv_pow]
  exact inv_anti₀ (by positivity) (primorial_ge_pow2 P HP k)

/-- ORACLE: spectral-theory/PrimorialGrid.v : dx_cv0. `dx k → 0`. -/
theorem dx_cv0 : Tendsto (dx P) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    CountTwoCollapse.inv2_pow_cv0 (fun k => (inv_pos.2 (primorial_pos P HP k)).le)
    (dx_le_pow P HP)

/-- ORACLE: spectral-theory/PrimorialGrid.v : extent_cv_infty. `primorial k → +∞`. -/
theorem extent_cv_infty : Tendsto (primorial P) atTop atTop :=
  tendsto_atTop_mono (primorial_ge_pow2 P HP) CountTwoCollapse.pow2_cv_infty

/-- ORACLE: spectral-theory/PrimorialGrid.v : primorial_grid.
The conjunction of `grid_unit`, `grid_unit_n`, `dx_cv0`, `extent_cv_infty`,
`dx_higher_order`. -/
theorem primorial_grid :
    (∀ k, dx P k * primorial P k = 1)
    ∧ (∀ n k, dx P k ^ n * primorial P k ^ n = 1)
    ∧ Tendsto (dx P) atTop (𝓝 0)
    ∧ Tendsto (primorial P) atTop atTop
    ∧ (∀ n k, dx P k ^ (n + 1) = dx P k ^ n * dx P k) :=
  ⟨grid_unit P HP, grid_unit_n P HP, dx_cv0 P HP, extent_cv_infty P HP,
    dx_higher_order P⟩

end Grid

end TDLean.Spectral.PrimorialGrid
