/-
  TDLean.Spectral.PrimorialRiemann

  ORACLE: spectral-theory/PrimorialRiemann.v

  WHAT IS PROVED. All eleven Rocq results, over mathlib. The left Riemann sum
  `Rsum f N = N⁻¹ Σ_{j<N} f (j/N)` of `f(x) = x` is `(N - 1)/(2N)` (`Rsum_id_val`), and
  `∫ x in 0..1, x = 1/2` (`int_id_val`). For any `Q : ℕ → ℕ` with `Q i ≥ 2`, the product
  `nprimorial k = Π_{i<k} Q i` is at least `2^k` and tends to `∞`, and
  `riemann_grid_id`: `Rsum id (nprimorial k) → ∫ x in 0..1, x` as `k → ∞`. Supporting:
  `sum_scal`, `gauss_sum2`, `gauss_sum` (Gauss's sum), `cont_id`, `dhalf_sq` (derivative of
  `t²/2`), `pow2_gt_lin` (`k + 1 ≤ 2^k`).

  EXACTLY WHAT THIS IS. One Riemann sum, of the single function `x ↦ x` on `[0, 1]`, along
  one particular sequence of grid sizes. It says nothing about primes beyond `Q i ≥ 2` (any
  sequence of integers `≥ 2` works, and so does any grid size tending to infinity:
  `Rsum_id_tendsto`), nothing about ζ, and nothing about the Riemann hypothesis; "Riemann"
  in the file name refers to the Riemann integral. With `Q = kth_prime`, `nprimorial (k+1)`
  is `PrimorialSpectralTheory.primorial k` (`nprimorial_kth_prime`).

  MATHLIB IDENTIFICATION. `sum_f_R0 f m = Σ_{i<m+1} f i` (`CoqReals.sum_f_R0_eq`),
  `Un_cv` = `Tendsto … (𝓝 l)`, `cv_infty` = `Tendsto … atTop`, `RiemannInt` = interval
  integral (DICTIONARY). `gauss_sum` is `Finset.sum_range_id_mul_two`; `int_id_val` is
  `integral_id`; `Rsum_eq` rewrites the Rocq `sum_f_R0 … (pred N)` as a `range N` sum (both
  are `0` at `N = 0`).

  FINDINGS. All eleven true; none vacuous. `riemann_grid_id_coq` and `int_id_val_coq` state
  the results with Rocq's Riemann integral for every integrability witness. Lean:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ContinuousCoV
import TDLean.Spectral.RiemannInt
import TDLean.Spectral.PrimorialSpectralTheory
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace TDLean.Spectral.PrimorialRiemann

open Finset Filter Topology TDLean.Spectral.CoqReals

/-- ORACLE: spectral-theory/PrimorialRiemann.v : sum_scal. -/
theorem sum_scal (f : ℕ → ℝ) (a : ℝ) (m : ℕ) :
    ∑ j ∈ range (m + 1), a * f j = a * ∑ j ∈ range (m + 1), f j := (mul_sum _ _ _).symm

/-- ORACLE: spectral-theory/PrimorialRiemann.v : gauss_sum2. -/
theorem gauss_sum2 (m : ℕ) : 2 * ∑ j ∈ range (m + 1), (j : ℝ) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- ORACLE: spectral-theory/PrimorialRiemann.v : gauss_sum. -/
theorem gauss_sum (m : ℕ) : ∑ j ∈ range (m + 1), (j : ℝ) = m * (m + 1) / 2 := by
  have := gauss_sum2 m; linarith

/-- Rocq `Rsum f N = / INR N * sum_f_R0 (fun j => f (INR j / INR N)) (pred N)`. -/
noncomputable def Rsum (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * sum_f_R0 (fun j => f (j / N)) (N - 1)

/-- `Rsum` as a `range N` sum (also at `N = 0`, where both are `0`). -/
theorem Rsum_eq (f : ℝ → ℝ) (N : ℕ) : Rsum f N = (N : ℝ)⁻¹ * ∑ j ∈ range N, f (j / N) := by
  rcases N with _ | N
  · simp [Rsum]
  · simp [Rsum, sum_f_R0_eq]

/-- ORACLE: spectral-theory/PrimorialRiemann.v : Rsum_id_val. -/
theorem Rsum_id_val (N : ℕ) (hN : 1 ≤ N) : Rsum (fun x => x) N = (N - 1) / (2 * N) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [Rsum_eq]
  have hN0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv, ← sum_mul]
  have h := gauss_sum2 m
  rcases m with _ | m
  · simp
  · rw [sum_range_succ] at h ⊢
    field_simp
    push_cast at h ⊢
    nlinarith [h]

/-- ORACLE: spectral-theory/PrimorialRiemann.v : cont_id. -/
theorem cont_id (x : ℝ) : ContinuousAt (fun t : ℝ => t) x := continuousAt_id

/-- ORACLE: spectral-theory/PrimorialRiemann.v : dhalf_sq. -/
theorem dhalf_sq (x : ℝ) : HasDerivAt (fun t : ℝ => 2⁻¹ * (t * t)) x x := by
  have h := ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (2⁻¹ : ℝ)
  convert h using 1
  simp; ring

/-- ORACLE: spectral-theory/PrimorialRiemann.v : int_id_val. `∫₀¹ x dx = 1/2`. -/
theorem int_id_val : ∫ x in (0 : ℝ)..1, x = 2⁻¹ := by
  rw [integral_id]; norm_num

/-- `int_id_val` with Rocq's Riemann integral, for every integrability witness. -/
theorem int_id_val_coq (pr : TDLean.Spectral.RiemannInt.Riemann_integrable (fun x => x) 0 1) :
    TDLean.Spectral.RiemannInt.RiemannInt pr = 2⁻¹ := by
  rw [TDLean.Spectral.RiemannInt.RiemannInt_eq]; exact int_id_val

/-- Any grid size tending to infinity: `Rsum id N → 1/2`. -/
theorem Rsum_id_tendsto (u : ℕ → ℕ) (hu : Tendsto (fun k => (u k : ℝ)) atTop atTop) :
    Tendsto (fun k => Rsum (fun x => x) (u k)) atTop (𝓝 2⁻¹) := by
  have hev : ∀ᶠ k in atTop, Rsum (fun x => x) (u k) = 2⁻¹ - 2⁻¹ * (u k : ℝ)⁻¹ := by
    filter_upwards [hu.eventually_ge_atTop 1] with k hk
    have h1 : 1 ≤ u k := by exact_mod_cast hk
    rw [Rsum_id_val _ h1]
    have : (u k : ℝ) ≠ 0 := by positivity
    field_simp
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have := (hu.inv_tendsto_atTop).const_mul (2⁻¹ : ℝ)
  simpa using (tendsto_const_nhds (x := (2⁻¹ : ℝ))).sub this

section Grid

variable (Q : ℕ → ℕ)

/-- Rocq `nprimorial k = Π_{i<k} Q i`. -/
def nprimorial : ℕ → ℕ
  | 0 => 1
  | k + 1 => nprimorial k * Q k

/-- ORACLE: spectral-theory/PrimorialRiemann.v : nprimorial_ge_pow2. -/
theorem nprimorial_ge_pow2 (HQ : ∀ i, 2 ≤ Q i) (k : ℕ) : 2 ^ k ≤ nprimorial Q k := by
  induction k with
  | zero => simp [nprimorial]
  | succ k ih => rw [pow_succ, nprimorial]; exact Nat.mul_le_mul ih (HQ k)

/-- ORACLE: spectral-theory/PrimorialRiemann.v : pow2_gt_lin. -/
theorem pow2_gt_lin (k : ℕ) : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self

/-- ORACLE: spectral-theory/PrimorialRiemann.v : nprimorial_cv_infty. -/
theorem nprimorial_cv_infty (HQ : ∀ i, 2 ≤ Q i) :
    Tendsto (fun k => (nprimorial Q k : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast (Nat.le_succ k).trans ((pow2_gt_lin k).trans (nprimorial_ge_pow2 Q HQ k))

/-- ORACLE: spectral-theory/PrimorialRiemann.v : riemann_grid_id. The left Riemann sums of
`x ↦ x` on the grids of size `nprimorial k` converge to `∫₀¹ x dx`. -/
theorem riemann_grid_id (HQ : ∀ i, 2 ≤ Q i) :
    Tendsto (fun k => Rsum (fun x => x) (nprimorial Q k)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, x)) := by
  rw [int_id_val]; exact Rsum_id_tendsto _ (nprimorial_cv_infty Q HQ)

/-- `riemann_grid_id` in Rocq's vocabulary (`Un_cv`, `RiemannInt` with any witness). -/
theorem riemann_grid_id_coq (HQ : ∀ i, 2 ≤ Q i)
    (pr : TDLean.Spectral.RiemannInt.Riemann_integrable (fun x => x) 0 1) :
    Un_cv (fun k => Rsum (fun x => x) (nprimorial Q k))
      (TDLean.Spectral.RiemannInt.RiemannInt pr) := by
  rw [Un_cv_iff, TDLean.Spectral.RiemannInt.RiemannInt_eq]; exact riemann_grid_id Q HQ

end Grid

/-- With the actual primes, the grid sizes are the primorials `2, 6, 30, …`. -/
theorem nprimorial_kth_prime (k : ℕ) :
    nprimorial PrimorialSpectralTheory.kth_prime (k + 1) = PrimorialSpectralTheory.primorial k := by
  induction k with
  | zero => decide
  | succ k ih => rw [nprimorial, ih]; rfl

end TDLean.Spectral.PrimorialRiemann
