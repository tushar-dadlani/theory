/-
  TDLean.Spectral.PrimorialEuler

  ORACLE: spectral-theory/PrimorialEuler.v

  WHAT IS PROVED. For any sequence `P : ℕ → ℝ` with `P i ≥ 2` (Rocq: "an abstract prime
  enumeration"), `fug i = 1 / P i ^ 2`, `pfugs n = [fug 0, …, fug (n-1)]`,
  `EP n = ∏_{i<n} (1 - fug i)⁻¹` (`EulerProductR.Zfactor`) and `primor n = ∏_{i<n} P i`.
  Rocq proves: the recursions `EP (n+1) = EP n · (1 - fug n)⁻¹` and
  `primor (n+1) = primor n · P n`; `0 < fug i < 1`; `EP n` is the limit of the products of
  truncated geometric sums (`EulerProductR.euler_product_R`); `EP n > 0` and `EP` is monotone.
  All 12 results are ported (`primorial_euler` is the bundle).

  MATHLIB IDENTIFICATIONS.
  * `EP n = ∏ i ∈ range n, (1 - (P i ^ 2)⁻¹)⁻¹`, `primor n = ∏ i ∈ range n, P i`
    (`EP_eq_prod`, `primor_eq_prod`).
  * For the actual primes `P i = Nat.nth Nat.Prime i`: the first `n` primes are exactly the
    primes below `p_n` (`image_nth_prime_range`), and `primor (n+1)` is mathlib's
    `primorial p_n` (`primor_nth_prime_succ`), i.e. the Rocq name is justified.

  FINDINGS. All true as stated; nothing is about ζ. Every result holds for an arbitrary
  sequence `P ≥ 2`: neither primality nor distinctness of the `P i` is used, so "Euler
  product" here means "finite product of geometric-series limits". `s` is fixed to `2`. The
  header's convergence of the tower to `ζ(2)` is explicitly out of scope in Rocq and is not
  claimed here. Rocq uses the classical Reals axioms; Lean `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.EulerProductR
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin

namespace TDLean.Spectral.PrimorialEuler

open Filter Topology Finset TDLean.Spectral.EulerProductR

/-- ORACLE: spectral-theory/PrimorialEuler.v : fold_mult_app. -/
theorem fold_mult_app (l : List ℝ) (a : ℝ) : (l ++ [a]).prod = l.prod * a := by simp

/-- ORACLE: spectral-theory/PrimorialEuler.v : Zfactor_app. -/
theorem Zfactor_app (xs : List ℝ) (y : ℝ) : Zfactor (xs ++ [y]) = Zfactor xs * (1 - y)⁻¹ := by
  simp [Zfactor]

variable (P : ℕ → ℝ)

/-- Rocq `fug i = / (P i)^2`: the fugacity of the `i`-th prime at `s = 2`. -/
noncomputable def fug (i : ℕ) : ℝ := (P i ^ 2)⁻¹

/-- Rocq `pfugs n = map fug (seq 0 n)`. -/
noncomputable def pfugs (n : ℕ) : List ℝ := (List.range n).map (fug P)

/-- Rocq `EP n = Zfactor (pfugs n)`. -/
noncomputable def EP (n : ℕ) : ℝ := Zfactor (pfugs P n)

/-- Rocq `primor n`: the product of `P 0, …, P (n-1)`. -/
noncomputable def primor (n : ℕ) : ℝ := ((List.range n).map P).prod

variable {P} (HP : ∀ i, 2 ≤ P i)
include HP

/-- ORACLE: spectral-theory/PrimorialEuler.v : fug_pos. -/
theorem fug_pos (i : ℕ) : 0 < fug P i := by
  have := HP i; unfold fug; positivity

/-- ORACLE: spectral-theory/PrimorialEuler.v : fug_lt1. -/
theorem fug_lt1 (i : ℕ) : fug P i < 1 := by
  have h := HP i; unfold fug
  apply inv_lt_one_of_one_lt₀; nlinarith

/-- ORACLE: spectral-theory/PrimorialEuler.v : pfugs_ok. -/
theorem pfugs_ok (n : ℕ) : ∀ x ∈ pfugs P n, |x| < 1 := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  rw [abs_of_pos (fug_pos HP i)]; exact fug_lt1 HP i

omit HP in
/-- ORACLE: spectral-theory/PrimorialEuler.v : pfugs_S. -/
theorem pfugs_S (n : ℕ) : pfugs P (n + 1) = pfugs P n ++ [fug P n] := by
  simp [pfugs, List.range_succ]

omit HP in
/-- ORACLE: spectral-theory/PrimorialEuler.v : EP_rec. -/
theorem EP_rec (n : ℕ) : EP P (n + 1) = EP P n * (1 - fug P n)⁻¹ := by
  rw [EP, pfugs_S, Zfactor_app]; rfl

omit HP in
/-- ORACLE: spectral-theory/PrimorialEuler.v : primor_rec. -/
theorem primor_rec (n : ℕ) : primor P (n + 1) = primor P n * P n := by
  simp [primor, List.range_succ]

/-- ORACLE: spectral-theory/PrimorialEuler.v : EP_pos. -/
theorem EP_pos (n : ℕ) : 0 < EP P n := by
  induction n with
  | zero => simp [EP, pfugs, Zfactor]
  | succ n ih =>
    rw [EP_rec]
    have := fug_lt1 HP n
    exact mul_pos ih (inv_pos.mpr (by linarith))

/-- ORACLE: spectral-theory/PrimorialEuler.v : EP_is_limit.
    Each rung is the limit of the products of truncated geometric sums. -/
theorem EP_is_limit (n : ℕ) : Tendsto (Zpartial (pfugs P n)) atTop (𝓝 (EP P n)) :=
  euler_product_R _ (pfugs_ok HP n)

/-- ORACLE: spectral-theory/PrimorialEuler.v : EP_monotone. -/
theorem EP_monotone (n : ℕ) : EP P n ≤ EP P (n + 1) := by
  rw [EP_rec]
  have h1 := fug_pos HP n
  have h2 := fug_lt1 HP n
  have hge : 1 ≤ (1 - fug P n)⁻¹ := one_le_inv₀ (by linarith) |>.mpr (by linarith)
  have := EP_pos HP n
  nlinarith

/-- ORACLE: spectral-theory/PrimorialEuler.v : primorial_euler. The bundle. -/
theorem primorial_euler :
    (∀ n, EP P (n + 1) = EP P n * (1 - fug P n)⁻¹)
    ∧ (∀ n, primor P (n + 1) = primor P n * P n)
    ∧ (∀ n, Tendsto (Zpartial (pfugs P n)) atTop (𝓝 (EP P n)))
    ∧ (∀ n, 0 < EP P n)
    ∧ (∀ n, EP P n ≤ EP P (n + 1)) :=
  ⟨EP_rec, primor_rec, EP_is_limit HP, EP_pos HP, EP_monotone HP⟩

omit HP

/-! ## Finset forms and the actual primes -/

/-- `EP n = ∏_{i<n} (1 - P i^{-2})⁻¹`. -/
theorem EP_eq_prod (n : ℕ) : EP P n = ∏ i ∈ range n, (1 - (P i ^ 2)⁻¹)⁻¹ := by
  induction n with
  | zero => simp [EP, pfugs, Zfactor]
  | succ n ih => rw [EP_rec, ih, prod_range_succ]; rfl

/-- `primor n = ∏_{i<n} P i`. -/
theorem primor_eq_prod (n : ℕ) : primor P n = ∏ i ∈ range n, P i := by
  induction n with
  | zero => simp [primor]
  | succ n ih => rw [primor_rec, ih, prod_range_succ]

/-- The `i`-th prime `p_i` (`p_0 = 2`). -/
noncomputable abbrev nthPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

theorem nthPrime_strictMono : StrictMono nthPrime := Nat.nth_strictMono Nat.infinite_setOf_prime

/-- The first `n` primes are exactly the primes below `p_n`. -/
theorem image_nth_prime_range (n : ℕ) :
    (range n).image nthPrime = (range (nthPrime n)).filter Nat.Prime := by
  ext x
  simp only [mem_image, mem_range, mem_filter]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨nthPrime_strictMono hi, Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i⟩
  · rintro ⟨hx, hp⟩
    refine ⟨Nat.count Nat.Prime x, ?_, Nat.nth_count hp⟩
    rw [← nthPrime_strictMono.lt_iff_lt, nthPrime, Nat.nth_count hp]; exact hx

/-- With `P` the actual primes, `primor (n+1) = primorial p_n` (mathlib's `primorial`). -/
theorem primor_nth_prime_succ (n : ℕ) :
    primor (fun i => (nthPrime i : ℝ)) (n + 1) = (primorial (nthPrime n) : ℝ) := by
  rw [primor_eq_prod, primorial]
  push_cast
  rw [← prod_image (f := fun p : ℕ => (p : ℝ)) (fun a _ b _ h => nthPrime_strictMono.injective h),
    image_nth_prime_range]
  congr 1
  ext x
  simp only [mem_filter, mem_range, and_congr_left_iff]
  intro hp
  obtain ⟨c, rfl⟩ : ∃ c, x = nthPrime c := ⟨_, (Nat.nth_count hp).symm⟩
  simp only [nthPrime_strictMono.lt_iff_lt, Nat.lt_succ_iff, nthPrime_strictMono.le_iff_le]

end TDLean.Spectral.PrimorialEuler
