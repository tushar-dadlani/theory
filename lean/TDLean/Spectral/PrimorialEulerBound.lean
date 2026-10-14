/-
  TDLean.Spectral.PrimorialEulerBound

  ORACLE: spectral-theory/PrimorialEulerBound.v

  WHAT IS PROVED. For a sequence `P : ℕ → ℝ` with `i + 2 ≤ P i`, the Euler-product rungs
  `EP n = ∏_{i<n} (1 - P i^{-2})⁻¹` (`PrimorialEuler.EP`) are majorised by the telescoping
  product `M n = ∏_{i<n} (1 - (i+2)^{-2})⁻¹ = 2 - 2/(n+2)` (`M_closed`), hence `EP n ≤ 2`
  (`EP_bounded`), and, `EP` being monotone, `EP` converges (`EP_converges`).
  All 11 results are ported (`primorial_euler_converges` is the bundle).

  MATHLIB IDENTIFICATIONS.
  * Rocq's `Un_cv` is `Tendsto · atTop (𝓝 ·)` (`CoqReals.Un_cv_iff`); the limit is
    `⨆ n, EP P n` (`EP_tendsto_iSup`, monotone convergence `tendsto_atTop_ciSup`).
  * The hypothesis holds for the actual primes `P i = Nat.nth Nat.Prime i`
    (`add_two_le_nthPrime`, from `Nat.nth_prime_zero_eq_two` and strict monotonicity),
    so the Euler product over the primes at `s = 2` converges, with limit `≤ 2`
    (`EP_nthPrime_converges`).

  FINDINGS. All true as stated; nothing vacuous. Neither primality nor distinctness is used:
  any `P` with `P i ≥ i + 2` works. The limit is not identified with `ζ(2)` (Rocq does not
  claim it). Rocq's `EP_has_ub` is `has_ub` of the range of `EP`, here `BddAbove (range _)`.
  Axioms: Rocq classical Reals; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimorialEuler
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas

namespace TDLean.Spectral.PrimorialEulerBound

open Filter Topology Finset TDLean.Spectral.PrimorialEuler

/-- ORACLE: spectral-theory/PrimorialEulerBound.v : mfac. `1 / (1 - 1/(i+2)^2)`. -/
noncomputable def mfac (i : ℕ) : ℝ := (1 - (((i : ℝ) + 2) ^ 2)⁻¹)⁻¹

/-- ORACLE: spectral-theory/PrimorialEulerBound.v : M. `∏_{i<n} mfac i`. -/
noncomputable def M (n : ℕ) : ℝ := ∏ i ∈ range n, mfac i

/-- ORACLE: spectral-theory/PrimorialEulerBound.v : M_rec. -/
theorem M_rec (n : ℕ) : M (n + 1) = M n * mfac n := prod_range_succ _ _

/-- ORACLE: spectral-theory/PrimorialEulerBound.v : M_closed. `M n = 2 - 2/(n+2)`. -/
theorem M_closed (n : ℕ) : M n = 2 - 2 / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num [M]
  | succ n ih =>
    rw [M_rec, ih, mfac]
    have h : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 : (1 : ℝ) - (((n : ℝ) + 2) ^ 2)⁻¹ = ((n + 1) * (n + 3)) / ((n : ℝ) + 2) ^ 2 := by
      field_simp; ring
    rw [h1, inv_div]; push_cast
    field_simp
    ring

/-- ORACLE: spectral-theory/PrimorialEulerBound.v : M_le_2. -/
theorem M_le_2 (n : ℕ) : M n ≤ 2 := by
  rw [M_closed]
  have : 0 < 2 / ((n : ℝ) + 2) := by positivity
  linarith

variable {P : ℕ → ℝ} (HP : ∀ i : ℕ, (i : ℝ) + 2 ≤ P i)
include HP

/-- ORACLE: spectral-theory/PrimorialEulerBound.v : HP2. -/
theorem HP2 (i : ℕ) : 2 ≤ P i := by have := HP i; have := (i.cast_nonneg : (0 : ℝ) ≤ i); linarith

/-- ORACLE: spectral-theory/PrimorialEulerBound.v : factor_le. -/
theorem factor_le (n : ℕ) : (1 - fug P n)⁻¹ ≤ mfac n := by
  unfold mfac fug
  have ha : (2 : ℝ) ≤ n + 2 := by have := (n.cast_nonneg : (0 : ℝ) ≤ n); linarith
  have hpn := HP n
  have hsq : ((n : ℝ) + 2) ^ 2 ≤ P n ^ 2 := pow_le_pow_left₀ (by linarith) hpn 2
  have hf : (P n ^ 2)⁻¹ ≤ (((n : ℝ) + 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
  have hq : (((n : ℝ) + 2) ^ 2)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
  exact inv_anti₀ (by linarith) (by linarith)

/-- ORACLE: spectral-theory/PrimorialEulerBound.v : EP_le_M. -/
theorem EP_le_M (n : ℕ) : EP P n ≤ M n := by
  induction n with
  | zero => simp [EP, pfugs, EulerProductR.Zfactor, M]
  | succ n ih =>
    rw [EP_rec, M_rec]
    have h1 := fug_lt1 (HP2 HP) n
    exact mul_le_mul ih (factor_le HP n) (inv_nonneg.2 (by linarith))
      ((EP_pos (HP2 HP) n).le.trans ih)

/-- ORACLE: spectral-theory/PrimorialEulerBound.v : EP_bounded. `EP n ≤ 2`. -/
theorem EP_bounded (n : ℕ) : EP P n ≤ 2 := (EP_le_M HP n).trans (M_le_2 n)

/-- ORACLE: spectral-theory/PrimorialEulerBound.v : EP_has_ub. -/
theorem EP_has_ub : BddAbove (Set.range (EP P)) :=
  ⟨2, by rintro _ ⟨n, rfl⟩; exact EP_bounded HP n⟩

theorem EP_mono : Monotone (EP P) := monotone_nat_of_le_succ (EP_monotone (HP2 HP))

/-- The limit is `⨆ n, EP P n` (monotone convergence). -/
theorem EP_tendsto_iSup : Tendsto (EP P) atTop (𝓝 (⨆ n, EP P n)) :=
  tendsto_atTop_ciSup (EP_mono HP) (EP_has_ub HP)

/-- ORACLE: spectral-theory/PrimorialEulerBound.v : EP_converges. -/
theorem EP_converges : ∃ l : ℝ, Tendsto (EP P) atTop (𝓝 l) := ⟨_, EP_tendsto_iSup HP⟩

/-- ORACLE: spectral-theory/PrimorialEulerBound.v : primorial_euler_converges. The bundle. -/
theorem primorial_euler_converges :
    (∀ n, M n = 2 - 2 / ((n : ℝ) + 2)) ∧ (∀ n, EP P n ≤ M n) ∧ (∀ n, EP P n ≤ 2) ∧
      ∃ l : ℝ, Tendsto (EP P) atTop (𝓝 l) :=
  ⟨M_closed, EP_le_M HP, EP_bounded HP, EP_converges HP⟩

omit HP

/-! ## The actual primes -/

/-- `p_i ≥ i + 2` for the `i`-th prime (`p_0 = 2`). -/
theorem add_two_le_nthPrime (i : ℕ) : i + 2 ≤ nthPrime i := by
  have := nthPrime_strictMono.add_le_nat i 0
  rw [Nat.add_zero, nthPrime, Nat.nth_prime_zero_eq_two] at this; omega

/-- The hypothesis of the file holds for the actual primes. -/
theorem HP_nthPrime (i : ℕ) : (i : ℝ) + 2 ≤ (nthPrime i : ℝ) := by
  exact_mod_cast add_two_le_nthPrime i

/-- The Euler product over the primes at `s = 2`, `∏_{i<n} (1 - p_i^{-2})⁻¹`, converges, to
    a limit `≤ 2`. -/
theorem EP_nthPrime_converges :
    ∃ l : ℝ, l ≤ 2 ∧ Tendsto (EP fun i => (nthPrime i : ℝ)) atTop (𝓝 l) :=
  ⟨_, ciSup_le (EP_bounded HP_nthPrime), EP_tendsto_iSup HP_nthPrime⟩

end TDLean.Spectral.PrimorialEulerBound
