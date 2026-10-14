/-
  TDLean.Spectral.DirichletDivisor

  ORACLE: spectral-theory/DirichletDivisor.v

  WHAT IS PROVED. The divisor functions as Dirichlet convolutions (`DirichletConv.dconv`):
  `τ = 1 ∗ 1` (`dtau`), `σ = id ∗ 1` (`dsigma`), `σ_k = id_k ∗ 1` (`dsigmak`), with
  `id_k n = n^k` (`didk`). `id_k` is multiplicative (`didk_mult`); `τ`, `σ`, `σ_k` are
  multiplicative (`dtau_mult`, `dsigma_mult`, `dsigmak_mult`, from `DirichletMult.dconv_mult`);
  their divisor-sum values: `τ(n) = #divisors n`, `σ(n) = Σ_{d ∣ n} d`, `σ_k(n) = Σ_{d ∣ n} d^k`
  (`dtau_as_div`, `dsigma_as_div`, `dsigmak_as_div`); the helper `sumf_ones`. All 8 Rocq
  results are ported.

  MATHLIB IDENTIFICATIONS.
  * `dsigmak_eq_sigma`: `dsigmak k n = σ k n` (mathlib `ArithmeticFunction.sigma`), for every
    `n` (both are `0` at `n = 0`); `toAF_dsigmak : toAF (dsigmak k) = ↑(σ k)`. Hence
    `dsigma = σ 1` and `dtau = σ 0 = #n.divisors` (`dsigma_eq_sigma_one`, `dtau_eq_sigma_zero`,
    `dtau_eq_card_divisors`).
  * `didk_eq_pow`: `toAF (didk k) = ↑(pow k)` for `k ≥ 1` (mathlib `ArithmeticFunction.pow`;
    at `k = 0` mathlib sets `pow 0 0 = 0` while `didk 0 0 = 1`, and `toAF` erases the
    difference, so the identification holds for every `k`).
  * The multiplicativity results are `ArithmeticFunction.isMultiplicative_sigma` through
    `DirichletMult.multiplicative_iff_isMultiplicative` (`dsigmak_mult_mathlib`).

  FINDINGS. All true as stated; nothing vacuous. The hypothesis `1 ≤ n` in the `_as_div`
  results is unnecessary (both sides vanish at `n = 0`; proved without it). Rocq
  "axiom-free"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletMult
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace TDLean.Spectral.DirichletDivisor

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open TDLean.Spectral.HopfGroupTensor (sumf sumf_eq sumf_ext)
open TDLean.Spectral.Totient (divisors divisors_nodup)
open TDLean.Spectral.DirichletConv (dconv done did toAF toAF_apply_of_pos toAF_dconv
  toAF_done dconv_as_div dconv_eq_sum_divisors)
open TDLean.Spectral.DirichletMult (multiplicative multiplicative_iff_isMultiplicative
  dconv_mult done_mult did_mult)

/-! ## `id_k`, `τ`, `σ`, `σ_k` -/

/-- ORACLE (definition): spectral-theory/DirichletDivisor.v : didk. `id_k n = n^k`. -/
def didk (k : ℕ) : ℕ → ℤ := fun n => ((n ^ k : ℕ) : ℤ)

/-- ORACLE (definition): spectral-theory/DirichletDivisor.v : dtau. `τ = 1 ∗ 1`. -/
def dtau : ℕ → ℤ := dconv done done

/-- ORACLE (definition): spectral-theory/DirichletDivisor.v : dsigma. `σ = id ∗ 1`. -/
def dsigma : ℕ → ℤ := dconv did done

/-- ORACLE (definition): spectral-theory/DirichletDivisor.v : dsigmak. `σ_k = id_k ∗ 1`. -/
def dsigmak (k : ℕ) : ℕ → ℤ := dconv (didk k) done

/-- ORACLE: spectral-theory/DirichletDivisor.v : didk_mult. `id_k` is multiplicative. -/
theorem didk_mult (k : ℕ) : multiplicative (didk k) :=
  ⟨by simp [didk], fun m n _ _ _ => by simp [didk, Nat.mul_pow]⟩

/-! ## Multiplicativity -/

/-- ORACLE: spectral-theory/DirichletDivisor.v : dtau_mult. `τ` is multiplicative. -/
theorem dtau_mult : multiplicative dtau := dconv_mult _ _ done_mult done_mult

/-- ORACLE: spectral-theory/DirichletDivisor.v : dsigma_mult. `σ` is multiplicative. -/
theorem dsigma_mult : multiplicative dsigma := dconv_mult _ _ did_mult done_mult

/-- ORACLE: spectral-theory/DirichletDivisor.v : dsigmak_mult. `σ_k` is multiplicative. -/
theorem dsigmak_mult (k : ℕ) : multiplicative (dsigmak k) :=
  dconv_mult _ _ (didk_mult k) done_mult

/-! ## Divisor-sum values -/

/-- ORACLE: spectral-theory/DirichletDivisor.v : sumf_ones. -/
theorem sumf_ones {T : Type*} (l : List T) : sumf l (fun _ => 1) = (l.length : ℤ) := by
  rw [sumf_eq]; simp

/-- ORACLE: spectral-theory/DirichletDivisor.v : dtau_as_div.
`τ(n)` is the number of divisors of `n` (the hypothesis `1 ≤ n` is not needed). -/
theorem dtau_as_div (n : ℕ) (_hn : 1 ≤ n) : dtau n = ((divisors n).length : ℤ) := by
  rw [dtau, dconv_as_div, ← sumf_ones]
  exact sumf_ext _ _ _ fun _ _ => by simp [done]

/-- ORACLE: spectral-theory/DirichletDivisor.v : dsigma_as_div. `σ(n) = Σ_{d ∣ n} d`. -/
theorem dsigma_as_div (n : ℕ) (_hn : 1 ≤ n) :
    dsigma n = sumf (divisors n) (fun d => (d : ℤ)) := by
  rw [dsigma, dconv_as_div]
  exact sumf_ext _ _ _ fun _ _ => by simp [did, done]

/-- ORACLE: spectral-theory/DirichletDivisor.v : dsigmak_as_div. `σ_k(n) = Σ_{d ∣ n} d^k`. -/
theorem dsigmak_as_div (k n : ℕ) (_hn : 1 ≤ n) :
    dsigmak k n = sumf (divisors n) (fun d => ((d ^ k : ℕ) : ℤ)) := by
  rw [dsigmak, dconv_as_div]
  exact sumf_ext _ _ _ fun _ _ => by simp [didk, done]

/-! ## Mathlib identifications -/

/-- **Bridge**: Rocq's `σ_k` is mathlib's `ArithmeticFunction.sigma k`, at every `n`. -/
theorem dsigmak_eq_sigma (k n : ℕ) : dsigmak k n = (σ k n : ℤ) := by
  rw [dsigmak, dconv_eq_sum_divisors, sigma_apply]
  push_cast
  exact Finset.sum_congr rfl fun d _ => by simp [didk, done]

/-- `dsigma = σ 1`. -/
theorem dsigma_eq_sigma_one (n : ℕ) : dsigma n = (σ 1 n : ℤ) := by
  rw [← dsigmak_eq_sigma, dsigmak, dsigma]
  congr 1; funext d; simp [didk, did]

/-- `dtau = σ 0`. -/
theorem dtau_eq_sigma_zero (n : ℕ) : dtau n = (σ 0 n : ℤ) := by
  rw [← dsigmak_eq_sigma, dsigmak, dtau]
  congr 1

/-- `τ(n) = #(Nat.divisors n)`, for every `n`. -/
theorem dtau_eq_card_divisors (n : ℕ) : dtau n = (n.divisors.card : ℤ) := by
  rw [dtau_eq_sigma_zero, sigma_zero_apply]

/-- `toAF (dsigmak k)` is mathlib's `σ k` as an arithmetic function over `ℤ`. -/
theorem toAF_dsigmak (k : ℕ) : toAF (dsigmak k) = ((σ k : ArithmeticFunction ℕ) :
    ArithmeticFunction ℤ) := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [toAF_apply_of_pos _ hn, dsigmak_eq_sigma, natCoe_apply]

/-- `toAF (didk k)` is mathlib's `pow k` (for every `k`, including `k = 0`). -/
theorem didk_eq_pow (k : ℕ) : toAF (didk k) = ((pow k : ArithmeticFunction ℕ) :
    ArithmeticFunction ℤ) := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [toAF_apply_of_pos _ hn, natCoe_apply, pow_apply]
    simp [didk, hn.ne']

/-- `dsigmak_mult` is mathlib's `isMultiplicative_sigma`, through the bridge. -/
theorem dsigmak_mult_mathlib (k : ℕ) : multiplicative (dsigmak k) := by
  rw [multiplicative_iff_isMultiplicative, toAF_dsigmak]
  exact isMultiplicative_sigma.natCast

end TDLean.Spectral.DirichletDivisor
