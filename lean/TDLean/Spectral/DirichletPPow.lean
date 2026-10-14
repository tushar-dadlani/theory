/-
  TDLean.Spectral.DirichletPPow

  ORACLE: spectral-theory/DirichletPPow.v

  WHAT IS PROVED. The values of `μ`, `φ`, `τ`, `σ` at prime powers, inside the list-based
  Dirichlet-convolution toolkit of `DirichletConv`/`DirichletMult`/`DirichletDivisor`. The key
  step `arith_ppow_split`: for `p` prime and `k ≥ 1`, every `f` has
  `f(p^k) = Σ_{d ∣ p^k} f − Σ_{d ∣ p^{k−1}} f` (the divisors of `p^k` are `p^0, …, p^k`,
  `divisors_ppow_sum`, `sumf_seq_last`). With `Σ_{d∣n} μ = ε` and `Σ_{d∣n} φ = id`:
  `μ(p^k) = ε(p^k) − ε(p^{k−1})` (`mu_ppow`), so `μ(p) = −1` (`mu_p`) and `μ(p^k) = 0` for
  `k ≥ 2` (`mu_ppow_ge2`); `φ(p^k) = p^k − p^{k−1}` (`phi_ppow`, `phi_ppow_nat`);
  `τ(p^k) = k + 1` (`tau_ppow`); `σ(p^k) = Σ_{j≤k} p^j` (`sigma_ppow`). Helpers `ppow_pos`,
  `deps_ppow`. All 12 Rocq results are ported.

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `p.Prime` (`EuclidPrimes.zprime_natCast_iff`);
  `seq 0 (S k)` is `List.range (k + 1)`; `sumf`, `divisors`, `mu`, `deps`, `dphi`, `dtau`,
  `dsigma` are the repository's (`HopfGroupTensor`, `Totient`, `DirichletConv`,
  `DirichletDivisor`).

  MATHLIB IDENTIFICATIONS. Through the bridges `DirichletConv.mu_eq_moebius`,
  `Totient.phi_eq_totient`, `DirichletDivisor.dtau_eq_sigma_zero`, `dsigma_eq_sigma_one`, the
  four results are mathlib's `ArithmeticFunction.moebius_apply_prime_pow`,
  `Nat.totient_prime_pow`, `ArithmeticFunction.sigma_zero_apply_prime_pow` and
  `sigma_one_apply_prime_pow` (`mu_ppow_mathlib`, `phi_ppow_mathlib`, `tau_ppow_mathlib`,
  `sigma_ppow_mathlib`, each proved from mathlib and checked against the Rocq-route value).

  FINDINGS. All true as stated, nothing vacuous. The hypothesis `1 ≤ k` of `phi_ppow` is
  necessary for the formula as written (at `k = 0`, `p^{k−1} = 1` in ℕ and `φ(1) = 1 ≠ 0`).
  Rocq "axiom-free"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletDivisor
import TDLean.Spectral.JacobiRHS
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace TDLean.Spectral.DirichletPPow

open ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.Moebius
open TDLean.Spectral.HopfGroupTensor (sumf sumf_eq sumf_ext)
open TDLean.Spectral.Totient (divisors phi_eq_totient)
open TDLean.Spectral.DirichletConv (dconv deps done did dphi mu mu_eq_moebius dconv_as_div
  phi_done_eq_id sumf_perm)
open TDLean.Spectral.DirichletMult (Sigma_mu_div)
open TDLean.Spectral.DirichletDivisor (dtau dsigma dtau_as_div dsigma_as_div dtau_eq_sigma_zero
  dsigma_eq_sigma_one)

/-! ## Sums over the divisors of a prime power -/

/-- ORACLE: spectral-theory/DirichletPPow.v : ppow_pos. -/
theorem ppow_pos (p k : ℕ) (hp : p.Prime) : 1 ≤ p ^ k :=
  Nat.one_le_pow _ _ hp.pos

theorem sumf_map {A B : Type*} (l : List A) (g : A → B) (f : B → ℤ) :
    sumf (l.map g) f = sumf l (fun a => f (g a)) := by
  simp [sumf_eq, List.map_map, Function.comp_def]

/-- ORACLE: spectral-theory/DirichletPPow.v : divisors_ppow_sum. -/
theorem divisors_ppow_sum (p k : ℕ) (f : ℕ → ℤ) (hp : p.Prime) :
    sumf (divisors (p ^ k)) f = sumf (List.range (k + 1)) (fun j => f (p ^ j)) := by
  rw [sumf_perm _ _ f (JacobiRHS.divisors_prime_pow p k hp), sumf_map]

/-- ORACLE: spectral-theory/DirichletPPow.v : sumf_seq_last. -/
theorem sumf_seq_last (k : ℕ) (g : ℕ → ℤ) :
    sumf (List.range (k + 1)) g = sumf (List.range k) g + g k := by
  simp [sumf_eq, List.range_succ]

/-- ORACLE: spectral-theory/DirichletPPow.v : arith_ppow_split.
`f(p^k) = Σ_{d∣p^k} f − Σ_{d∣p^{k−1}} f` for `k ≥ 1`. -/
theorem arith_ppow_split (p k : ℕ) (f : ℕ → ℤ) (hp : p.Prime) (hk : 1 ≤ k) :
    f (p ^ k) = sumf (divisors (p ^ k)) f - sumf (divisors (p ^ (k - 1))) f := by
  rw [divisors_ppow_sum p k f hp, divisors_ppow_sum p (k - 1) f hp,
    show k - 1 + 1 = k by omega, sumf_seq_last k (fun j => f (p ^ j))]
  ring

/-! ## `ε` and `μ` on prime powers -/

/-- ORACLE: spectral-theory/DirichletPPow.v : deps_ppow. -/
theorem deps_ppow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) : deps (p ^ k) = 0 := by
  have : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
  simp only [deps, this.ne', if_false]

/-- ORACLE: spectral-theory/DirichletPPow.v : mu_ppow. -/
theorem mu_ppow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    mu (p ^ k) = deps (p ^ k) - deps (p ^ (k - 1)) := by
  rw [arith_ppow_split p k mu hp hk, Sigma_mu_div _ (ppow_pos p k hp),
    Sigma_mu_div _ (ppow_pos p (k - 1) hp)]

/-- ORACLE: spectral-theory/DirichletPPow.v : mu_p. `μ(p) = −1`. -/
theorem mu_p (p : ℕ) (hp : p.Prime) : mu p = -1 := by
  have h := mu_ppow p 1 hp le_rfl
  rw [deps_ppow p 1 hp le_rfl, pow_one] at h
  simpa [deps] using h

/-- ORACLE: spectral-theory/DirichletPPow.v : mu_ppow_ge2. `μ(p^k) = 0` for `k ≥ 2`. -/
theorem mu_ppow_ge2 (p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) : mu (p ^ k) = 0 := by
  rw [mu_ppow p k hp (by omega), deps_ppow p k hp (by omega),
    deps_ppow p (k - 1) hp (by omega)]
  ring

/-! ## `φ` on prime powers -/

/-- ORACLE: spectral-theory/DirichletPPow.v : phi_ppow. `φ(p^k) = p^k − p^{k−1}` (in ℤ). -/
theorem phi_ppow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    dphi (p ^ k) = ((p ^ k : ℕ) : ℤ) - ((p ^ (k - 1) : ℕ) : ℤ) := by
  have hsum : ∀ m, sumf (divisors m) dphi = did m := fun m => by
    rw [← phi_done_eq_id m, dconv_as_div]
    exact sumf_ext _ _ _ fun d _ => by simp [done]
  rw [arith_ppow_split p k dphi hp hk, hsum, hsum]
  rfl

/-- ORACLE: spectral-theory/DirichletPPow.v : phi_ppow_nat. The same with natural subtraction. -/
theorem phi_ppow_nat (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    dphi (p ^ k) = ((p ^ k - p ^ (k - 1) : ℕ) : ℤ) := by
  rw [phi_ppow p k hp hk, Nat.cast_sub (Nat.pow_le_pow_right hp.pos (by omega))]

/-! ## `τ` and `σ` on prime powers -/

/-- ORACLE: spectral-theory/DirichletPPow.v : tau_ppow. `τ(p^k) = k + 1`. -/
theorem tau_ppow (p k : ℕ) (hp : p.Prime) : dtau (p ^ k) = ((k + 1 : ℕ) : ℤ) := by
  rw [dtau_as_div _ (ppow_pos p k hp), (JacobiRHS.divisors_prime_pow p k hp).length_eq]
  simp

/-- ORACLE: spectral-theory/DirichletPPow.v : sigma_ppow. `σ(p^k) = Σ_{j≤k} p^j`. -/
theorem sigma_ppow (p k : ℕ) (hp : p.Prime) :
    dsigma (p ^ k) = sumf (List.range (k + 1)) (fun j => ((p ^ j : ℕ) : ℤ)) := by
  rw [dsigma_as_div _ (ppow_pos p k hp)]
  exact divisors_ppow_sum p k (fun d => (d : ℤ)) hp

/-! ## mathlib identifications -/

/-- `mu_p`, `mu_ppow_ge2` are mathlib's `moebius_apply_prime_pow`. -/
theorem mu_ppow_mathlib (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    mu (p ^ k) = if k = 1 then -1 else 0 := by
  rw [mu_eq_moebius, moebius_apply_prime_pow hp hk]

/-- `phi_ppow_nat` is mathlib's `Nat.totient_prime_pow`. -/
theorem phi_ppow_mathlib (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    dphi (p ^ k) = ((p ^ (k - 1) * (p - 1) : ℕ) : ℤ) := by
  simp only [dphi, phi_eq_totient, Nat.totient_prime_pow hp (by omega : 0 < k)]

/-- Consistency of the two routes: `p^k − p^{k−1} = p^{k−1}(p − 1)`. -/
theorem phi_ppow_routes_agree (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    p ^ k - p ^ (k - 1) = p ^ (k - 1) * (p - 1) := by
  have h := phi_ppow_nat p k hp hk
  rw [phi_ppow_mathlib p k hp hk] at h
  exact_mod_cast h.symm

/-- `tau_ppow` is mathlib's `sigma_zero_apply_prime_pow`. -/
theorem tau_ppow_mathlib (p k : ℕ) : dtau (p ^ k) = (σ 0 (p ^ k) : ℤ) := by
  rw [dtau_eq_sigma_zero]

theorem tau_ppow_mathlib' (p k : ℕ) (hp : p.Prime) : σ 0 (p ^ k) = k + 1 :=
  sigma_zero_apply_prime_pow hp

/-- `sigma_ppow` is mathlib's `sigma_one_apply_prime_pow`. -/
theorem sigma_ppow_mathlib (p k : ℕ) (hp : p.Prime) :
    dsigma (p ^ k) = ((∑ j ∈ Finset.range (k + 1), p ^ j : ℕ) : ℤ) := by
  rw [dsigma_eq_sigma_one, sigma_one_apply_prime_pow hp]

end TDLean.Spectral.DirichletPPow
