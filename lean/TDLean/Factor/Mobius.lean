/-
  TDLean.Factor.Mobius -- **the Möbius function through the INF monoid**.

  `INF = {I, N, F}` (`TDLean.NumberTheory.Sym3`): `I` the identity, `N·N = I`, `F` absorbing. Each
  exponent of a factorisation graph gets its INF symbol (`symOf`: `0 ↦ I`, `1 ↦ N`, `≥ 2 ↦ F`), the
  graph's symbol is their product (`muSym`), and `μ(g) = val (muSym g)` with `val : I ↦ 1, N ↦ −1, F ↦ 0`.

  * `op_*`, `val_op`: INF is a commutative monoid and `val` is multiplicative (by cases, choice-free).
  * `mu_one`, `mu_prime`, `mu_prime_pow`: `μ(1) = 1`, `μ(pᵢ) = −1`, `μ(pᵢ^k) = 0` for `k ≥ 2`.
  * `mu_mul_disjoint`: `μ(ab) = μ(a)μ(b)` for disjoint supports.
  * `mu_eq_zero_iff`: `μ(g) = 0 ↔ ∃ i, 2 ≤ gᵢ`, i.e. iff `g` is not squarefree.
  * `muNat n = μ(ofNat n)` on positive integers; `muNat_mul`: multiplicative for coprime arguments.

  INF classifies exponents at primes that are already given. It does not produce the primes, and it
  sees no sizes; the analytic content of `μ` (e.g. partial sums) depends on the enumeration `i ↦ pᵢ`.

  Everything except `muNat_prime` and `muNat_prime_pow` (stated over Mathlib's `Nat.Prime`) is in
  `TDLean.Factor.MobiusCore` (no Mathlib), under the same names.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Factor.MobiusCore
import TDLean.Factor.Reflection
import TDLean.NumberTheory.Symbols

namespace TDLean.Factor

open TDLean.NumberTheory

open INF

namespace FactorGraph

/-- **`μ(p) = −1`** for every prime `p`. -/
theorem muNat_prime {p : Nat} (hp : p.Prime) : muNat p = -1 := by
  unfold muNat
  rw [← primeIdx_spec hp, ← Nat.pow_one (nthPrime (primeIdx p)), ofNat_prime_pow]
  exact mu_prime _

/-- **`μ(p^k) = 0`** for every prime `p` and `k ≥ 2`. -/
theorem muNat_prime_pow {p k : Nat} (hp : p.Prime) (hk : 2 ≤ k) : muNat (p ^ k) = 0 := by
  unfold muNat
  rw [← primeIdx_spec hp, ofNat_prime_pow]
  exact mu_prime_pow _ hk

end FactorGraph

end TDLean.Factor
