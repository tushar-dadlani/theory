/-
  TDLean.Spectral.LadderOps

  ORACLE: spectral-theory/LadderOps.v

  What the Rocq file proves (over `Q`, setoid `==`). On occupation numbers `k : nat`,
  `create k = k+1`, `annihilate k = k-1` (truncated), `number k = k`; on monomial
  coefficients, `Dx x k = k · x^(k-1)` and `Nx x k = k · x^k`. Results:
  `annihilate_create`, `annihilate_vacuum`, `number_id`, `create_mult` (`x^(k+1) = x·x^k`),
  `injSk`, `MD` (`x · Dx x k = Nx x k`), `weyl` (`Dx x (k+1) - x · Dx x k = x^k`),
  `deriv_number` (`x · dsum x K = nsum x K`, with `dsum x K = ∑_{k<K} Dx x k`,
  `nsum x K = ∑_{k<K} Nx x k`) and the conjunction `ladder_ops`. All 9 results are ported.

  Port. `qpow`, `qsum` are reused from `TDLean.Spectral.PrimonGas` (`qpow x k = x ^ k`,
  `qsum = List.sum`); `Qeq` becomes `=` on mathlib's `ℚ`.

  mathlib identifications.
  * `Dx x k` is the formal derivative evaluated at `x`:
    `Dx_eq_eval_derivative : Dx x k = (derivative (X ^ k : ℚ[X])).eval x`, and
    `dsum_eq_eval_derivative_psum : dsum x K = (derivative (∑_{i<K} X^i)).eval x`, while
    `PrimonGas.psum x K = (∑_{i<K} X^i).eval x` (`psum_eq_eval`). So `dsum` really is
    `d/dx` of the truncated partition function, as the Rocq comment claims.
  * The Rocq `weyl` only checks `[D, M] = 1` on monomials (values at a point). The
    operator identity holds on all of `ℚ[X]`: `weyl_polynomial : derivative (X * p) -
    X * derivative p = p`, and `MD_polynomial : X * derivative (X^k) = k • X^k`
    (the number operator `X · d/dX` is diagonal on monomials).

  Findings. All statements are true and correctly stated; they are elementary (`create_mult`
  is the definition of `qpow`). Nothing involves primes: the "times p" reading in the Rocq
  comment is the special case `x = p`. Axioms: the Rocq file is closed; Lean results over
  `ℚ` report at most `[propext, Classical.choice, Quot.sound]` (LEDGER §2, tier L1).
-/
import TDLean.Spectral.PrimonGas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

namespace TDLean.Spectral.LadderOps

open TDLean.Spectral.PrimonGas Polynomial Finset

/-! ## 1. The operators -/

/-- ORACLE: spectral-theory/LadderOps.v : create. -/
def create (k : ℕ) : ℕ := k + 1
/-- ORACLE: spectral-theory/LadderOps.v : annihilate. -/
def annihilate (k : ℕ) : ℕ := k.pred
/-- ORACLE: spectral-theory/LadderOps.v : number. -/
def number (k : ℕ) : ℕ := k

/-- ORACLE: spectral-theory/LadderOps.v : Dx. `d/dx (x^k) = k x^(k-1)`. -/
def Dx (x : ℚ) (k : ℕ) : ℚ := (k : ℚ) * qpow x k.pred
/-- ORACLE: spectral-theory/LadderOps.v : Nx. `N(x^k) = k x^k`. -/
def Nx (x : ℚ) (k : ℕ) : ℚ := (k : ℚ) * qpow x k

/-- ORACLE: spectral-theory/LadderOps.v : annihilate_create. -/
theorem annihilate_create (k : ℕ) : annihilate (create k) = k := rfl

/-- ORACLE: spectral-theory/LadderOps.v : annihilate_vacuum. -/
theorem annihilate_vacuum : annihilate 0 = 0 := rfl

/-- ORACLE: spectral-theory/LadderOps.v : number_id. -/
theorem number_id (k : ℕ) : number k = k := rfl

/-- ORACLE: spectral-theory/LadderOps.v : create_mult. `x^(k+1) = x · x^k`. -/
theorem create_mult (x : ℚ) (k : ℕ) : qpow x (create k) = x * qpow x k := rfl

/-! ## 2. `N = x · d/dx` -/

/-- ORACLE: spectral-theory/LadderOps.v : injSk. -/
theorem injSk (k : ℕ) : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring

/-- ORACLE: spectral-theory/LadderOps.v : MD. The number operator is `x` times the
annihilation operator, termwise. -/
theorem MD (x : ℚ) (k : ℕ) : x * Dx x k = Nx x k := by
  cases k with
  | zero => simp [Dx, Nx]
  | succ k => simp only [Dx, Nx, Nat.pred_succ, qpow]; ring

/-! ## 3. The Weyl relation `[D, M] = 1` -/

/-- ORACLE: spectral-theory/LadderOps.v : weyl. `D(x^(k+1)) - x · D(x^k) = x^k`. -/
theorem weyl (x : ℚ) (k : ℕ) : Dx x (create k) - x * Dx x k = qpow x k := by
  rw [MD]; simp only [Dx, Nx, create, Nat.pred_succ]; push_cast; ring

/-! ## 4. Differentiating the partition function -/

/-- ORACLE: spectral-theory/LadderOps.v : dsum. `∑_{k<K} Dx x k`. -/
def dsum (x : ℚ) (K : ℕ) : ℚ := qsum ((List.range K).map (Dx x))
/-- ORACLE: spectral-theory/LadderOps.v : nsum. `∑_{k<K} k x^k`. -/
def nsum (x : ℚ) (K : ℕ) : ℚ := qsum ((List.range K).map (Nx x))

/-- ORACLE: spectral-theory/LadderOps.v : deriv_number. `x · d/dx Z_K = ∑_{k<K} k x^k`. -/
theorem deriv_number (x : ℚ) (K : ℕ) : x * dsum x K = nsum x K := by
  unfold dsum nsum
  rw [← qsum_map_scale_l]
  exact qsum_map_ext _ _ _ (fun k => MD x k)

/-- ORACLE: spectral-theory/LadderOps.v : ladder_ops. -/
theorem ladder_ops :
    (∀ k, annihilate (create k) = k)
    ∧ annihilate 0 = 0
    ∧ (∀ x k, qpow x (create k) = x * qpow x k)
    ∧ (∀ x k, x * Dx x k = Nx x k)
    ∧ (∀ x k, Dx x (create k) - x * Dx x k = qpow x k)
    ∧ (∀ x K, x * dsum x K = nsum x K) :=
  ⟨annihilate_create, annihilate_vacuum, create_mult, MD, weyl, deriv_number⟩

/-! ## mathlib: `Dx` is the formal derivative; the operator identities on `ℚ[X]` -/

/-- `Dx x k` is the formal derivative of `X^k` evaluated at `x`. -/
theorem Dx_eq_eval_derivative (x : ℚ) (k : ℕ) :
    Dx x k = (derivative (X ^ k : ℚ[X])).eval x := by
  simp [Dx, derivative_X_pow, qpow_eq_pow, Nat.pred_eq_sub_one]

/-- `Nx x k` is `X · d/dX (X^k)` evaluated at `x`. -/
theorem Nx_eq_eval (x : ℚ) (k : ℕ) : Nx x k = (X * derivative (X ^ k : ℚ[X])).eval x := by
  rw [eval_mul, eval_X, ← Dx_eq_eval_derivative, MD]

/-- The truncated partition function is the polynomial `∑_{i<K} X^i` evaluated at `x`. -/
theorem psum_eq_eval (x : ℚ) (K : ℕ) :
    psum x K = (∑ i ∈ range K, (X : ℚ[X]) ^ i).eval x := by
  rw [psum_eq_geom_sum, eval_finset_sum]; simp

/-- `dsum x K` is `d/dX` of the truncated partition function, evaluated at `x`. -/
theorem dsum_eq_eval_derivative_psum (x : ℚ) (K : ℕ) :
    dsum x K = (derivative (∑ i ∈ range K, (X : ℚ[X]) ^ i)).eval x := by
  rw [derivative_sum, eval_finset_sum, dsum, qsum_eq_sum]
  simp only [← Dx_eq_eval_derivative]
  induction K with
  | zero => simp
  | succ K ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- The number operator `X · d/dX` is diagonal on monomials with eigenvalue `k`. -/
theorem MD_polynomial (k : ℕ) : X * derivative (X ^ k : ℚ[X]) = (k : ℚ[X]) * X ^ k := by
  rw [derivative_X_pow, C_eq_natCast]
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- The Weyl relation `[D, M] = 1` as an operator identity on all of `ℚ[X]`
(the Rocq `weyl` checks it on monomials only). -/
theorem weyl_polynomial (p : ℚ[X]) : derivative (X * p) - X * derivative p = p := by
  rw [derivative_mul, derivative_X]; ring

end TDLean.Spectral.LadderOps
