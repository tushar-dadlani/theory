/-
  TDLean.Spectral.Ell2Euler

  ORACLE: spectral-theory/Ell2Euler.v

  WHAT IS PROVED.
  * Stage A (local factor): with `z s n = n^{−s}` the diagonal of `Z_s = Dmul (z s)`,
    `z s (p^k) = (z s p)^k` (`zeta_pk`), `|z s p| < 1` for `p ≥ 2`, `s > 0` (`z_abs_lt1`), and the
    partial sums of the diagonal entries `⟨Z_s e_{p^k}, e_{p^k}⟩` over `k ≤ K`
    (`euler_subtrace`) tend to `(1 − p^{−s})⁻¹` (`euler_factor`), a geometric series
    (`geom_cv`). Helpers `pk_ge1`, `exp_INR_pow`, `euler_subtrace_eq`.
  * Stage B: `∏_{p ≤ N+1} (1 − p^{−2})⁻¹ → π²/6` (`euler_product_operator_2`), which is
    `EulerProductZeta.euler_product_zeta2_pi`.
  All 8 Rocq results and the definition `euler_subtrace` are ported.

  TRANSCRIPTION. `Un_cv (sum_f_R0 u) l` is `Tendsto (fun N ↦ ∑ k ∈ range (N+1), u k) atTop (𝓝 l)`
  (`CoqReals.Un_cv_iff`, `sum_f_R0_eq`); `ip` is the total `Ell2.ip` (membership proofs
  dropped); `Zfactor`, `primes_upto` as in waves 5–6.

  MATHLIB IDENTIFICATIONS.
  * `geom_cv` is `hasSum_geometric_of_abs_lt_one`.
  * The diagonal entries are inner products of mathlib's operator and basis:
    `⟪zetaOp s (stdBasis n), stdBasis n⟫ = z s n` (`inner_zetaOp_stdBasis`), so Stage A is
    `HasSum (k ↦ ⟪Z_s b_{p^k}, b_{p^k}⟫) (1 − p^{−s})⁻¹` (`hasSum_inner_zetaOp_prime_powers`).
  * Stage B: the limit is also `Re ζ(2)` (`EulerProductZeta.euler_product_zeta2_zetaSeries`)
    and mathlib's `EulerProduct.eulerProduct_completely_multiplicative` gives it
    independently (`EulerProductZeta.euler_product_zeta2_mathlib`).

  FINDINGS. All true as stated; nothing vacuous. "The Euler product at the operator level"
  means: the diagonal entries of `Z_s` along the powers of one prime sum to the Euler factor,
  and the scalar Euler product at `s = 2` has the value `π²/6`; no operator factorisation
  `Z_s = ⊗_p Z_s|_p` is stated or proved. Stage B is only `s = 2` (the general `s > 1` is
  `EulerProductZetaCont.euler_product_zeta`). Nothing about ζ's zeros. Rocq classical Reals;
  Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2
import TDLean.Spectral.Ell2Operator
import TDLean.Spectral.Ell2Basis
import TDLean.Spectral.Ell2Parseval
import TDLean.Spectral.Ell2Zeta
import TDLean.Spectral.Ell2Basel
import TDLean.Spectral.ZetaConverge
import TDLean.Spectral.BaselZeta
import TDLean.Spectral.EulerProductZeta
import TDLean.Spectral.EulerProductR

namespace TDLean.Spectral.Ell2Euler

open Filter Topology Finset TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Operator
  TDLean.Spectral.Ell2Basis TDLean.Spectral.Ell2Parseval TDLean.Spectral.Ell2Zeta
  TDLean.Spectral.EulerProductR TDLean.Spectral.EulerProductZeta

/-- ORACLE: spectral-theory/Ell2Euler.v : geom_cv. `Σ_{k≤N} x^k → (1 − x)⁻¹` for `|x| < 1`. -/
theorem geom_cv (x : ℝ) (hx : |x| < 1) :
    Tendsto (fun N => ∑ k ∈ range (N + 1), x ^ k) atTop (𝓝 (1 - x)⁻¹) :=
  ((hasSum_geometric_of_abs_lt_one hx).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-! ## Stage A: the local Euler factor -/

/-- ORACLE: spectral-theory/Ell2Euler.v : pk_ge1. -/
theorem pk_ge1 (p k : ℕ) (hp : 1 ≤ p) : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp

/-- ORACLE: spectral-theory/Ell2Euler.v : exp_INR_pow. -/
theorem exp_INR_pow (x : ℝ) (k : ℕ) : Real.exp x ^ k = Real.exp (k * x) := by
  rw [← Real.exp_nat_mul]

/-- ORACLE: spectral-theory/Ell2Euler.v : zeta_pk. `(p^k)^{−s} = (p^{−s})^k`. -/
theorem zeta_pk (s : ℝ) (p k : ℕ) (hp : 1 ≤ p) : z s (p ^ k) = z s p ^ k := by
  have hpk : p ^ k ≠ 0 := Nat.pos_iff_ne_zero.1 (pk_ge1 p k hp)
  rw [z, if_neg hpk, z, if_neg (by omega), Nat.cast_pow,
    ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
      (by positivity), mul_comm]

/-- ORACLE: spectral-theory/Ell2Euler.v : z_abs_lt1. `|p^{−s}| < 1` for `p ≥ 2`, `s > 0`. -/
theorem z_abs_lt1 (s : ℝ) (p : ℕ) (hp : 2 ≤ p) (hs : 0 < s) : |z s p| < 1 := by
  rw [z, if_neg (by omega)]
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  rw [abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)

/-- ORACLE: spectral-theory/Ell2Euler.v : euler_subtrace.
`Σ_{k≤K} ⟨Z_s e_{p^k}, e_{p^k}⟩`, the diagonal of `Z_s` along the powers of `p`. -/
noncomputable def euler_subtrace (s : ℝ) (p K : ℕ) : ℝ :=
  ∑ k ∈ range (K + 1), ip (Dmul (z s) (e (p ^ k))) (e (p ^ k))

/-- ORACLE: spectral-theory/Ell2Euler.v : euler_subtrace_eq. -/
theorem euler_subtrace_eq (s : ℝ) (p K : ℕ) (hp : 1 ≤ p) :
    euler_subtrace s p K = ∑ k ∈ range (K + 1), z s p ^ k := by
  unfold euler_subtrace
  exact sum_congr rfl fun k _ => by rw [diag_matrix_elt, zeta_pk s p k hp]

/-- ORACLE: spectral-theory/Ell2Euler.v : euler_factor.
The `p`-mode partial traces tend to the Euler factor `(1 − p^{−s})⁻¹`. -/
theorem euler_factor (s : ℝ) (p : ℕ) (hp : 2 ≤ p) (hs : 0 < s) :
    Tendsto (fun K => euler_subtrace s p K) atTop (𝓝 (1 - z s p)⁻¹) :=
  (geom_cv _ (z_abs_lt1 s p hp hs)).congr fun K => (euler_subtrace_eq s p K (by omega)).symm

/-! ## Stage B: the full product at `s = 2` -/

/-- ORACLE: spectral-theory/Ell2Euler.v : euler_product_operator_2.
`∏_{p ≤ N+1 prime} (1 − p^{−2})⁻¹ → π²/6`. -/
theorem euler_product_operator_2 :
    Tendsto (fun N => Zfactor ((primes_upto (N + 1)).map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹)) atTop
      (𝓝 (Real.pi ^ 2 / 6)) :=
  euler_product_zeta2_pi

/-! ## mathlib: inner products of `zetaOp` on the standard Hilbert basis -/

/-- `⟪Z_s b_n, b_n⟫ = n^{−s}` for mathlib's `HilbertBasis` `stdBasis` of `ℓ²(ℕ, ℝ)`. -/
theorem inner_zetaOp_stdBasis (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    inner ℝ (zetaOp s hs (stdBasis n)) (stdBasis n) = z s n := by
  rw [← ip_coe, stdBasis_apply]
  exact diag_matrix_elt (z s) n

/-- Stage A against mathlib's operator and basis, unconditionally summed:
`Σ_k ⟪Z_s b_{p^k}, b_{p^k}⟫ = (1 − p^{−s})⁻¹` for `p ≥ 2`, `s > 0`. -/
theorem hasSum_inner_zetaOp_prime_powers (s : ℝ) (hs : 0 < s) (p : ℕ) (hp : 2 ≤ p) :
    HasSum (fun k => inner ℝ (zetaOp s hs.le (stdBasis (p ^ k))) (stdBasis (p ^ k)))
      (1 - (p : ℝ) ^ (-s))⁻¹ := by
  have h := hasSum_geometric_of_abs_lt_one (z_abs_lt1 s p hp hs)
  rw [z, if_neg (by omega)] at h
  refine h.congr_fun fun k => ?_
  rw [inner_zetaOp_stdBasis, zeta_pk s p k (by omega), z, if_neg (by omega)]

end TDLean.Spectral.Ell2Euler
