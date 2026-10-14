/-
  TDLean.Spectral.MobiusReciprocal

  ORACLE: spectral-theory/MobiusReciprocal.v

  What the Rocq file proves (over `Q`, axiom-free there). With `mu_pp k = 1, -1, 0, 0, …`,
  `mumode x = 1 - x`, `muterm x k = mu_pp k · x^k`, `museries x K = ∑_{k<K} muterm x k`
  and `psum x K = ∑_{k<K} x^k` (PrimonGas):
  * `museries_rec`, `museries_from2`, `mumode_is_museries`: for `K ≥ 2`,
    `museries x K = 1 - x` (the series has only two nonzero terms);
  * `mu_zeta_id`: `(1 - x) · psum x K = 1 - x^K` (this is `PrimonGas.geom_closed`);
  * `qprod_map_ext`, `qprod_mult`: list-product bookkeeping;
  * `mu_zeta_product`: `∏ (1 - xᵢ) · ∏ psum xᵢ K = ∏ (1 - xᵢ^K)` over a list `xs`;
  * `mobius_reciprocal`: the conjunction. 8 results, all ported.

  mathlib identifications.
  * `mu_pp_eq_moebius`: for every prime `p`, `mu_pp k = μ (p ^ k)`
    (`ArithmeticFunction.moebius_apply_prime_pow`). So `museries x K` is
    `∑_{k<K} μ(p^k) x^k` (`museries_eq_moebius_sum`), and the full power series
    `k ↦ μ(p^k) x^k` has (finite) sum `1 - x` (`hasSum_moebius_pow`).
  * `psum` is `∑ i ∈ range K, x ^ i` (`PrimonGas.psum_eq_geom_sum`); `mu_zeta_id` is
    `mul_neg_geom_sum`.
  * The genuine Dirichlet-convolution statement `μ * ζ = 1` is mathlib's
    `ArithmeticFunction.moebius_mul_coe_zeta`, restated here as `moebius_mul_zeta`.
    The Rocq file does not prove it: its "per-mode convolution" is the polynomial
    identity `(1 - x)(1 + x + … + x^{K-1}) = 1 - x^K`.
  * `qprod` is `List.prod` (`PrimonGas.qprod_eq_prod`); `mu_zeta_product` is
    `List.prod_map_mul` plus `mu_zeta_id`.

  Findings. All 8 statements are correct as stated. The `xs` are arbitrary rationals: no
  prime, no `p^{-s}`, no `ζ` enters any statement. "prod(1 - p^{-s}) = 1/ζ" is a reading of
  the finite identity `mu_zeta_product`, not something proved; neither is the limit
  `K → ∞` (`1 - x^K → 1` needs `|x| < 1`, never assumed). `mu_pp` is independent of the
  prime only because `μ(p^k)` is (the identification above). Axioms: the Rocq file is closed
  under the global context; the Lean statements over `ℚ` are tier L1.
-/
import TDLean.Spectral.PrimonGas
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Rat

namespace TDLean.Spectral.MobiusReciprocal

open Finset TDLean.Spectral.PrimonGas
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ## 1. Möbius on prime powers and the μ-series -/

/-- ORACLE: spectral-theory/MobiusReciprocal.v : mu_pp. `μ(p^k)`: `1, -1, 0, 0, …`. -/
def mu_pp : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | _ + 2 => 0

/-- `mu_pp k` is mathlib's Möbius function at `p ^ k`, for every prime `p`. -/
theorem mu_pp_eq_moebius {p : ℕ} (hp : p.Prime) (k : ℕ) : mu_pp k = μ (p ^ k) := by
  match k with
  | 0 => simp [mu_pp]
  | 1 => simp [mu_pp, ArithmeticFunction.moebius_apply_prime hp]
  | k + 2 =>
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]; simp [mu_pp]

/-- ORACLE: spectral-theory/MobiusReciprocal.v : mumode. -/
def mumode (x : ℚ) : ℚ := 1 - x

/-- ORACLE: spectral-theory/MobiusReciprocal.v : muterm. -/
def muterm (x : ℚ) (k : ℕ) : ℚ := (mu_pp k : ℚ) * qpow x k

/-- ORACLE: spectral-theory/MobiusReciprocal.v : museries. -/
def museries (x : ℚ) (K : ℕ) : ℚ := qsum ((List.range K).map (muterm x))

theorem museries_eq_sum (x : ℚ) (K : ℕ) : museries x K = ∑ k ∈ range K, muterm x k := by
  rw [museries, qsum_eq_sum]
  induction K with
  | zero => simp
  | succ K ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- `museries x K = ∑_{k<K} μ(p^k) x^k` for any prime `p`. -/
theorem museries_eq_moebius_sum {p : ℕ} (hp : p.Prime) (x : ℚ) (K : ℕ) :
    museries x K = ∑ k ∈ range K, (μ (p ^ k) : ℚ) * x ^ k := by
  rw [museries_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [muterm, qpow_eq_pow, mu_pp_eq_moebius hp]

/-- ORACLE: spectral-theory/MobiusReciprocal.v : museries_rec. -/
theorem museries_rec (x : ℚ) (K : ℕ) : museries x (K + 1) = museries x K + muterm x K := by
  simp [museries_eq_sum, Finset.sum_range_succ]

/-- ORACLE: spectral-theory/MobiusReciprocal.v : museries_from2. -/
theorem museries_from2 (x : ℚ) (n : ℕ) : museries x (n + 2) = 1 - x := by
  induction n with
  | zero => simp [museries_eq_sum, Finset.sum_range_succ, muterm, mu_pp, qpow]; ring
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, museries_rec, ih]
    simp [muterm, mu_pp]

/-- ORACLE: spectral-theory/MobiusReciprocal.v : mumode_is_museries. -/
theorem mumode_is_museries (x : ℚ) (K : ℕ) (hK : 2 ≤ K) : museries x K = mumode x := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
  exact museries_from2 x n

/-- The whole power series `∑_k μ(p^k) x^k` (only finitely many nonzero terms) sums to
`1 - x`, for every prime `p` and every rational `x`. -/
theorem hasSum_moebius_pow {p : ℕ} (hp : p.Prime) (x : ℚ) :
    HasSum (fun k => (μ (p ^ k) : ℚ) * x ^ k) (mumode x) := by
  have h : HasSum (fun k => (μ (p ^ k) : ℚ) * x ^ k)
      (∑ k ∈ range 2, (μ (p ^ k) : ℚ) * x ^ k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    rw [← mu_pp_eq_moebius hp]
    simp [mu_pp]
  rw [← museries_eq_moebius_sum hp, mumode_is_museries x 2 le_rfl] at h
  exact h

/-! ## 2. The per-mode identity -/

/-- ORACLE: spectral-theory/MobiusReciprocal.v : mu_zeta_id.
`(1 - x) · ∑_{k<K} x^k = 1 - x^K` (`PrimonGas.geom_closed`, mathlib `mul_neg_geom_sum`). -/
theorem mu_zeta_id (x : ℚ) (K : ℕ) : mumode x * psum x K = 1 - qpow x K :=
  geom_closed x K

/-- The Dirichlet-convolution identity `μ * ζ = 1` (mathlib's
`ArithmeticFunction.moebius_mul_coe_zeta`). Not proved in the Rocq file; recorded as the
statement its comments refer to. -/
theorem moebius_mul_zeta : (μ * ζ : ArithmeticFunction ℤ) = 1 :=
  ArithmeticFunction.moebius_mul_coe_zeta

/-! ## 3. Finite products -/

/-- ORACLE: spectral-theory/MobiusReciprocal.v : qprod_map_ext. -/
theorem qprod_map_ext {A : Type*} (f g : A → ℚ) (l : List A) (H : ∀ a, f a = g a) :
    qprod (l.map f) = qprod (l.map g) := by
  rw [funext H]

/-- ORACLE: spectral-theory/MobiusReciprocal.v : qprod_mult. (`List.prod_map_mul`.) -/
theorem qprod_mult {A : Type*} (f g : A → ℚ) (l : List A) :
    qprod (l.map f) * qprod (l.map g) = qprod (l.map fun a => f a * g a) := by
  simp [qprod_eq_prod, List.prod_map_mul]

/-- ORACLE: spectral-theory/MobiusReciprocal.v : mu_zeta_product.
`∏ (1 - xᵢ) · ∏ psum xᵢ K = ∏ (1 - xᵢ^K)` for any list of rationals. -/
theorem mu_zeta_product (xs : List ℚ) (K : ℕ) :
    qprod (xs.map mumode) * qprod (xs.map fun x => psum x K)
      = qprod (xs.map fun x => 1 - qpow x K) := by
  rw [qprod_mult]; exact qprod_map_ext _ _ _ fun x => mu_zeta_id x K

/-- ORACLE: spectral-theory/MobiusReciprocal.v : mobius_reciprocal. The conjunction. -/
theorem mobius_reciprocal :
    (∀ x K, 2 ≤ K → museries x K = mumode x) ∧
    (∀ x K, mumode x * psum x K = 1 - qpow x K) ∧
    (∀ (xs : List ℚ) K, qprod (xs.map mumode) * qprod (xs.map fun x => psum x K)
        = qprod (xs.map fun x => 1 - qpow x K)) :=
  ⟨mumode_is_museries, mu_zeta_id, mu_zeta_product⟩

end TDLean.Spectral.MobiusReciprocal
