/-
  TDLean.Spectral.ProductMobius

  ORACLE: spectral-theory/ProductMobius.v

  WHAT IS PROVED. Möbius and von Mangoldt on the divisor lattice of `p^a q^b`, over `ℚ`.
  * Möbius side: `mu2 a b = μ(p^a) μ(q^b)` (`mu2_mult`, a definition in Rocq); a separable
    double sum factors (`double_sum_sep`); the 2D series
    `museries2 x y K = Σ_{a,b<K} μ(p^a)μ(q^b) x^a y^b` is `museries x K · museries y K`
    (`museries2_factor`) and equals `(1 − x)(1 − y)` for `K ≥ 2` (`mu2_reciprocal`).
  * von Mangoldt side: with `Lsum i j = i·Lp + j·Lq` (symbolic `Lp, Lq ∈ ℚ`), the 2D backward
    difference `M2` (`ProductFTC.M2`) is `0` at the origin (`vm2_origin`), `Lp` on the
    `p`-axis (`vm2_axis_p`), `Lq` on the `q`-axis (`vm2_axis_q`), `0` on the interior
    `a, b ≥ 1` (`vm2_interior_zero`). Helpers `injSk`, `inj0`; master `product_mobius`.
  All 11 Rocq results ported (plus the definitions `mu2`, `museries2`, `Lsum`).

  MATHLIB IDENTIFICATIONS (for distinct primes `p ≠ q`).
  * `mu2 a b = μ(p^a q^b)` (`mu2_eq_moebius`, multiplicativity of
    `ArithmeticFunction.moebius` on the coprime `p^a`, `q^b`), so
    `museries2 x y K = Σ_{a,b<K} μ(p^a q^b) x^a y^b` (`museries2_eq_moebius_sum`).
  * `M2` is Möbius inversion in the incidence algebra of `ℕ × ℕ`
    (`ProductFTC.M2_eq_incidence_mu`), so `M2 Lsum` is `μ * log` on the divisors of
    `p^a q^b` with `log p ↦ Lp`, `log q ↦ Lq`. The Rocq values are mathlib's von Mangoldt:
    `vonMangoldt_pow_mul_pow`: `Λ(p^i q^j) = [i ≥ 1, j = 0] log p + [i = 0, j ≥ 1] log q`,
    and `vonMangoldt_eq_M2`:
    `Λ(p^i q^j) = log p · M2 (Lsum 1 0) i j + log q · M2 (Lsum 0 1) i j` (exact, all `i, j`).
    `vm2_interior_zero` is then `Λ(p^{m+1} q^{n+1}) = 0` (`vonMangoldt_interior_zero`:
    `p^{m+1}q^{n+1}` is not a prime power).

  FINDINGS. All true as stated, none vacuous. In Rocq `Lp`, `Lq` are arbitrary rationals
  (the "energies" `log p`, `log q` are irrational), so the Rocq results are the ℚ-linear
  shadow; the real statements above are their content at `Lp = log p`, `Lq = log q`.
  `mu2_reciprocal` needs `K ≥ 2` (for `K = 1` the series is `1`). Rocq: closed; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MobiusReciprocal
import TDLean.Spectral.ProductFTC
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace TDLean.Spectral.ProductMobius

open Finset TDLean.Spectral.PrimonGas TDLean.Spectral.PosetMobiusFTC
  TDLean.Spectral.ProductFTC TDLean.Spectral.MobiusReciprocal
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-! ## 1. Möbius / reciprocal on the product -/

/-- ORACLE: spectral-theory/ProductMobius.v : double_sum_sep. -/
theorem double_sum_sep (u v : ℕ → ℚ) (L1 L2 : List ℕ) :
    qsum (L1.map fun a => qsum (L2.map fun b => u a * v b))
      = qsum (L1.map u) * qsum (L2.map v) := by
  rw [qsum_map_ext _ (fun a => u a * qsum (L2.map v)) L1 fun a => qsum_map_scale_l _ _ _]
  exact qsum_map_scale_r _ _ _

/-- Rocq `mu2 a b = μ(p^a) μ(q^b)`. -/
def mu2 (a b : ℕ) : ℤ := mu_pp a * mu_pp b

/-- ORACLE: spectral-theory/ProductMobius.v : mu2_mult. -/
theorem mu2_mult (a b : ℕ) : mu2 a b = mu_pp a * mu_pp b := rfl

/-- `mu2 a b` is mathlib's `μ(p^a q^b)` for distinct primes. -/
theorem mu2_eq_moebius {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (a b : ℕ) :
    mu2 a b = μ (p ^ a * q ^ b) := by
  have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
    Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).mpr hpq)
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, mu2,
    mu_pp_eq_moebius hp, mu_pp_eq_moebius hq]

/-- Rocq `museries2 x y K = Σ_{a<K} Σ_{b<K} μ(p^a)μ(q^b) x^a y^b`. -/
def museries2 (x y : ℚ) (K : ℕ) : ℚ :=
  qsum ((List.range K).map fun a => qsum ((List.range K).map fun b => muterm x a * muterm y b))

/-- ORACLE: spectral-theory/ProductMobius.v : museries2_factor. -/
theorem museries2_factor (x y : ℚ) (K : ℕ) : museries2 x y K = museries x K * museries y K :=
  double_sum_sep _ _ _ _

/-- ORACLE: spectral-theory/ProductMobius.v : mu2_reciprocal.
    `Σ_{a,b<n+2} μ(p^a)μ(q^b) x^a y^b = (1 − x)(1 − y)`. -/
theorem mu2_reciprocal (x y : ℚ) (n : ℕ) : museries2 x y (n + 2) = (1 - x) * (1 - y) := by
  rw [museries2_factor, museries_from2, museries_from2]

/-- The 2D series in mathlib's terms: `Σ_{a,b<K} μ(p^a q^b) x^a y^b`. -/
theorem museries2_eq_moebius_sum {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x y : ℚ) (K : ℕ) :
    museries2 x y K = ∑ a ∈ range K, ∑ b ∈ range K, (μ (p ^ a * q ^ b) : ℚ) * x ^ a * y ^ b := by
  rw [museries2_factor, museries_eq_sum, museries_eq_sum, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← mu2_eq_moebius hp hq hpq, mu2, muterm, muterm, qpow_eq_pow, qpow_eq_pow]
  push_cast; ring

/-! ## 2. von Mangoldt on the product -/

/-- Rocq `Lsum i j = i·Lp + j·Lq`: the additive log on the product lattice. -/
def Lsum (Lp Lq : ℚ) (i j : ℕ) : ℚ := (i : ℚ) * Lp + (j : ℚ) * Lq

/-- ORACLE: spectral-theory/ProductMobius.v : injSk. -/
theorem injSk (k : ℕ) : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring

/-- ORACLE: spectral-theory/ProductMobius.v : inj0. -/
theorem inj0 : ((0 : ℕ) : ℚ) = 0 := Nat.cast_zero

/-- ORACLE: spectral-theory/ProductMobius.v : vm2_origin. `Λ(1) = 0`. -/
theorem vm2_origin (Lp Lq : ℚ) : M2 (Lsum Lp Lq) 0 0 = 0 := by
  simp [M2, mobius_t, Lsum]

/-- ORACLE: spectral-theory/ProductMobius.v : vm2_axis_p. `Λ(p^{m+1}) = Lp`. -/
theorem vm2_axis_p (Lp Lq : ℚ) (m : ℕ) : M2 (Lsum Lp Lq) (m + 1) 0 = Lp := by
  simp only [M2, mobius_t, Lsum]; push_cast; ring

/-- ORACLE: spectral-theory/ProductMobius.v : vm2_axis_q. `Λ(q^{n+1}) = Lq`. -/
theorem vm2_axis_q (Lp Lq : ℚ) (n : ℕ) : M2 (Lsum Lp Lq) 0 (n + 1) = Lq := by
  simp only [M2, mobius_t, Lsum]; push_cast; ring

/-- ORACLE: spectral-theory/ProductMobius.v : vm2_interior_zero.
    `M2 Lsum` vanishes off the axes. -/
theorem vm2_interior_zero (Lp Lq : ℚ) (m n : ℕ) : M2 (Lsum Lp Lq) (m + 1) (n + 1) = 0 := by
  simp only [M2, mobius_t, Lsum]; push_cast; ring

/-- ORACLE: spectral-theory/ProductMobius.v : product_mobius. -/
theorem product_mobius :
    (∀ a b, mu2 a b = mu_pp a * mu_pp b)
    ∧ (∀ x y K, museries2 x y K = museries x K * museries y K)
    ∧ (∀ x y n, museries2 x y (n + 2) = (1 - x) * (1 - y))
    ∧ (∀ Lp Lq m, M2 (Lsum Lp Lq) (m + 1) 0 = Lp)
    ∧ (∀ Lp Lq n, M2 (Lsum Lp Lq) 0 (n + 1) = Lq)
    ∧ (∀ Lp Lq m n, M2 (Lsum Lp Lq) (m + 1) (n + 1) = 0) :=
  ⟨mu2_mult, museries2_factor, mu2_reciprocal, vm2_axis_p, vm2_axis_q, vm2_interior_zero⟩

/-! ## 3. mathlib's von Mangoldt function on `p^i q^j` -/

/-- Closed form of `M2 Lsum`. -/
theorem M2_Lsum (Lp Lq : ℚ) (i j : ℕ) :
    M2 (Lsum Lp Lq) i j
      = (if 1 ≤ i ∧ j = 0 then Lp else 0) + (if i = 0 ∧ 1 ≤ j then Lq else 0) := by
  rcases i with _ | m <;> rcases j with _ | n
  · simp [vm2_origin]
  · simp [vm2_axis_q]
  · simp [vm2_axis_p]
  · simp [vm2_interior_zero]

/-- `p^{m+1} q^{n+1}` is not a prime power, so `Λ` vanishes there. -/
theorem vonMangoldt_interior_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (m n : ℕ) : Λ (p ^ (m + 1) * q ^ (n + 1)) = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
  rintro ⟨r, k, hr, -, hrk⟩
  have hr' : r.Prime := Nat.prime_iff.mpr hr
  have h1 : p ∣ r ^ k := hrk ▸ Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
  have h2 : q ∣ r ^ k := hrk ▸ Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
  have e1 := (Nat.prime_dvd_prime_iff_eq hp hr').mp (hp.dvd_of_dvd_pow h1)
  have e2 := (Nat.prime_dvd_prime_iff_eq hq hr').mp (hq.dvd_of_dvd_pow h2)
  exact hpq (e1.trans e2.symm)

/-- `Λ(p^i q^j) = [i ≥ 1, j = 0] log p + [i = 0, j ≥ 1] log q` for distinct primes. -/
theorem vonMangoldt_pow_mul_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (i j : ℕ) :
    Λ (p ^ i * q ^ j) = (if 1 ≤ i ∧ j = 0 then Real.log p else 0)
      + (if i = 0 ∧ 1 ≤ j then Real.log q else 0) := by
  rcases i with _ | m <;> rcases j with _ | n
  · simp
  · simp [ArithmeticFunction.vonMangoldt_apply_pow, ArithmeticFunction.vonMangoldt_apply_prime hq]
  · simp [ArithmeticFunction.vonMangoldt_apply_pow, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [vonMangoldt_interior_zero hp hq hpq]

/-- The Rocq `M2 Lsum` IS mathlib's von Mangoldt function on the divisors of `p^a q^b`:
`Λ(p^i q^j) = log p · M2 (Lsum 1 0) i j + log q · M2 (Lsum 0 1) i j`. -/
theorem vonMangoldt_eq_M2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (i j : ℕ) :
    Λ (p ^ i * q ^ j) = Real.log p * (M2 (Lsum 1 0) i j : ℝ)
      + Real.log q * (M2 (Lsum 0 1) i j : ℝ) := by
  rw [vonMangoldt_pow_mul_pow hp hq hpq, M2_Lsum, M2_Lsum]
  split_ifs <;> simp_all

end TDLean.Spectral.ProductMobius
