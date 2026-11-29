import TDLean.Millennium.BSDConv
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# The Euler product of `L(E, s)`

**`L_euler`**: for an integral model with `Δ ≠ 0` and `Re s > 3/2`,

  `L(E, s) = Π_p (1 − a_p p^{−s} + 1_{p ∤ Δ} p · p^{−2s})^{−1}`

as a `HasProd` over the primes (`Nat.Primes`). The factors are written with `X = (p^s)^{−1}`
(`= p^{−s}`): `(1 − a_p X + 1_{good} p X²)^{−1}`, with `a_p = apk W p 1` (`= BSD.ap W p`,
`BSDConv.apk_one`).

* `term_mul`: the terms `aₙ n^{−s}` form a multiplicative function (`an_mul`, and
  `(mn)^s = m^s n^s` for naturals);
* `local_factor`: `Σₑ a_{pᵉ} Xᵉ = (1 − a_p X + 1_{good} p X²)^{−1}`, from the recursion of
  `apk` (the generating function of a two-term recurrence);
* mathlib's `EulerProduct.eulerProduct_hasProd` assembles them, with absolute convergence from
  `BSDConv.summable_absTerm`.

Classical. Through `Audit/BridgeBSDL.lean` it is also the Euler product of the choice-free
`Lsharp`.
-/

namespace TDLean.Millennium.BSD

open Complex

variable (W : WeierstrassCurve ℤ)

/-- The terms `aₙ n^{−s}` of `L(E, s)`. -/
noncomputable abbrev Lterm (s : ℂ) : ℕ → ℂ := LSeries.term (fun n => (an W n : ℂ)) s

theorem Lterm_zero (s : ℂ) : Lterm W s 0 = 0 := LSeries.term_zero _ _

theorem Lterm_one (s : ℂ) : Lterm W s 1 = 1 := by
  simp [Lterm, LSeries.term_of_ne_zero, an_one]

theorem term_mul (s : ℂ) {m n : ℕ} (h : Nat.Coprime m n) :
    Lterm W s (m * n) = Lterm W s m * Lterm W s n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  simp only [Lterm, LSeries.term_of_ne_zero (Nat.mul_ne_zero hm.ne' hn.ne'),
    LSeries.term_of_ne_zero hm.ne', LSeries.term_of_ne_zero hn.ne', an_mul W h]
  push_cast
  rw [natCast_mul_natCast_cpow]
  field_simp

theorem Lterm_prime_pow (s : ℂ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Lterm W s (p ^ e) = (apk W p e : ℂ) * (((p : ℂ) ^ s)⁻¹) ^ e := by
  rw [Lterm, LSeries.term_of_ne_zero (pow_ne_zero e hp.ne_zero), an_prime_pow W hp, inv_pow,
    div_eq_mul_inv]
  congr 2
  push_cast
  rw [← natCast_cpow_natCast_mul, cpow_nat_mul]

/-- **The local factor**: `Σₑ a_{pᵉ} Xᵉ = (1 − a_p X + 1_{good} p X²)^{−1}`, whenever the series
converges. -/
theorem local_factor (p : ℕ) (X : ℂ) (S : ℂ)
    (hS : HasSum (fun e => (apk W p e : ℂ) * X ^ e) S) :
    S = (1 - (apk W p 1 : ℂ) * X + (goodIndicator W p : ℂ) * p * X ^ 2)⁻¹ := by
  set u : ℕ → ℂ := fun e => (apk W p e : ℂ) * X ^ e
  set a : ℂ := (apk W p 1 : ℂ)
  set g : ℂ := (goodIndicator W p : ℂ) * p
  have h1 : HasSum (fun e => u (e + 1)) (S - u 0) := by
    have := (hasSum_nat_add_iff' 1).mpr hS; simpa using this
  have h2 : HasSum (fun e => u (e + 2)) (S - (u 0 + u 1)) := by
    have := (hasSum_nat_add_iff' 2).mpr hS
    simpa [Finset.sum_range_succ] using this
  have hrec : (fun e => u (e + 2)) = fun e => a * X * u (e + 1) - g * X ^ 2 * u e := by
    funext e
    simp only [u, a, g]
    rw [apk.eq_3]; push_cast; ring
  rw [hrec] at h2
  have h3 := ((h1.mul_left (a * X)).sub (hS.mul_left (g * X ^ 2)))
  have he := h2.unique h3
  have hu0 : u 0 = 1 := by simp [u, apk.eq_1]
  have hu1 : u 1 = a * X := by simp [u, a]
  rw [hu0, hu1] at he
  have hprod : S * (1 - a * X + g * X ^ 2) = 1 := by linear_combination he
  exact eq_inv_of_mul_eq_one_left hprod

/-- **The Euler product of `L(E, s)`** on `Re s > 3/2`. -/
theorem L_euler (hΔ : W.Δ ≠ 0) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasProd (fun p : Nat.Primes =>
      (1 - (apk W p 1 : ℂ) * ((p : ℂ) ^ s)⁻¹ +
        (goodIndicator W p : ℂ) * p * (((p : ℂ) ^ s)⁻¹) ^ 2)⁻¹)
      (L W s) := by
  have hsum : Summable (fun n => ‖Lterm W s n‖) := by
    refine (summable_absTerm W s.re hΔ hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [Lterm, LSeries.norm_term_eq]
    split_ifs with hn
    · exact absTerm_nonneg W _ n
    · rw [absTerm, Complex.norm_intCast, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have H := EulerProduct.eulerProduct_hasProd (f := Lterm W s) (Lterm_one W s)
    (fun h => term_mul W s h) hsum (Lterm_zero W s)
  have hL : ∑' n, Lterm W s n = L W s := rfl
  rw [hL] at H
  refine (HasProd.congr_fun H fun p => ?_)
  have hp := p.2
  have hloc : HasSum (fun e => (apk W p e : ℂ) * (((p : ℂ) ^ s)⁻¹) ^ e)
      (∑' e, Lterm W s ((p : ℕ) ^ e)) := by
    have hs' : Summable (fun e => Lterm W s ((p : ℕ) ^ e)) :=
      (hsum.comp_injective (Nat.pow_right_injective hp.two_le)).of_norm
    have := hs'.hasSum
    simp only [Lterm_prime_pow W s hp] at this
    simpa only [Lterm_prime_pow W s hp] using this
  exact (local_factor W p _ _ hloc).symm

end TDLean.Millennium.BSD
