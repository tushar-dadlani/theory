/-
  TDLean.Spectral.AlgebraicOrthogonality

  ORACLE: spectral-theory/AlgebraicOrthogonality.v

  What is proved. Over an abstract field `A` with `w ^ N = 1`:
  the geometric-series identity `(a - 1) * ∑_{k<n} a^k = a^n - 1` (`ageom`), and
  `∑_{k<N} w^(k m) = N` if `w^m = 1` (`orth_triv`), `= 0` if `w^m ≠ 1` (`orth_zero`),
  bundled as `algebraic_orthogonality`. Over `ℂ`: the same vanishing law for any `ω` with
  `ω^N = 1` (`c_orth_vanish`) and for `ω = exp(2πi/N)` (`c_orth_w`).

  mathlib identification. The Coq section's `field_theory z o ad ml sb op dv iv eq` is
  `[Field A]`; `apow = (· ^ ·)` (`Monoid.npow`), `asum f n = ∑ k ∈ range n, f k`,
  `ofnat = Nat.cast`. `ageom` is mathlib's `mul_geom_sum`. For a *primitive* root the
  vanishing law is `IsPrimitiveRoot.geom_sum_eq_zero` (edge `orth_zero_of_isPrimitiveRoot`).
  `Cpow`, `Csum`, `w` are bridged by `RootsOfUnity.Cpow_eq`, `Csum_eq`, `w_eq_exp`.

  Findings.
  * Hypotheses stronger than needed: `ageom` and `orth_triv` do not use `w ^ N = 1`;
    `c_orth_vanish` does not use `0 < N` (proved here without both). `orth_zero` holds in
    any commutative ring without zero divisors (`orth_zero_domain`).
  * The Coq file's axiom-footprint commentary (`Print Assumptions`) has no Lean analogue:
    every result here reports at most `[propext, Classical.choice, Quot.sound]` (LEDGER §2).
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.RootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace TDLean.Spectral.AlgebraicOrthogonality

open Finset

section Abstract

variable {A : Type*} [Field A]

/-- ORACLE: spectral-theory/AlgebraicOrthogonality.v : apow_add. (`apow = ^`.) -/
theorem apow_add (a : A) (m n : ℕ) : a ^ (m + n) = a ^ m * a ^ n := pow_add a m n

/-- ORACLE: spectral-theory/AlgebraicOrthogonality.v : apow_mul. -/
theorem apow_mul (a : A) (m n : ℕ) : a ^ (m * n) = (a ^ m) ^ n := pow_mul a m n

/-- ORACLE: spectral-theory/AlgebraicOrthogonality.v : apow_o. -/
theorem apow_o (n : ℕ) : (1 : A) ^ n = 1 := one_pow n

/-- ORACLE: spectral-theory/AlgebraicOrthogonality.v : asum_ext. (`asum = ∑ range`.) -/
theorem asum_ext (f g : ℕ → A) (n : ℕ) (h : ∀ k, f k = g k) :
    ∑ k ∈ range n, f k = ∑ k ∈ range n, g k := sum_congr rfl fun k _ => h k

/-- ORACLE: spectral-theory/AlgebraicOrthogonality.v : ageom.
The geometric series; this is mathlib's `mul_geom_sum` (any ring). -/
theorem ageom (a : A) (n : ℕ) : (a - 1) * ∑ k ∈ range n, a ^ k = a ^ n - 1 :=
  mul_geom_sum a n

/-- ORACLE: spectral-theory/AlgebraicOrthogonality.v : acancel. -/
theorem acancel (a b : A) (ha : a ≠ 0) (h : a * b = 0) : b = 0 :=
  (mul_eq_zero.1 h).resolve_left ha

/-- ORACLE: spectral-theory/AlgebraicOrthogonality.v : orth_triv.
The hypothesis `w ^ N = 1` of the Coq section is not needed. -/
theorem orth_triv (w : A) (N m : ℕ) (hm : w ^ m = 1) :
    ∑ k ∈ range N, w ^ (k * m) = N := by
  simp [mul_comm _ m, pow_mul, hm]

/-- Honest generalisation of `orth_zero`: any commutative ring without zero divisors. -/
theorem orth_zero_domain {R : Type*} [CommRing R] [IsDomain R] (w : R) (N m : ℕ)
    (hpow : w ^ N = 1) (hm : w ^ m ≠ 1) : ∑ k ∈ range N, w ^ (k * m) = 0 := by
  have hs : ∑ k ∈ range N, w ^ (k * m) = ∑ k ∈ range N, (w ^ m) ^ k :=
    sum_congr rfl fun k _ => by rw [mul_comm, pow_mul]
  rw [hs]
  have hG := mul_geom_sum (w ^ m) N
  rw [← pow_mul, mul_comm m N, pow_mul, hpow, one_pow, sub_self] at hG
  exact (mul_eq_zero.1 hG).resolve_left (sub_ne_zero.2 hm)

/-- ORACLE: spectral-theory/AlgebraicOrthogonality.v : orth_zero. -/
theorem orth_zero (w : A) (N m : ℕ) (hpow : w ^ N = 1) (hm : w ^ m ≠ 1) :
    ∑ k ∈ range N, w ^ (k * m) = 0 := orth_zero_domain w N m hpow hm

/-- ORACLE: spectral-theory/AlgebraicOrthogonality.v : algebraic_orthogonality. -/
theorem algebraic_orthogonality (w : A) (N : ℕ) (hpow : w ^ N = 1) :
    (∀ (a : A) (n : ℕ), (a - 1) * ∑ k ∈ range n, a ^ k = a ^ n - 1) ∧
    (∀ m, w ^ m = 1 → ∑ k ∈ range N, w ^ (k * m) = N) ∧
    (∀ m, w ^ m ≠ 1 → ∑ k ∈ range N, w ^ (k * m) = 0) :=
  ⟨ageom, fun m hm => orth_triv w N m hm, fun m hm => orth_zero w N m hpow hm⟩

/-- mathlib edge: for a primitive `N`-th root `ζ` (`1 < N`), `∑_{k<N} ζ^k = 0`; this is
`IsPrimitiveRoot.geom_sum_eq_zero`, recovered from `orth_zero` with `m = 1`. -/
theorem orth_zero_of_isPrimitiveRoot {ζ : A} {N : ℕ} (hζ : IsPrimitiveRoot ζ N)
    (hN : 1 < N) : ∑ k ∈ range N, ζ ^ k = 0 := by
  have h := orth_zero ζ N 1 hζ.pow_eq_one (by
    rw [pow_one]; intro h1; exact absurd ((hζ.eq_orderOf ▸ orderOf_eq_one_iff.2 h1)) hN.ne')
  simpa using h

example {ζ : A} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 1 < N) :
    ∑ k ∈ range N, ζ ^ k = 0 := hζ.geom_sum_eq_zero hN

end Abstract

open RootsOfUnity

/-- ORACLE: spectral-theory/AlgebraicOrthogonality.v : c_orth_vanish.
Stated over `ℂ` (`Cpow = ^`, `Csum = ∑ range`). The Coq hypothesis `0 < N` is unused. -/
theorem c_orth_vanish (ω : ℂ) (N m : ℕ) (hN : ω ^ N = 1) (hm : ω ^ m ≠ 1) :
    ∑ k ∈ range N, ω ^ (k * m) = 0 := orth_zero ω N m hN hm

/-- ORACLE: spectral-theory/AlgebraicOrthogonality.v : c_orth_w.
`w N = exp (2πi/N)` (`RootsOfUnity.w_eq_exp`); here `0 < N` is genuinely used. -/
theorem c_orth_w (N m : ℕ) (hN : 0 < N) (hm : w N ^ m ≠ 1) :
    ∑ k ∈ range N, w N ^ (k * m) = 0 := c_orth_vanish (w N) N m (w_pow_N N hN) hm

/-- Literal Coq form of `c_orth_w`, over the transcribed `Csum`/`Cpow`. -/
theorem c_orth_w_coq (N m : ℕ) (hN : 0 < N) (hm : Cpow (w N) m ≠ 1) :
    Csum (fun k => Cpow (w N) (k * m)) N = 0 := by
  rw [Cpow_eq] at hm
  simp only [Csum_eq, Cpow_eq]
  exact c_orth_w N m hN hm

end TDLean.Spectral.AlgebraicOrthogonality
