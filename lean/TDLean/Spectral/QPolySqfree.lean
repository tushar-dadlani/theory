/-
  TDLean.Spectral.QPolySqfree

  ORACLE: spectral-theory/QPolySqfree.v

  WHAT IS PROVED. Rocq's squarefreeness on rational coefficient lists,
  `qsqfree M := ∀ h, h·h ∣ M → h has degree ≤ 0`, and:
  * `qsqfree_Xn1`: `X^n − 1` is squarefree for `n ≥ 1`;
  * `qsqfree_mul_copr`: if `A·B` is squarefree (and `A`, `B` are nonzero), `A`, `B` are
    coprime (`QPolyCoprime.qcopr`: every common divisor is a nonzero constant);
  * the helpers `qnat_pos_nz`, `qcoeff_qconst_hi`, `qcoeff_qmonom_n`, `qnorm_const_nz`,
    `qXn1_nonzero`, `qdivides_nonzero`, `qdivides_trans`, `qmul_lead_nz` (the coefficient of
    `X^{deg h + deg r}` in `h·r` is nonzero), `divides_const_deg0` (a divisor of a nonzero
    constant is constant). All 11 Rocq results and the definition `qsqfree` ported.

  MATHLIB IDENTIFICATIONS (`QPoly.toPoly : List ℚ → ℚ[X]`).
  * `qsqfree_iff_squarefree : qsqfree M ↔ Squarefree (toPoly M)` — exact, for every list
    `M`, including the zero polynomial (both sides false: `h = X`). Rocq's "degree ≤ 0" is
    mathlib's `IsUnit` once `h ≠ 0`, which `h·h ∣ M ≠ 0` forces.
  * `qsqfree_iff_separable`: over the perfect field ℚ, also `↔ (toPoly M).Separable`
    (`PerfectField.separable_iff_squarefree`).
  * `qsqfree_Xn1` is wave 7's `QPolyDeriv.squarefree_Xn1` (mathlib
    `Polynomial.separable_X_pow_sub_C`) transported through the bridge; the Rocq Bézout
    argument `X·(nX^{n−1}) − n(X^n − 1) = n` is `Separable` = `IsCoprime f f'`.
  * `qsqfree_mul_copr` is `IsRelPrime.of_squarefree_mul` + `isRelPrime_iff_isCoprime` (ℚ[X] a
    PID), through `QPolyCoprime.qcopr_iff_isCoprime`.
  * `qmul_lead_nz` is `Polynomial.coeff_mul_degree_add_degree` (leading coefficients multiply,
    ℚ a domain); `divides_const_deg0` is `Polynomial.natDegree_le_of_dvd`; `qdivides_trans`
    is `dvd_trans` (through `QPolyGcd.qdivides_iff_dvd`).

  FINDINGS. All true as stated; nothing vacuous. `qsqfree_mul_copr`'s hypotheses
  `qnorm A ≠ []`, `qnorm B ≠ []` are unnecessary: a squarefree product is nonzero, so both
  factors are (`qsqfree_mul_copr'`). The header's target (coprimality of distinct cyclotomic
  factors of `X^n − 1`) is not proved in the Rocq file. Rocq axiom-free; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.QPolyDeriv
import TDLean.Spectral.QPolyMul
import TDLean.Spectral.QPolyCoprime
import TDLean.Spectral.QPolyRoot
import Mathlib.FieldTheory.Perfect

namespace TDLean.Spectral.QPolySqfree

open scoped Polynomial
open Polynomial TDLean.Spectral.QPoly TDLean.Spectral.QPolyDeg TDLean.Spectral.QPolyGcd
  TDLean.Spectral.QPolyCoeffPIT TDLean.Spectral.QPolyCoprime

/-! ## Small helpers -/

theorem toPoly_qconst (c : ℚ) : toPoly (qconst c) = C c := by simp [qconst, toPoly]

/-- ORACLE: spectral-theory/QPolySqfree.v : qnat_pos_nz. -/
theorem qnat_pos_nz (n : ℕ) (hn : 1 ≤ n) : qnat n ≠ 0 := by
  unfold qnat; exact_mod_cast (show n ≠ 0 by omega)

/-- ORACLE: spectral-theory/QPolySqfree.v : qcoeff_qconst_hi. -/
theorem qcoeff_qconst_hi (c : ℚ) (i : ℕ) (hi : 1 ≤ i) : qcoeff (qconst c) i = 0 := by
  rw [qcoeff_eq_coeff, toPoly_qconst, coeff_C, if_neg (by omega)]

/-- ORACLE: spectral-theory/QPolySqfree.v : qcoeff_qmonom_n. -/
theorem qcoeff_qmonom_n (n : ℕ) : qcoeff (qmonom n) n = 1 := by
  rw [qcoeff_eq_coeff, toPoly_qmonom, coeff_X_pow_self]

/-- ORACLE: spectral-theory/QPolySqfree.v : qnorm_const_nz. -/
theorem qnorm_const_nz (c : ℚ) (hc : c ≠ 0) : qnorm (qconst c) = [c] := by
  simp [qconst, qnorm, consNorm, qnonzero, hc]

/-- ORACLE: spectral-theory/QPolySqfree.v : qXn1_nonzero. -/
theorem qXn1_nonzero (n : ℕ) (hn : 1 ≤ n) : qnorm (qXn1 n) ≠ [] := by
  rw [Ne, qnorm_eq_nil_iff, toPoly_qXn1, sub_eq_zero]
  intro h
  have := congrArg natDegree h
  rw [natDegree_X_pow, natDegree_one] at this
  omega

/-- ORACLE: spectral-theory/QPolySqfree.v : qdivides_nonzero. -/
theorem qdivides_nonzero (h M : qpoly) (hd : qdivides h M) (hM : qnorm M ≠ []) :
    qnorm h ≠ [] := by
  rw [Ne, qnorm_eq_nil_iff] at hM ⊢
  rw [qdivides_iff_dvd] at hd
  intro h0; rw [h0, zero_dvd_iff] at hd; exact hM hd

/-- ORACLE: spectral-theory/QPolySqfree.v : qdivides_trans. -/
theorem qdivides_trans (a b c : qpoly) (hab : qdivides a b) (hbc : qdivides b c) :
    qdivides a c := by
  rw [qdivides_iff_dvd] at *; exact dvd_trans hab hbc

/-- ORACLE: spectral-theory/QPolySqfree.v : qmul_lead_nz. -/
theorem qmul_lead_nz (h r : qpoly) (hh : qnorm h ≠ []) (hr : qnorm r ≠ []) :
    qcoeff (qmul h r) (qdeg h + qdeg r) ≠ 0 := by
  rw [Ne, qnorm_eq_nil_iff] at hh hr
  rw [qcoeff_eq_coeff, toPoly_qmul, qdeg_eq_natDegree, qdeg_eq_natDegree,
    coeff_mul_degree_add_degree]
  exact mul_ne_zero (leadingCoeff_ne_zero.2 hh) (leadingCoeff_ne_zero.2 hr)

/-- ORACLE: spectral-theory/QPolySqfree.v : divides_const_deg0.
A divisor of a nonzero constant is itself constant. -/
theorem divides_const_deg0 (h : qpoly) (c : ℚ) (hc : c ≠ 0) (hd : qdivides h (qconst c)) :
    qdegle h 0 := by
  rw [qdivides_iff_dvd, toPoly_qconst] at hd
  rw [qdegle_iff]
  have := natDegree_le_of_dvd hd (by simpa using hc)
  rwa [natDegree_C] at this

/-! ## Squarefreeness -/

/-- ORACLE: spectral-theory/QPolySqfree.v : qsqfree. -/
def qsqfree (M : qpoly) : Prop := ∀ h, qdivides (qmul h h) M → qdegle h 0

/-- The bridge: Rocq's `qsqfree` is mathlib's `Squarefree` in `ℚ[X]`, for every list. -/
theorem qsqfree_iff_squarefree (M : qpoly) : qsqfree M ↔ Squarefree (toPoly M) := by
  constructor
  · intro H x hx
    have hM : toPoly M ≠ 0 := by
      intro h0
      obtain ⟨l, hl⟩ := QPoly.toPoly_surjective X
      have := H l (by rw [qdivides_iff_dvd, h0]; exact dvd_zero _)
      rw [qdegle_iff, hl, natDegree_X] at this
      omega
    obtain ⟨h, rfl⟩ := QPoly.toPoly_surjective x
    have hdeg := H h (by rwa [qdivides_iff_dvd, toPoly_qmul])
    rw [qdegle_iff] at hdeg
    have hh0 : toPoly h ≠ 0 := by
      rintro h0; rw [h0, zero_mul, zero_dvd_iff] at hx; exact hM hx
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hh0, Nat.le_zero.1 hdeg]
    rfl
  · intro H h hd
    rw [qdivides_iff_dvd, toPoly_qmul] at hd
    rw [qdegle_iff, natDegree_eq_zero_of_isUnit (H _ hd)]

/-- Over the perfect field `ℚ`, `qsqfree` is also `Polynomial.Separable`. -/
theorem qsqfree_iff_separable (M : qpoly) : qsqfree M ↔ (toPoly M).Separable := by
  rw [qsqfree_iff_squarefree, PerfectField.separable_iff_squarefree]

/-- ORACLE: spectral-theory/QPolySqfree.v : qsqfree_Xn1. `X^n − 1` is squarefree, `n ≥ 1`. -/
theorem qsqfree_Xn1 (n : ℕ) (hn : 1 ≤ n) : qsqfree (qXn1 n) :=
  (qsqfree_iff_squarefree _).2 (QPolyDeriv.squarefree_Xn1 n hn)

/-- `qsqfree_mul_copr` without the nonzero hypotheses. -/
theorem qsqfree_mul_copr' (A B : qpoly) (hsq : qsqfree (qmul A B)) : qcopr A B := by
  rw [qsqfree_iff_squarefree, toPoly_qmul] at hsq
  rw [qcopr_iff_isCoprime]
  exact isRelPrime_iff_isCoprime.1 (IsRelPrime.of_squarefree_mul hsq)

/-- ORACLE: spectral-theory/QPolySqfree.v : qsqfree_mul_copr.
A squarefree product has coprime factors. -/
theorem qsqfree_mul_copr (A B : qpoly) (hsq : qsqfree (qmul A B)) (_hA : qnorm A ≠ [])
    (_hB : qnorm B ≠ []) : qcopr A B :=
  qsqfree_mul_copr' A B hsq

end TDLean.Spectral.QPolySqfree
