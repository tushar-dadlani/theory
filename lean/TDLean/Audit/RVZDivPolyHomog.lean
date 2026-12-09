import TDLean.Audit.RVZDivPolyEDS

/-!
# RVZ T4c, part 1: homogeneity of normalised EDS

`normEDS_homog : L · normEDS (L³b) (L⁸c) (L¹²d) n = L^{n²} · normEDS b c d n` in any commutative ring.

This is how division polynomials transform under `(X, Y) ↦ (u²X + r, u³Y + t)`: `ψₙ ↦ u^{n² − 1} ψₙ`.
Proof: in the universal ring `ℤ[L, b, c, d]` both sides are elliptic sequences (`IsEllSequence.normEDS`,
`IsEllSequence.smul`, and the relation is homogeneous of degree `2(m² + n² + r²)`) with equal first four terms,
so they agree by `IsEllSequence.ext` (ported from Mathlib PR #41197); then specialise.
Classical (Audit tier).
-/

open MvPolynomial

open scoped nonZeroDivisors

namespace TDLean.Audit.RVZDivPolyHomog

lemma natAbs_sq_add (m n r : ℤ) :
    (m + n).natAbs ^ 2 + (m - n).natAbs ^ 2 + 2 * r.natAbs ^ 2 =
      2 * (m.natAbs ^ 2 + n.natAbs ^ 2 + r.natAbs ^ 2) := by
  have h : (((m + n).natAbs ^ 2 + (m - n).natAbs ^ 2 + 2 * r.natAbs ^ 2 : ℕ) : ℤ) =
      ((2 * (m.natAbs ^ 2 + n.natAbs ^ 2 + r.natAbs ^ 2) : ℕ) : ℤ) := by
    push_cast [sq_abs]; ring
  exact_mod_cast h

/-- The sequence `n ↦ L^{n²} W(n)` is elliptic if `W` is. -/
lemma isEllSequence_pow_mul {R : Type*} [CommRing R] (L : R) {W : ℤ → R} (hW : IsEllSequence W) :
    IsEllSequence (fun n => L ^ (n.natAbs ^ 2) * W n) := by
  intro m n r
  have hN := hW m n r
  have e1 := natAbs_sq_add m n r
  have e2 := natAbs_sq_add m r n
  have e3 := natAbs_sq_add n r m
  calc L ^ ((m + n).natAbs ^ 2) * W (m + n) * (L ^ ((m - n).natAbs ^ 2) * W (m - n)) *
        (L ^ (r.natAbs ^ 2) * W r) ^ 2
      = L ^ ((m + n).natAbs ^ 2 + (m - n).natAbs ^ 2 + 2 * r.natAbs ^ 2) *
          (W (m + n) * W (m - n) * W r ^ 2) := by ring
    _ = L ^ (2 * (m.natAbs ^ 2 + n.natAbs ^ 2 + r.natAbs ^ 2)) *
          (W (m + r) * W (m - r) * W n ^ 2 - W (n + r) * W (n - r) * W m ^ 2) := by rw [e1, hN]
    _ = L ^ ((m + r).natAbs ^ 2 + (m - r).natAbs ^ 2 + 2 * n.natAbs ^ 2) *
          (W (m + r) * W (m - r) * W n ^ 2) -
        L ^ ((n + r).natAbs ^ 2 + (n - r).natAbs ^ 2 + 2 * m.natAbs ^ 2) *
          (W (n + r) * W (n - r) * W m ^ 2) := by
          rw [e2, e3, mul_sub]
          ring
    _ = _ := by ring

/-- Universal case. -/
lemma normEDS_homog_univ :
    (X 0 : MvPolynomial (Fin 4) ℤ) • normEDS ((X 0 : MvPolynomial (Fin 4) ℤ) ^ 3 * X 1)
        ((X 0 : MvPolynomial (Fin 4) ℤ) ^ 8 * X 2) ((X 0 : MvPolynomial (Fin 4) ℤ) ^ 12 * X 3) =
      fun n => (X 0 : MvPolynomial (Fin 4) ℤ) ^ (n.natAbs ^ 2) * normEDS (X 1) (X 2) (X 3) n := by
  have hL : (X 0 : MvPolynomial (Fin 4) ℤ) ≠ 0 := X_ne_zero _
  have hB : (X 1 : MvPolynomial (Fin 4) ℤ) ≠ 0 := X_ne_zero _
  apply IsEllSequence.ext (IsEllSequence.normEDS.smul _)
    (isEllSequence_pow_mul _ IsEllSequence.normEDS)
  · simp only [Pi.smul_apply, normEDS_one, smul_eq_mul, mul_one]
    exact mem_nonZeroDivisors_of_ne_zero hL
  · simp only [Pi.smul_apply, normEDS_two, smul_eq_mul]
    exact mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hL (mul_ne_zero (pow_ne_zero _ hL) hB))
  all_goals simp only [Pi.smul_apply, smul_eq_mul, normEDS_one, normEDS_two, normEDS_three,
    normEDS_four]
  all_goals norm_num
  all_goals ring

/-- **Homogeneity.** `L · normEDS (L³b) (L⁸c) (L¹²d) n = L^{n²} · normEDS b c d n`. -/
theorem normEDS_homog {R : Type*} [CommRing R] (L b c d : R) (n : ℤ) :
    L * normEDS (L ^ 3 * b) (L ^ 8 * c) (L ^ 12 * d) n = L ^ (n.natAbs ^ 2) * normEDS b c d n := by
  have h := congrFun normEDS_homog_univ n
  have h' := congrArg (aeval (R := ℤ) ![L, b, c, d]) h
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_normEDS_hc, aeval_X] at h'
  simpa using h'

end TDLean.Audit.RVZDivPolyHomog

/-! Axioms. -/
#print axioms TDLean.Audit.RVZDivPolyHomog.normEDS_homog
