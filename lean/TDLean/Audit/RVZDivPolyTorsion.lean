import TDLean.Audit.RVZDivPolyZSMul

/-!
# RVZ T4a: torsion points are exactly the zeros of the division polynomials

Route T, milestone M3, item T4a of `docs/rvz_scoping.md` §4.1.

From the ported multiplication formula `WeierstrassCurve.zsmul_eq_smulEval`
(`n • P = [φₙ(P) : ωₙ(P) : ψₙ(P)]` in Jacobian coordinates, Mathlib draft PR #41197,
ported in `TDLean.Audit.RVZDivPolyZSMul`) we get, for a Weierstrass curve `W` over any field
and an affine nonsingular point `P = (x, y)`:

* `zsmul_some_eq_zero_iff : n • P = 0 ↔ ψₙ(x, y) = 0`;
* `evalEval_ψ_sq : ψₙ(x, y)² = ΨSqₙ(x)` (on the curve);
* `zsmul_some_eq_zero_iff_ΨSq : n • P = 0 ↔ ΨSqₙ(x) = 0` (univariate, no 2-torsion caveat);
* `zsmul_some_eq_zero_iff_preΨ_odd : n • P = 0 ↔ preΨₙ(x) = 0` for odd `n`.

Classical (Audit tier).
-/

namespace WeierstrassCurve

open Polynomial

open scoped Polynomial.Bivariate

section Ring

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- On the curve, a bivariate polynomial and anything congruent to it modulo the Weierstrass
polynomial have the same value. -/
lemma evalEval_eq_of_mk_eq {x y : R} (h : W.toAffine.Equation x y) {p q : R[X][Y]}
    (hpq : Affine.CoordinateRing.mk W p = Affine.CoordinateRing.mk W q) :
    p.evalEval x y = q.evalEval x y := by
  have hd : W.toAffine.polynomial ∣ p - q := AdjoinRoot.mk_eq_mk.mp hpq
  obtain ⟨r, hr⟩ := hd
  have h0 : W.toAffine.polynomial.evalEval x y = 0 := h
  have : (p - q).evalEval x y = 0 := by
    rw [hr, evalEval_mul, h0, zero_mul]
  rw [evalEval_sub, sub_eq_zero] at this
  exact this

/-- `ψₙ(x, y)² = ΨSqₙ(x)` at a point of the curve. -/
lemma evalEval_ψ_sq {x y : R} (h : W.toAffine.Equation x y) (n : ℤ) :
    (W.ψ n).evalEval x y ^ 2 = (W.ΨSq n).eval x := by
  rw [← evalEval_pow, ← evalEval_C x y (W.ΨSq n)]
  apply W.evalEval_eq_of_mk_eq h
  rw [map_pow, Affine.CoordinateRing.mk_ψ, Affine.CoordinateRing.mk_Ψ_sq]

end Ring

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)

/-- A Jacobian point represented by `P` maps to the affine zero iff `P` has `Z = 0`. -/
lemma toAffineLift_eq_zero_iff {Q : Jacobian.Point W} {P : Fin 3 → F} (hQ : Q.point = ⟦P⟧) :
    Q.toAffineLift = 0 ↔ P 2 = 0 := by
  obtain @⟨Qp, hQn⟩ := Q
  simp only at hQ
  subst hQ
  by_cases h0 : P 2 = 0
  · exact iff_of_true (Jacobian.Point.toAffineLift_of_Z_eq_zero hQn h0) h0
  · refine iff_of_false ?_ h0
    rw [Jacobian.Point.toAffineLift_of_Z_ne_zero h0]
    exact Affine.Point.some_ne_zero _

/-- **T4a.** `n • P = 0` iff `ψₙ` vanishes at `P = (x, y)`. -/
theorem zsmul_some_eq_zero_iff {x y : F} (h : W.toAffine.Nonsingular x y) (n : ℤ) :
    n • (Affine.Point.some x y h) = 0 ↔ (W.ψ n).evalEval x y = 0 := by
  have key := W.zsmul_eq_smulEval h n
  let e := Jacobian.Point.toAffineAddEquiv W
  have he : e (Jacobian.Point.fromAffine (Affine.Point.some x y h)) = Affine.Point.some x y h :=
    e.right_inv _
  have hn : n • Affine.Point.some x y h =
      Jacobian.Point.toAffineLift (n • Jacobian.Point.fromAffine (Affine.Point.some x y h)) :=
    calc n • Affine.Point.some x y h
        = n • e (Jacobian.Point.fromAffine (Affine.Point.some x y h)) := by rw [he]
      _ = e (n • Jacobian.Point.fromAffine (Affine.Point.some x y h)) := (map_zsmul e n _).symm
      _ = _ := rfl
  rw [hn]
  exact toAffineLift_eq_zero_iff W key

/-- **T4a (univariate form).** `n • P = 0` iff `ΨSqₙ(x(P)) = 0`. -/
theorem zsmul_some_eq_zero_iff_ΨSq {x y : F} (h : W.toAffine.Nonsingular x y) (n : ℤ) :
    n • (Affine.Point.some x y h) = 0 ↔ (W.ΨSq n).eval x = 0 := by
  rw [zsmul_some_eq_zero_iff, ← W.evalEval_ψ_sq h.1, sq_eq_zero_iff]

/-- **T4a (odd `n`).** For odd `n`, `n • P = 0` iff `preΨₙ(x(P)) = 0`. -/
theorem zsmul_some_eq_zero_iff_preΨ_odd {x y : F} (h : W.toAffine.Nonsingular x y) (m : ℕ) :
    ((2 * m + 1 : ℕ) : ℤ) • (Affine.Point.some x y h) = 0 ↔
      (W.preΨ ((2 * m + 1 : ℕ) : ℤ)).eval x = 0 := by
  rw [zsmul_some_eq_zero_iff_ΨSq, ΨSq_ofNat, preΨ_ofNat,
    if_neg (Nat.not_even_two_mul_add_one m), mul_one, eval_pow, sq_eq_zero_iff]

end WeierstrassCurve

/-! Axioms. -/
#print axioms WeierstrassCurve.zsmul_eq_smulEval
#print axioms WeierstrassCurve.zsmul_some_eq_zero_iff
#print axioms WeierstrassCurve.zsmul_some_eq_zero_iff_ΨSq
#print axioms WeierstrassCurve.zsmul_some_eq_zero_iff_preΨ_odd
