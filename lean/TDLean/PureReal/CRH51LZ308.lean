/-
  TDLean.PureReal.CRH51LZ308 -- **H275: located zeros on the critical line, with no axioms at all** (the first section of
  `TDLean.Constructive.CxRH51`, the part the zero tables `CxZeroT100`/`CxZeroT235` use): a zero `ζ(½ + iγ) = 0` with
  `γ ∈ [a, b]` (`C.LZ`), `ξ(¼ ± iγ/2) = 0`, the bounds of `Im(¼ + iγ/2)`, the deviation from the centre (`C.im_dev`),
  apartness from the imaginary parts (`C.apart_of_im_gap`), and two rational identities of the RH-51 theorem.
  The rest of `CxRH51` (the rectangle `r₅₁₅`, the twenty-zero table, `rh_upto_51`) needs `CxWindSimple` and is not here.

  Guards: `TDLean/Audit/PureRealWave322.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZeroList50308
import TDLean.PureReal.CWindLin308
import TDLean.PureReal.CDivZero308
import TDLean.PureReal.CWindNonneg308
import TDLean.PureReal.CZPtGen308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- A zero `ζ(½ + iγ) = 0` with `γ ∈ [a, b]`. -/
structure LZ (a b : Q) where
  γ : R
  h1 : R.Le (R.ofQ a) γ
  h2 : R.Le γ (R.ofQ b)
  h0 : Eqv (zLine γ) (ofR (R.ofQ 0))

theorem conj_zero_w : Eqv (conj (ofR (R.ofQ 0))) (ofR (R.ofQ 0)) :=
  ⟨R.eqv_refl _, RE.eqvQ [] (e1 := .neg (.const 0)) (e2 := .const 0) (by decide +kernel)⟩

/-- `ξ(¼ + iγ/2) = 0`. -/
theorem xi_zero_lz {a b : Q} (L : LZ a b) : Eqv (Xi (wLine L.γ)) (ofR (R.ofQ 0)) :=
  eqv_trans (Xi_zGam L.γ) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) L.h0)
    (mul_zero_eqv _))) (mul_zero_eqv _))

/-- `ξ(¼ − iγ/2) = 0`. -/
theorem xi_zero_lzC {a b : Q} (L : LZ a b) : Eqv (Xi (conj (wLine L.γ))) (ofR (R.ofQ 0)) :=
  eqv_trans (eqv_symm (cj_Xi _)) (eqv_trans (conj_respects (xi_zero_lz L)) conj_zero_w)

theorem halfw_nonneg : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (Q.invSucc_nonneg 1)

/-- `a/2 ≤ Im(¼ + iγ/2) ≤ b/2`. -/
theorem lz_im_lo {a b : Q} (L : LZ a b) : R.Le (R.ofQ (a * invSucc 1)) (wLine L.γ).im :=
  R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (ofQ_mulW _ _)) (R.mul_comm _ _)) (R.mul_le_mul_left halfw_nonneg L.h1)
theorem lz_im_hi {a b : Q} (L : LZ a b) : R.Le (wLine L.γ).im (R.ofQ (b * invSucc 1)) :=
  R.le_of_le_of_eqv (R.mul_le_mul_left halfw_nonneg L.h2) (R.eqv_trans (R.mul_comm _ _) (ofQ_mulW _ _))
theorem lzC_im_lo {a b : Q} (L : LZ a b) : R.Le (R.ofQ (-(b * invSucc 1))) (conj (wLine L.γ)).im :=
  R.le_of_eqv_of_le (R.eqv_symm (negq _)) (R.neg_le_neg (lz_im_hi L))
theorem lzC_im_hi {a b : Q} (L : LZ a b) : R.Le (conj (wLine L.γ)).im (R.ofQ (-(a * invSucc 1))) :=
  R.le_of_le_of_eqv (R.neg_le_neg (lz_im_lo L)) (negq _)

theorem lz_re {a b : Q} (L : LZ a b) : (wLine L.γ).re = R.ofQ (invSucc 3) := rfl
theorem lzC_re {a b : Q} (L : LZ a b) : (conj (wLine L.γ)).re = R.ofQ (invSucc 3) := rfl

theorem im_dev_q1 (a b : Q) : Q.Eqv (b * invSucc 1 + -((a + b) * invSucc 3)) ((b + -a) * invSucc 3) := by pring
theorem im_dev_q2 (a b : Q) : Q.Eqv ((a + b) * invSucc 3 + -(a * invSucc 1)) ((b + -a) * invSucc 3) := by pring

/-- `|Im z − (a+b)/4| ≤ (b−a)/4` from `a/2 ≤ Im z ≤ b/2`. -/
theorem im_dev {y : R} {a b : Q} (h1 : R.Le (R.ofQ (a * invSucc 1)) y) (h2 : R.Le y (R.ofQ (b * invSucc 1))) :
    R.Le (R.abs (y + -R.ofQ ((a + b) * invSucc 3))) (R.ofQ ((b + -a) * invSucc 3)) := by
  refine R.abs_le_of_both' ?_ ?_
  · exact R.le_of_le_of_eqv (R.add_le_add h2 (R.le_refl _)) (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _))
      (R.eqv_trans R.ofQ_add (R.ofQ_eqv (im_dev_q1 a b))))
  · refine R.le_of_eqv_of_le (RE.eqvQ [y, R.ofQ ((a + b) * invSucc 3)] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) (by decide +kernel)) ?_
    exact R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _))
      (R.eqv_trans R.ofQ_add (R.ofQ_eqv (im_dev_q2 a b))))

/-! ## Apartness from the imaginary parts -/

theorem apart_of_im_gap {z w : C} {hi lo : Q} (hz : R.Le z.im (R.ofQ hi)) (hw : R.Le (R.ofQ lo) w.im)
    (h : Q.Le (hi + invSucc 3) lo) : R.Le (R.ofQ (invSucc 3)) (n1 (z + -w)) :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqvQ [R.ofQ hi, R.ofQ lo] (e1 := .const (invSucc 3))
      (e2 := .add (.add (.var 0) (.const (invSucc 3))) (.neg (.var 0))) (by decide +kernel))
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le h)) (R.le_refl _))
      (R.le_trans (R.add_le_add hw (R.neg_le_neg hz)) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_trans (R.abs_respects
        (RE.eqvQ [w.im, z.im] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) (by decide +kernel)))
        (R.abs_neg_eqv _))))))) (abs_im_le (z + -w))

/-! ## Rational identities of the RH-51 theorem -/

theorem q_two_quarter (k : Nat) : Q.Eqv (invSucc (4 * k + 3) + invSucc (4 * k + 3)) (invSucc (2 * k + 1)) := by pring

theorem q_small_one (k : Nat) : Q.Eqv (invSucc k) (0 + qn 1 * invSucc k) := by pring

end C

end TDLean.PureReal
