/-
  TDLean.PureReal.CLowPt308 -- **H343: square roots of inequalities and `‖ab‖ ≥ ½‖a‖‖b‖`, with no axioms at all** (the
  parts of `TDLean.Constructive.CxLowPt` the height-308 chain uses): `C.le_of_sq_le_nn`, `C.nsq_ge_half`,
  `C.norm_mul_ge`, with `R.le_of_sq_le_pos` (from `TDLean.Constructive.CxLem13B`).

  Guards: `TDLean/Audit/PureRealWave443.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaInt308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `x² ≤ y²`, `x ≥ 0`, `y > 0` give `x ≤ y`. -/
theorem R.le_of_sq_le_pos {x y : R} (hy : R.PosBound y) (hx : R.Le (R.ofQ 0) x) (h : R.Le (x * x) (y * y)) : R.Le x y :=
  R.le_of_le_imp fun hyx => by
    have h1 : R.Le (y * x) (y * y) := R.le_trans (R.mul_le_mul_right_r hyx hx) h
    have hi := R.inv_nonneg hy
    have h2 := R.mul_le_mul_left hi h1
    have hm := R.mul_inv y hy
    have e1 : R.Eqv x (R.inv y hy * (y * x)) :=
      R.eqv_trans (RE.eqvQ [x] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) (by decide +kernel))
        (R.eqv_trans (R.mul_respects (R.eqv_symm hm) (R.eqv_refl _))
          (RE.eqvQ [y, R.inv y hy, x] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
            (by decide +kernel)))
    have e2 : R.Eqv (R.inv y hy * (y * y)) y :=
      R.eqv_trans (RE.eqvQ [y, R.inv y hy] (e1 := .mul (.var 1) (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 0))
        (by decide +kernel))
        (R.eqv_trans (R.mul_respects hm (R.eqv_refl _)) (RE.eqvQ [y] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (by decide +kernel)))
    exact R.le_of_eqv_of_le e1 (R.le_of_le_of_eqv h2 e2)


theorem le_of_sq_le_nn {x y : R} (hx : R.Le (R.ofQ 0) x) (hy : R.Le (R.ofQ 0) y) (h : R.Le (y * y) (x * x)) : R.Le y x := by
  refine R.le_of_le_add_small (c := 1) fun n => ?_
  have hε : R.Le (R.ofQ 0) (R.ofQ (qn 1 * invSucc n)) := R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg 1) (Q.invSucc_nonneg n))
  have hpos : R.Le (R.ofQ (invSucc n)) (x + R.ofQ (qn 1 * invSucc n)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc n)) (e2 := .add (.const 0) (.const (qn 1 * invSucc n)))
      fun _ => show Q.Eqv (invSucc n) (0 + qn 1 * invSucc n) by generalize invSucc n = i; pring)) (R.add_le_add hx (R.le_refl _))
  refine R.le_of_sq_le_pos (R.posBound_of_ge n hpos) hy (R.le_trans h ?_)
  generalize R.ofQ (qn 1 * invSucc n) = e at hε ⊢
  have e1 : R.Eqv (x * x) (x * x + R.ofQ 0) := RE.eqvQ [x * x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel)
  have e2 : R.Eqv (x * x + (R.ofQ (qn 2) * x * e + e * e)) ((x + e) * (x + e)) :=
    RE.eqvQ [x, e] (e1 := .add (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.const (qn 2)) (.var 0)) (.var 1)) (.mul (.var 1) (.var 1))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (by decide +kernel)
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.add_le_add (R.le_refl _) (R.add_nonneg' (R.mul_nonneg (R.mul_nonneg
    (R.ofQ_le (Q.ofNat_nonneg 2)) hx) hε) (R.mul_nonneg hε hε))) (R.le_of_eqv e2))

/-- `‖z‖² ≤ 2|z|²`. -/
theorem nsq_ge_half (z : C) : R.Le (n1 z * n1 z) (R.ofQ (qn 2) * normSq z) := norm_sq_le_two z

/-- **`‖ab‖ ≥ ½‖a‖‖b‖`** in the `ℓ¹` norm. -/
theorem norm_mul_ge (a b : C) : R.Le (R.ofQ (invSucc 1) * (n1 a * n1 b)) (n1 (a * b)) := by
  refine le_of_sq_le_nn (n1_nonneg _) (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 1)) (R.mul_nonneg (n1_nonneg _) (n1_nonneg _))) ?_
  refine R.le_trans ?_ (normSq_le_norm_sq _)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (normSq_mul a b)))
  have ha := nsq_ge_half a
  have hb := nsq_ge_half b
  have h2 := rmul_le2 ha hb (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) (normSq_nn _)) (R.mul_nonneg (n1_nonneg _) (n1_nonneg _))
  have e1 : R.Eqv (R.ofQ (invSucc 1) * (n1 a * n1 b) * (R.ofQ (invSucc 1) * (n1 a * n1 b)))
      (R.ofQ (invSucc 3 * invSucc 0) * ((n1 a * n1 a) * (n1 b * n1 b))) :=
    RE.eqvQ [n1 a, n1 b] (e1 := .mul (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 1))) (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 1))))
      (e2 := .mul (.const (invSucc 3 * invSucc 0)) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (by decide +kernel)
  have e2 : R.Eqv (R.ofQ (invSucc 3 * invSucc 0) * ((R.ofQ (qn 2) * normSq a) * (R.ofQ (qn 2) * normSq b))) (normSq a * normSq b) :=
    RE.eqvQ [normSq a, normSq b] (e1 := .mul (.const (invSucc 3 * invSucc 0)) (.mul (.mul (.const (qn 2)) (.var 0)) (.mul (.const (qn 2)) (.var 1))))
      (e2 := .mul (.var 0) (.var 1)) (by decide +kernel)
  exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg 3) (Q.invSucc_nonneg 0))) h2)
    (R.le_of_eqv e2))

end C

end TDLean.PureReal
