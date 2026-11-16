/-
  TDLean.PureReal.CCritClose308 -- **H346: the closing inequality of Turing's criterion for any rectangle height, with no axioms at all** (the parts of `TDLean.Constructive.CxCritClose` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave446.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTheta344308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C


/-- **The closing inequality of Turing's criterion**, from bounds on its atoms: `D = y₂ − y₁ ≡ d`, the integral
  `I ≤ Iq`, `π/2 ≤ PH`, `π ≥ P`, the zero sum `S ≥ Sq`, the tiny `X ≤ xq` and the two absolute values. -/
theorem ccritc_re1 (s1 s2 s3 s4 : Q) :
    Q.Eqv ((((s1) + (s2)) + ((s1) + (s2))) + (((s3) + (s4)) + ((s3) + (s4)))) (s1 + s2 + (s1 + s2) + (s3 + s4 + (s3 + s4))) := by pring

def crit_closeG {s1 s2 s3 s4 y xq u d Iq Sq : Q} {Nf : Z} {D X α β I PH P S : R} (hd0 : Q.Le 0 d)
    (hS0q : Q.Le 0 Sq) (hN0 : Q.Le 0 (Q.ofZ (Nf + 1))) (hD : R.Eqv D (R.ofQ d))
    (hX : R.Le X (R.ofQ xq)) (hα : R.Eqv α (R.ofQ 0)) (hβ : R.Eqv β (R.ofQ d)) (hy : Q.Eqv y d)
    (hI : R.Le I (R.ofQ Iq)) (hPH : R.Le PH (R.ofQ qpiU)) (hP : R.Le (R.ofQ (qpiL + qpiL)) P)
    (hS : R.Le (R.ofQ Sq) S)
    (hu : Q.Le ((s1 + s2 + (s1 + s2) + (s3 + s4 + (s3 + s4)) + d * (xq + xq) + (d + d + (d + d)) * xq + (Iq + Iq) +
        d * (qpiU + qpiU) + -(2 * (qpiL + qpiL) * Sq)) + invSucc 0) u)
    (hv : Q.Le u (Q.ofZ (Nf + 1) * (d * (qpiL + qpiL)))) :
    R.Lt (R.ofQ s1 + R.ofQ s2 + (R.ofQ s1 + R.ofQ s2) + (R.ofQ s3 + R.ofQ s4 + (R.ofQ s3 + R.ofQ s4)) + D * (X + X) +
        (α * X + β * X + X * R.ofQ y + (α * X + β * X + X * R.ofQ y)) + (I + I) + D * (PH + PH) + -(R.ofQ 2 * P * S))
      (R.ofQ (Q.ofZ (Nf + 1)) * (D * P)) := by
  have hd : R.Le (R.ofQ 0) (R.ofQ d) := R.ofQ_le hd0
  have hπ0 : R.Le (R.ofQ 0) P := R.le_trans (R.ofQ_le (by decide)) hP
  have tS : R.Le (R.ofQ s1 + R.ofQ s2 + (R.ofQ s1 + R.ofQ s2) + (R.ofQ s3 + R.ofQ s4 + (R.ofQ s3 + R.ofQ s4)))
      (R.ofQ (s1 + s2 + (s1 + s2) + (s3 + s4 + (s3 + s4)))) :=
    R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.add (.const s1) (.const s2)) (.add (.const s1) (.const s2)))
      (.add (.add (.const s3) (.const s4)) (.add (.const s3) (.const s4))))
      (e2 := .const (s1 + s2 + (s1 + s2) + (s3 + s4 + (s3 + s4)))) fun v => ccritc_re1 s1 s2 s3 s4)
  have tDX : R.Le (D * (X + X)) (R.ofQ (d * (xq + xq))) :=
    R.le_trans (R.le_of_eqv (R.mul_respects hD (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left hd (R.add_le_add hX hX))
      (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm R.ofQ_add)) (R.ofQ_mulE _ _))))
  have tC : R.Le (α * X + β * X + X * R.ofQ y + (α * X + β * X + X * R.ofQ y)) (R.ofQ ((d + d + (d + d)) * xq)) := by
    have e : R.Eqv (α * X + β * X + X * R.ofQ y + (α * X + β * X + X * R.ofQ y)) (R.ofQ (d + d + (d + d)) * X) := by
      refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.mul_respects hα (R.eqv_refl _))
        (R.mul_respects hβ (R.eqv_refl _))) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv hy))) (R.add_respects (R.add_respects
        (R.mul_respects hα (R.eqv_refl _)) (R.mul_respects hβ (R.eqv_refl _))) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv hy)))) ?_
      have e1 : R.Eqv (R.ofQ 0 * X + R.ofQ d * X + X * R.ofQ d + (R.ofQ 0 * X + R.ofQ d * X + X * R.ofQ d))
          ((R.ofQ d + R.ofQ d + (R.ofQ d + R.ofQ d)) * X) :=
        RE.eqvQ [X, R.ofQ d] (e1 := .add (.add (.add (.mul (.const 0) (.var 0)) (.mul (.var 1) (.var 0))) (.mul (.var 0) (.var 1)))
          (.add (.add (.mul (.const 0) (.var 0)) (.mul (.var 1) (.var 0))) (.mul (.var 0) (.var 1))))
          (e2 := .mul (.add (.add (.var 1) (.var 1)) (.add (.var 1) (.var 1))) (.var 0)) (by decide +kernel)
      have e2 : R.Eqv (R.ofQ d + R.ofQ d + (R.ofQ d + R.ofQ d)) (R.ofQ (d + d + (d + d))) :=
        R.eqv_trans (R.add_respects (R.eqv_symm (ofQ_add' _ _)) (R.eqv_symm (ofQ_add' _ _))) (R.eqv_symm (ofQ_add' _ _))
      exact R.eqv_trans e1 (R.mul_respects e2 (R.eqv_refl _))
    have h4 : Q.Le 0 (d + d + (d + d)) := Q.add_nonneg (Q.add_nonneg hd0 hd0) (Q.add_nonneg hd0 hd0)
    exact R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_left (R.ofQ_le h4) hX) (R.le_of_eqv (R.ofQ_mulE _ _)))
  have tI : R.Le (I + I) (R.ofQ (Iq + Iq)) := R.le_trans (R.add_le_add hI hI) (R.le_of_eqv (R.eqv_symm R.ofQ_add))
  have tE : R.Le (D * (PH + PH)) (R.ofQ (d * (qpiU + qpiU))) :=
    R.le_trans (R.le_of_eqv (R.mul_respects hD (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left hd (R.add_le_add hPH hPH))
      (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm R.ofQ_add)) (R.ofQ_mulE _ _))))
  have tF : R.Le (-(R.ofQ 2 * P * S)) (R.ofQ (-(2 * (qpiL + qpiL) * Sq))) := by
    have m : R.Le (R.ofQ 2 * R.ofQ (qpiL + qpiL) * R.ofQ Sq) (R.ofQ 2 * P * S) :=
      rmul_le2 (R.mul_le_mul_left (R.ofQ_le (by decide : Q.Le 0 2)) hP) hS
        (R.mul_nonneg (R.ofQ_le (by decide : Q.Le 0 2)) hπ0) (R.ofQ_le hS0q)
    exact R.le_trans (R.neg_le_neg m) (R.le_of_eqv (R.eqv_trans (R.neg_respects (R.eqv_trans
      (R.mul_respects (R.ofQ_mulE _ _) (R.eqv_refl _)) (R.ofQ_mulE _ _))) (negq _)))
  have hL := R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add tS tDX) tC) tI) tE) tF
  have E : R.Eqv (R.ofQ (s1 + s2 + (s1 + s2) + (s3 + s4 + (s3 + s4))) + R.ofQ (d * (xq + xq)) + R.ofQ ((d + d + (d + d)) * xq) + R.ofQ (Iq + Iq) + R.ofQ (d * (qpiU + qpiU)) + R.ofQ (-(2 * (qpiL + qpiL) * Sq)))
      (R.ofQ ((s1 + s2 + (s1 + s2) + (s3 + s4 + (s3 + s4))) + (d * (xq + xq)) + ((d + d + (d + d)) * xq) + (Iq + Iq) + (d * (qpiU + qpiU)) + (-(2 * (qpiL + qpiL) * Sq)))) :=
    R.eqv_trans (R.add_respects (R.eqv_trans (R.add_respects (R.eqv_trans (R.add_respects (R.eqv_trans
    (R.add_respects (R.eqv_symm (ofQ_add' _ _)) (R.eqv_refl _)) (R.eqv_symm (ofQ_add' _ _))) (R.eqv_refl _))
    (R.eqv_symm (ofQ_add' _ _))) (R.eqv_refl _)) (R.eqv_symm (ofQ_add' _ _))) (R.eqv_refl _)) (R.eqv_symm (ofQ_add' _ _))
  refine R.lt_of_le_q (d := 0) (R.le_trans hL (R.le_of_eqv E)) hu ?_
  refine R.le_trans (R.ofQ_le hv) (R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (R.mul_le_mul_left (R.ofQ_le hN0) ?_))
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (R.le_trans (R.mul_le_mul_left hd hP)
    (R.le_of_eqv (R.mul_respects (R.eqv_symm hD) (R.eqv_refl _))))

end C

end TDLean.PureReal
