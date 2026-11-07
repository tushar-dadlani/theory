/-
  TDLean.PureReal.CThetaQuad -- **H114: the quadratic remainder of a theta term, with no axioms at all** (the parts of
  `TDLean.Constructive.CxThetaQuad` the RH chain uses): `|e^w − 1 − w| ≤ |w|²e^{|w|}/2`, `|e^w − 1| ≤ |w|e^{|w|}`
  (`C.exp_rem1`, `C.exp_rem0`, and the real forms `C.rexp_rem1`, `C.rexp_rem0`), and for `Φ(x) = e^{vx − Ce^x}`
  (`C.thPhi`) the bound of `Φ(x) − Φ(m) − Φ'(m)(x − m)` from rational data (**`C.quad_rem`**), the input of the midpoint
  rule `C.midpt`.

  Guards: `TDLean/Audit/PureRealWave154.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CMidpoint

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem er1_alg (a b : Q) : Q.Eqv (1 * qn 1 * invSucc 0 * qn 1 * invSucc 1 * (1 * a * a * b)) (invSucc 1 * (a * a * b)) := by
  pring

theorem er0_alg (a b : Q) : Q.Eqv (1 * qn 1 * invSucc 0 * (1 * a * b)) (a * b) := by pring

/-- `|e^w − 1 − w| ≤ |w|² e^{|w|}/2`. -/
theorem exp_rem1 (w : C) :
    R.Le (n1 (cexp w + -(ofR (R.ofQ 1) + w))) (R.ofQ (invSucc 1) * (n1 w * n1 w * R.exp (n1 w))) := by
  have h := exp_remKs w 1
  have e1 : Eqv (ecoef 1) (ofR (R.ofQ 1)) := ofR_respects' (R.ofQ_eqv (show Q.Eqv (tm (qn 1) 1) 1 by decide))
  have e : Eqv (psumN ecoef w 1) (ofR (R.ofQ 1) + w) := by
    show Eqv (ecoef 0 * pow w 0 + ecoef 1 * (pow w 0 * w)) _
    exact add_respects (one_mul_eqv _) (eqv_trans (mul_respects e1 (one_mul_eqv w)) (one_mul_eqv w))
  refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm e)))) (R.le_trans h ?_)
  refine R.le_of_eqv ?_
  show R.Eqv (R.ofQ (tm (qn 1) 2) * (R.ofQ 1 * n1 w * n1 w * R.exp (n1 w))) _
  exact RE.eqv [n1 w, R.exp (n1 w)] (e1 := .mul (.const (tm (qn 1) 2)) (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 1)))
    (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.var 0) (.var 0)) (.var 1))) fun v => er1_alg (v 0) (v 1)

/-- `|e^w − 1| ≤ |w| e^{|w|}`. -/
theorem exp_rem0 (w : C) : R.Le (n1 (cexp w + -ofR (R.ofQ 1))) (n1 w * R.exp (n1 w)) := by
  have h := exp_remKs w 0
  have e : Eqv (psumN ecoef w 0) (ofR (R.ofQ 1)) := one_mul_eqv _
  refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm e)))) (R.le_trans h ?_)
  refine R.le_of_eqv ?_
  show R.Eqv (R.ofQ (tm (qn 1) 1) * (R.ofQ 1 * n1 w * R.exp (n1 w))) _
  exact RE.eqv [n1 w, R.exp (n1 w)] (e1 := .mul (.const (tm (qn 1) 1)) (.mul (.mul (.const 1) (.var 0)) (.var 1)))
    (e2 := .mul (.var 0) (.var 1)) fun v => er0_alg (v 0) (v 1)

theorem ofR_sub1 (E h : R) : Eqv (ofR E + -(ofR (R.ofQ 1) + ofR h)) (ofR (E + -(R.ofQ 1 + h))) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.add (.const 0) (.const 0)))) (e2 := .const 0) fun _ =>
    show Q.Eqv (0 + -(0 + 0)) 0 by decide⟩

theorem ofR_sub0 (E : R) : Eqv (ofR E + -ofR (R.ofQ 1)) (ofR (E + -R.ofQ 1)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ =>
    show Q.Eqv (0 + -0) 0 by decide⟩

/-- Real form: `|e^h − 1 − h| ≤ h² e^{|h|}/2`. -/
theorem rexp_rem1 (h : R) : R.Le (R.abs (R.exp h + -(R.ofQ 1 + h))) (R.ofQ (invSucc 1) * (R.abs h * R.abs h * R.exp (R.abs h))) := by
  have r := exp_rem1 (ofR h)
  have e : Eqv (cexp (ofR h) + -(ofR (R.ofQ 1) + ofR h)) (ofR (R.exp h + -(R.ofQ 1 + h))) :=
    eqv_trans (add_respects (cexp_ofR h) (eqv_refl _)) (ofR_sub1 _ _)
  refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (n1_respects e) (n1_ofR _))) (R.le_trans r (R.le_of_eqv ?_))
  have hn := n1_ofR h
  exact R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects hn hn) (R.exp_respects hn))

/-- Real form: `|e^h − 1| ≤ |h| e^{|h|}`. -/
theorem rexp_rem0 (h : R) : R.Le (R.abs (R.exp h + -R.ofQ 1)) (R.abs h * R.exp (R.abs h)) := by
  have r := exp_rem0 (ofR h)
  have e : Eqv (cexp (ofR h) + -ofR (R.ofQ 1)) (ofR (R.exp h + -R.ofQ 1)) :=
    eqv_trans (add_respects (cexp_ofR h) (eqv_refl _)) (ofR_sub0 _)
  refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (n1_respects e) (n1_ofR _))) (R.le_trans r (R.le_of_eqv ?_))
  have hn := n1_ofR h
  exact R.mul_respects hn (R.exp_respects hn)

/-- `Φ(x) = e^{vx − Ce^x}`. -/
abbrev thPhi (v : C) (Cc x : R) : C := cexp (v * ofR x + -ofR (Cc * R.exp x))

def th_rem_algL : CE := .add (.add (.mul (.var 0) (.var 1)) (.neg (.var 0)))
  (.neg (.mul (.mul (.add (.var 2) (.neg (.var 3))) (.var 0)) (.var 5)))
def th_rem_algR : CE := .mul (.var 0) (.add (.add (.var 1) (.neg (.add (.ofQ 1) (.add (.mul (.var 2) (.var 5))
  (.neg (.mul (.var 3) (.add (.var 4) (.neg (.ofQ 1))))))))) (.neg (.mul (.var 3) (.add (.var 4) (.neg (.add (.ofQ 1) (.var 5)))))))

theorem th_rem_alg (P X V Cc EE H : C) :
    Eqv (P * X + -P + -(((V + -Cc) * P) * H))
      (P * ((X + -(ofR (R.ofQ 1) + (V * H + -(Cc * (EE + -ofR (R.ofQ 1)))))) + -(Cc * (EE + -(ofR (R.ofQ 1) + H))))) := by
  have e : Eqv (th_rem_algL.toC [P, X, V, Cc, EE, H]) (th_rem_algR.toC [P, X, V, Cc, EE, H]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem de_re (v0 v1 x m Cc Em Ed : Q) :
    Q.Eqv (v0 * x + -(v1 * 0) + -(Cc * (Em * Ed)))
      (v0 * m + -(v1 * 0) + -(Cc * Em) + (v0 * (x + -m) + -(v1 * 0) + -(Cc * Em * (Ed + -1) + -(0 * (0 + -0))))) := by
  pring

theorem de_im (v0 v1 x m Cc Em Ed : Q) :
    Q.Eqv (v0 * 0 + v1 * x + -0)
      (v0 * 0 + v1 * m + -0 + (v0 * 0 + v1 * (x + -m) + -(Cc * Em * (0 + -0) + 0 * (Ed + -1)))) := by
  pring

theorem delta_eqv (v : C) (Cc x m : R) :
    Eqv (v * ofR x + -ofR (Cc * (R.exp m * R.exp (x + -m))))
      ((v * ofR m + -ofR (Cc * R.exp m)) + (v * ofR (x + -m) + -(ofR (Cc * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1))))) :=
  ⟨RE.eqv [v.re, v.im, x, m, Cc, R.exp m, R.exp (x + -m)]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.mul (.var 4) (.mul (.var 5) (.var 6)))))
      (e2 := .add (.add (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.mul (.var 4) (.var 5))))
        (.add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 3)))) (.neg (.mul (.var 1) (.const 0))))
          (.neg (.add (.mul (.mul (.var 4) (.var 5)) (.add (.var 6) (.neg (.const 1))))
            (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))))
      fun v => de_re (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6),
   RE.eqv [v.re, v.im, x, m, Cc, R.exp m, R.exp (x + -m)]
      (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))) (.neg (.const 0)))
      (e2 := .add (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3))) (.neg (.const 0)))
        (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 2) (.neg (.var 3)))))
          (.neg (.add (.mul (.mul (.var 4) (.var 5)) (.add (.const 0) (.neg (.const 0))))
            (.mul (.const 0) (.add (.var 6) (.neg (.const 1))))))))
      fun v => de_im (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)⟩

theorem sq_le_of {a : R} {q : Q} (h0 : R.Le (R.ofQ 0) a) (h : R.Le a (R.ofQ q)) : R.Le (a * a) (R.ofQ (q * q)) :=
  R.le_trans (R.mul_le_mul_right_r h h0) (R.le_trans (R.mul_le_mul_left (R.le_trans h0 h) h) (R.le_of_eqv (R.ofQ_mulE q q)))

theorem qr_alg (Fm A δ eA Ce eδ : Q) :
    Q.Eqv (Fm * (invSucc 1 * (A * δ * (A * δ) * eA) + Ce * (invSucc 1 * (δ * δ * eδ))))
      (Fm * (δ * δ) * (A * A * eA * invSucc 1 + Ce * eδ * invSucc 1)) := by pring

/-- **The quadratic remainder of `Φ(x) = e^{vx − Ce^x}`** at `m`, with rational data. -/
theorem quad_rem {v : C} {Cc : R} (hC : R.Le (R.ofQ 0) Cc) {x m : R} {δ Nv Ce Fm eδ eA : Q}
    (hh : R.Le (R.abs (x + -m)) (R.ofQ δ)) (hv : R.Le (n1 v) (R.ofQ Nv))
    (hCe : R.Le (Cc * R.exp m) (R.ofQ Ce)) (hF : R.Le (n1 (thPhi v Cc m)) (R.ofQ Fm))
    (heδ : R.Le (R.exp (R.ofQ δ)) (R.ofQ eδ)) (heA : R.Le (R.exp (R.ofQ ((Nv + Ce * eδ) * δ))) (R.ofQ eA)) :
    R.Le (n1 (thPhi v Cc x + -thPhi v Cc m + -(((v + -ofR (Cc * R.exp m)) * thPhi v Cc m) * ofR (x + -m))))
      (R.ofQ (Fm * (δ * δ) * ((Nv + Ce * eδ) * (Nv + Ce * eδ) * eA * invSucc 1 + Ce * eδ * invSucc 1))) := by
  have hex : R.Eqv (R.exp x) (R.exp m * R.exp (x + -m)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [x, m] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
      fun v => by
        show Q.Eqv (v 0) (v 1 + (v 0 + -v 1))
        generalize v 0 = a; generalize v 1 = b; pring)) (R.exp_add _ _)
  have eb := eqv_trans (add_respects (eqv_refl (v * ofR x)) (neg_respects (ofR_respects' (R.mul_respects (R.eqv_refl Cc) hex))))
    (delta_eqv v Cc x m)
  have eΦ := eqv_trans (cexp_respects eb) (cexp_add _ _)
  have eL := eqv_trans (add_respects (add_respects eΦ (eqv_refl _)) (eqv_refl _))
    (th_rem_alg (thPhi v Cc m) _ v (ofR (Cc * R.exp m)) (ofR (R.exp (x + -m))) (ofR (x + -m)))
  have hCm0 : R.Le (R.ofQ 0) (Cc * R.exp m) := R.mul_nonneg hC (R.exp_nonneg _)
  have hCabs : R.Le (R.abs (Cc * R.exp m)) (R.ofQ Ce) := R.le_of_eqv_of_le (R.abs_of_nonneg' hCm0) hCe
  have hh0 := R.abs_nonneg (x + -m)
  have heh : R.Le (R.exp (R.abs (x + -m))) (R.ofQ eδ) := R.le_trans (R.exp_mono hh) heδ
  have hδ0 : Q.Le 0 δ := R.le_of_ofQ_le (R.le_trans hh0 hh)
  have heδ0 : Q.Le 0 eδ := R.le_of_ofQ_le (R.le_trans (R.exp_nonneg _) heδ)
  have hNv0 : Q.Le 0 Nv := R.le_of_ofQ_le (R.le_trans (n1_nonneg _) hv)
  have hCe0 : Q.Le 0 Ce := R.le_of_ofQ_le (R.le_trans hCm0 hCe)
  have hA0 : Q.Le 0 (Nv + Ce * eδ) := Q.add_nonneg hNv0 (Q.mul_nonneg hCe0 heδ0)
  -- `|E − 1| ≤ δ e^δ`
  have hE1 : R.Le (n1 (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1))) (R.ofQ (δ * eδ)) :=
    R.le_of_eqv_of_le (R.eqv_trans (n1_respects (ofR_sub0 _)) (n1_ofR _)) (R.le_trans (rexp_rem0 _)
      (R.le_trans (R.mul_le_mul_right_r hh (R.exp_nonneg _)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le hδ0) heh)
        (R.le_of_eqv (R.ofQ_mulE δ eδ)))))
  -- `|Δ| ≤ (Nv + Ce eδ) δ`
  have hΔ : R.Le (n1 (v * ofR (x + -m) + -(ofR (Cc * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1)))))
      (R.ofQ ((Nv + Ce * eδ) * δ)) := by
    have h1 : R.Le (n1 (v * ofR (x + -m))) (R.ofQ (Nv * δ)) :=
      R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r hv (n1_nonneg _)) (R.le_trans
        (R.mul_le_mul_left (R.ofQ_le hNv0) (R.le_of_eqv_of_le (n1_ofR _) hh)) (R.le_of_eqv (R.ofQ_mulE Nv δ))))
    have h2 : R.Le (n1 (ofR (Cc * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1)))) (R.ofQ (Ce * (δ * eδ))) :=
      R.le_of_eqv_of_le (n1_ofR_mul_eqv _ _) (R.le_trans (R.mul_le_mul_right_r hCabs (n1_nonneg _))
        (R.le_trans (R.mul_le_mul_left (R.ofQ_le hCe0) hE1) (R.le_of_eqv (R.ofQ_mulE Ce (δ * eδ)))))
    refine R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add h1 (R.le_of_eqv_of_le (n1_neg _) h2))
      (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (Nv * δ)) (.const (Ce * (δ * eδ)))) (e2 := .const ((Nv + Ce * eδ) * δ))
      fun _ => show Q.Eqv (Nv * δ + Ce * (δ * eδ)) ((Nv + Ce * eδ) * δ) by pring
  -- `|e^Δ − 1 − Δ| ≤ (Aδ)² eA / 2`
  have hB1 : R.Le (n1 (cexp (v * ofR (x + -m) + -(ofR (Cc * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1)))) +
      -(ofR (R.ofQ 1) + (v * ofR (x + -m) + -(ofR (Cc * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1)))))))
      (R.ofQ (invSucc 1 * (((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ) * eA))) := by
    refine R.le_trans (exp_rem1 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1))
      (R.le_trans (R.mul_le_mul_right_r (sq_le_of (n1_nonneg _) hΔ) (R.exp_nonneg _))
        (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg hA0 hδ0) (Q.mul_nonneg hA0 hδ0)))
          (R.le_trans (R.exp_mono hΔ) heA))))
      (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.mul (.const (((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ))) (.const eA)))
      (e2 := .const (invSucc 1 * (((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ) * eA))) fun _ => Q.eqv_refl' _
  -- `|C e^m (E − 1 − h)| ≤ Ce δ² eδ / 2`
  have hB2 : R.Le (n1 (ofR (Cc * R.exp m) * (ofR (R.exp (x + -m)) + -(ofR (R.ofQ 1) + ofR (x + -m)))))
      (R.ofQ (Ce * (invSucc 1 * (δ * δ * eδ)))) := by
    refine R.le_of_eqv_of_le (n1_ofR_mul_eqv _ _) (R.le_trans (R.mul_le_mul_right_r hCabs (n1_nonneg _))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le hCe0) ?_) (R.le_of_eqv (R.ofQ_mulE _ _))))
    refine R.le_of_eqv_of_le (R.eqv_trans (n1_respects (ofR_sub1 _ _)) (n1_ofR _)) (R.le_trans (rexp_rem1 _) ?_)
    refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (R.le_trans (R.mul_le_mul_right_r
      (sq_le_of hh0 hh) (R.exp_nonneg _)) (R.mul_le_mul_left (R.ofQ_le (Q.mul_nonneg hδ0 hδ0)) heh)))
      (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.mul (.const (δ * δ)) (.const eδ)))
      (e2 := .const (invSucc 1 * (δ * δ * eδ))) fun _ => Q.eqv_refl' _
  -- assemble
  refine R.le_of_eqv_of_le (n1_respects eL) (R.le_trans (n1_mul_le _ _) (R.le_trans
    (R.mul_le_mul_right_r hF (n1_nonneg _)) (R.le_trans (R.mul_le_mul_left (R.le_trans (n1_nonneg _) hF)
      (R.le_trans (n1_add_le _ _) (R.add_le_add hB1 (R.le_of_eqv_of_le (n1_neg _) hB2)))) (R.le_of_eqv ?_))))
  exact RE.eqv [] (e1 := .mul (.const Fm) (.add (.const (invSucc 1 * (((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ) * eA)))
      (.const (Ce * (invSucc 1 * (δ * δ * eδ))))))
    (e2 := .const (Fm * (δ * δ) * ((Nv + Ce * eδ) * (Nv + Ce * eδ) * eA * invSucc 1 + Ce * eδ * invSucc 1)))
    fun _ => qr_alg Fm (Nv + Ce * eδ) δ eA Ce eδ

end C

end TDLean.PureReal
