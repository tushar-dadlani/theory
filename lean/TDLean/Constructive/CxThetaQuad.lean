/-
  TDLean.Constructive.CxThetaQuad -- **the quadratic remainder of a theta term**: for
  `Φ(x) = e^{vx − Ce^x}` and `|x − m| ≤ δ`,
  `|Φ(x) − Φ(m) − (v − Ce^m)Φ(m)(x − m)| ≤ |Φ(m)|δ²(A²e^{Aδ} + Ce^m e^δ)/2`, `A = |v| + Ce^m e^δ`
  (`Cx.quad_rem`), with every quantity bounded by rationals supplied by the caller.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMidpoint
import TDLean.Constructive.CxExpRemK
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `|e^w − 1 − w| ≤ |w|² e^{|w|}/2`. -/
theorem exp_rem1 (w : Cx) :
    R.Le (norm (exp w + -(ofR (R.ofQ 1) + w))) (R.ofQ (invSucc 1) * (norm w * norm w * R.exp (norm w))) := by
  have h := exp_remKs w 1
  have e1 : Eqv (ecoef 1) (ofR (R.ofQ 1)) := ofR_respects' (R.ofQ_eqv (by unfold tm tm; unfold Q.Eqv mq ofInt invSucc; decide))
  have e : Eqv (psumN ecoef w 1) (ofR (R.ofQ 1) + w) := by
    show Eqv (ecoef 0 * pow w 0 + ecoef 1 * (pow w 0 * w)) _
    exact add_respects (one_mul_eqv _) (eqv_trans (mul_respects e1 (one_mul_eqv w)) (one_mul_eqv w))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm e)))) (R.le_trans h ?_)
  refine R.le_of_eqv ?_
  show R.Eqv (R.ofQ (tm (mq 1) 2) * (R.ofQ 1 * norm w * norm w * R.exp (norm w))) _
  exact RE.eqv [norm w, R.exp (norm w)] (e1 := .mul (.const (tm (mq 1) 2)) (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 1)))
    (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.var 0) (.var 0)) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv tm tm tm mq ofInt invSucc
      simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- `|e^w − 1| ≤ |w| e^{|w|}`. -/
theorem exp_rem0 (w : Cx) : R.Le (norm (exp w + -ofR (R.ofQ 1))) (norm w * R.exp (norm w)) := by
  have h := exp_remKs w 0
  have e : Eqv (psumN ecoef w 0) (ofR (R.ofQ 1)) := one_mul_eqv _
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm e)))) (R.le_trans h ?_)
  refine R.le_of_eqv ?_
  show R.Eqv (R.ofQ (tm (mq 1) 1) * (R.ofQ 1 * norm w * R.exp (norm w))) _
  exact RE.eqv [norm w, R.exp (norm w)] (e1 := .mul (.const (tm (mq 1) 1)) (.mul (.mul (.const 1) (.var 0)) (.var 1)))
    (e2 := .mul (.var 0) (.var 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv tm tm mq ofInt invSucc
      simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- Real form: `|e^h − 1 − h| ≤ h² e^{|h|}/2`. -/
theorem rexp_rem1 (h : R) : R.Le (R.abs (R.exp h + -(R.ofQ 1 + h))) (R.ofQ (invSucc 1) * (R.abs h * R.abs h * R.exp (R.abs h))) := by
  have r := exp_rem1 (ofR h)
  have e : Eqv (exp (ofR h) + -(ofR (R.ofQ 1) + ofR h)) (ofR (R.exp h + -(R.ofQ 1 + h))) :=
    eqv_trans (add_respects (exp_ofR h) (eqv_refl _)) ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0)
      (.neg (.add (.const 0) (.const 0)))) (e2 := .const 0) fun v => by qr2⟩
  refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_respects e) (norm_ofR _))) (R.le_trans r (R.le_of_eqv ?_))
  have hn := norm_ofR h
  exact R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects hn hn) (R.exp_respects hn))

/-- Real form: `|e^h − 1| ≤ |h| e^{|h|}`. -/
theorem rexp_rem0 (h : R) : R.Le (R.abs (R.exp h + -R.ofQ 1)) (R.abs h * R.exp (R.abs h)) := by
  have r := exp_rem0 (ofR h)
  have e : Eqv (exp (ofR h) + -ofR (R.ofQ 1)) (ofR (R.exp h + -R.ofQ 1)) :=
    eqv_trans (add_respects (exp_ofR h) (eqv_refl _)) ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0)))
      (e2 := .const 0) fun v => by qr2⟩
  refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_respects e) (norm_ofR _))) (R.le_trans r (R.le_of_eqv ?_))
  have hn := norm_ofR h
  exact R.mul_respects hn (R.exp_respects hn)

/-- `Φ(x) = e^{vx − Ce^x}`. -/
abbrev thPhi (v : Cx) (C x : R) : Cx := exp (v * ofR x + -ofR (C * R.exp x))

theorem th_rem_alg (P X V Cc EE H : Cx) :
    Eqv (P * X + -P + -(((V + -Cc) * P) * H))
      (P * ((X + -(ofR (R.ofQ 1) + (V * H + -(Cc * (EE + -ofR (R.ofQ 1)))))) + -(Cc * (EE + -(ofR (R.ofQ 1) + H))))) :=
  ⟨RE.eqv [P.re, P.im, X.re, X.im, V.re, V.im, Cc.re, Cc.im, EE.re, EE.im, H.re, H.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var
      0))) (.neg (.add (.mul (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 0)) (.neg (.mul
      (.add (.var 5) (.neg (.var 7))) (.var 1)))) (.var 10)) (.neg (.mul (.add (.mul (.add (.var
      4) (.neg (.var 6))) (.var 1)) (.mul (.add (.var 5) (.neg (.var 7))) (.var 0))) (.var
      11)))))))
    (e2 := (.add (.mul (.var 0) (.add (.add (.var 2) (.neg (.add (.const 1) (.add (.add (.mul
      (.var 4) (.var 10)) (.neg (.mul (.var 5) (.var 11)))) (.neg (.add (.mul (.var 6) (.add (.var
      8) (.neg (.const 1)))) (.neg (.mul (.var 7) (.add (.var 9) (.neg (.const 0))))))))))) (.neg
      (.add (.mul (.var 6) (.add (.var 8) (.neg (.add (.const 1) (.var 10))))) (.neg (.mul (.var
      7) (.add (.var 9) (.neg (.add (.const 0) (.var 11)))))))))) (.neg (.mul (.var 1) (.add (.add
      (.var 3) (.neg (.add (.const 0) (.add (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var
      10))) (.neg (.add (.mul (.var 6) (.add (.var 9) (.neg (.const 0)))) (.mul (.var 7) (.add
      (.var 8) (.neg (.const 1)))))))))) (.neg (.add (.mul (.var 6) (.add (.var 9) (.neg (.add
      (.const 0) (.var 11))))) (.mul (.var 7) (.add (.var 8) (.neg (.add (.const 1) (.var
      10))))))))))))
    fun v => by qringc,
  RE.eqv [P.re, P.im, X.re, X.im, V.re, V.im, Cc.re, Cc.im, EE.re, EE.im, H.re, H.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 1)))
      (.neg (.add (.mul (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 0)) (.neg (.mul (.add
      (.var 5) (.neg (.var 7))) (.var 1)))) (.var 11)) (.mul (.add (.mul (.add (.var 4) (.neg
      (.var 6))) (.var 1)) (.mul (.add (.var 5) (.neg (.var 7))) (.var 0))) (.var 10))))))
    (e2 := (.add (.mul (.var 0) (.add (.add (.var 3) (.neg (.add (.const 0) (.add (.add (.mul
      (.var 4) (.var 11)) (.mul (.var 5) (.var 10))) (.neg (.add (.mul (.var 6) (.add (.var 9)
      (.neg (.const 0)))) (.mul (.var 7) (.add (.var 8) (.neg (.const 1)))))))))) (.neg (.add
      (.mul (.var 6) (.add (.var 9) (.neg (.add (.const 0) (.var 11))))) (.mul (.var 7) (.add
      (.var 8) (.neg (.add (.const 1) (.var 10))))))))) (.mul (.var 1) (.add (.add (.var 2) (.neg
      (.add (.const 1) (.add (.add (.mul (.var 4) (.var 10)) (.neg (.mul (.var 5) (.var 11))))
      (.neg (.add (.mul (.var 6) (.add (.var 8) (.neg (.const 1)))) (.neg (.mul (.var 7) (.add
      (.var 9) (.neg (.const 0))))))))))) (.neg (.add (.mul (.var 6) (.add (.var 8) (.neg (.add
      (.const 1) (.var 10))))) (.neg (.mul (.var 7) (.add (.var 9) (.neg (.add (.const 0) (.var
      11))))))))))))
    fun v => by qringc⟩


theorem delta_eqv (v : Cx) (C x m : R) :
    Eqv (v * ofR x + -ofR (C * (R.exp m * R.exp (x + -m))))
      ((v * ofR m + -ofR (C * R.exp m)) + (v * ofR (x + -m) + -(ofR (C * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1))))) :=
  ⟨RE.eqv [v.re, v.im, x, m, C, R.exp m, R.exp (x + -m)]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.mul (.var 4) (.mul (.var 5) (.var 6)))))
      (e2 := .add (.add (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.mul (.var 4) (.var 5))))
        (.add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 3)))) (.neg (.mul (.var 1) (.const 0))))
          (.neg (.add (.mul (.mul (.var 4) (.var 5)) (.add (.var 6) (.neg (.const 1))))
            (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))))
      fun v => by qringc,
   RE.eqv [v.re, v.im, x, m, C, R.exp m, R.exp (x + -m)]
      (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))) (.neg (.const 0)))
      (e2 := .add (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3))) (.neg (.const 0)))
        (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 2) (.neg (.var 3)))))
          (.neg (.add (.mul (.mul (.var 4) (.var 5)) (.add (.const 0) (.neg (.const 0))))
            (.mul (.const 0) (.add (.var 6) (.neg (.const 1))))))))
      fun v => by qringc⟩

theorem ofR_sub1 (E h : R) : Eqv (ofR E + -(ofR (R.ofQ 1) + ofR h)) (ofR (E + -(R.ofQ 1 + h))) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.add (.const 0) (.const 0)))) (e2 := .const 0) fun v => by qr2⟩

theorem ofR_sub0 (E : R) : Eqv (ofR E + -ofR (R.ofQ 1)) (ofR (E + -R.ofQ 1)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2⟩

theorem sq_le_of {a : R} {q : Q} (h0 : R.Le (R.ofQ 0) a) (h : R.Le a (R.ofQ q)) : R.Le (a * a) (R.ofQ (q * q)) :=
  R.le_trans (R.mul_le_mul_nonneg h h0) (R.le_trans (R.mul_le_mul_left' (R.le_trans h0 h) h)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const q) (.const q)) (e2 := .const (q * q)) fun _ => Q.eqv_refl _)))

/-- **The quadratic remainder of `Φ(x) = e^{vx − Ce^x}`** at `m`, with rational data. -/
theorem quad_rem {v : Cx} {C : R} (hC : R.Le (R.ofQ 0) C) {x m : R} {δ Nv Ce Fm eδ eA : Q}
    (hh : R.Le (R.abs (x + -m)) (R.ofQ δ)) (hv : R.Le (norm v) (R.ofQ Nv))
    (hCe : R.Le (C * R.exp m) (R.ofQ Ce)) (hF : R.Le (norm (thPhi v C m)) (R.ofQ Fm))
    (heδ : R.Le (R.exp (R.ofQ δ)) (R.ofQ eδ)) (heA : R.Le (R.exp (R.ofQ ((Nv + Ce * eδ) * δ))) (R.ofQ eA)) :
    R.Le (norm (thPhi v C x + -thPhi v C m + -(((v + -ofR (C * R.exp m)) * thPhi v C m) * ofR (x + -m))))
      (R.ofQ (Fm * (δ * δ) * ((Nv + Ce * eδ) * (Nv + Ce * eδ) * eA * invSucc 1 + Ce * eδ * invSucc 1))) := by
  have hex : R.Eqv (R.exp x) (R.exp m * R.exp (x + -m)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [x, m] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
      fun v => by qr2)) (R.exp_add _ _)
  have eb := eqv_trans (add_respects (eqv_refl (v * ofR x)) (neg_respects (ofR_respects' (R.mul_respects (R.eqv_refl C) hex))))
    (delta_eqv v C x m)
  have eΦ := eqv_trans (exp_respects eb) (exp_add _ _)
  have eL := eqv_trans (add_respects (add_respects eΦ (eqv_refl _)) (eqv_refl _))
    (th_rem_alg (thPhi v C m) _ v (ofR (C * R.exp m)) (ofR (R.exp (x + -m))) (ofR (x + -m)))
  -- the pieces
  have hCm0 : R.Le (R.ofQ 0) (C * R.exp m) := R.mul_nonneg hC (R.exp_nonneg _)
  have hCabs : R.Le (R.abs (C * R.exp m)) (R.ofQ Ce) := R.le_of_eqv_of_le (R.abs_of_nonneg hCm0) hCe
  have hh0 := R.abs_nonneg (x + -m)
  have heh : R.Le (R.exp (R.abs (x + -m))) (R.ofQ eδ) := R.le_trans (R.exp_mono hh) heδ
  have hδ0 : Q.Le 0 δ := R.ofQ_le_reflect (R.le_trans hh0 hh)
  have heδ0 : Q.Le 0 eδ := R.ofQ_le_reflect (R.le_trans (R.exp_nonneg _) heδ)
  have hNv0 : Q.Le 0 Nv := R.ofQ_le_reflect (R.le_trans (norm_nonneg _) hv)
  have hCe0 : Q.Le 0 Ce := R.ofQ_le_reflect (R.le_trans hCm0 hCe)
  -- `|E − 1| ≤ δ e^δ`
  have hE1 : R.Le (norm (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1))) (R.ofQ (δ * eδ)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (ofR_sub0 _)) (norm_ofR _)) (R.le_trans (rexp_rem0 _)
      (R.le_trans (R.mul_le_mul_nonneg hh (R.exp_nonneg _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hδ0) heh)
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const δ) (.const eδ)) (e2 := .const (δ * eδ)) fun _ => Q.eqv_refl _)))))
  -- `|Δ| ≤ (Nv + Ce eδ) δ`
  have hΔ : R.Le (norm (v * ofR (x + -m) + -(ofR (C * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1)))))
      (R.ofQ ((Nv + Ce * eδ) * δ)) := by
    have h1 : R.Le (norm (v * ofR (x + -m))) (R.ofQ (Nv * δ)) :=
      R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hv (norm_nonneg _)) (R.le_trans
        (R.mul_le_mul_left' (R.ofQ_le hNv0) (R.le_of_eqv_of_le (norm_ofR _) hh)) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const Nv) (.const δ)) (e2 := .const (Nv * δ)) fun _ => Q.eqv_refl _))))
    have h2 : R.Le (norm (ofR (C * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1)))) (R.ofQ (Ce * (δ * eδ))) :=
      R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg hCabs (norm_nonneg _))
        (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hCe0) hE1) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const Ce) (.const (δ * eδ))) (e2 := .const (Ce * (δ * eδ))) fun _ => Q.eqv_refl _))))
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h1 (R.le_of_eqv_of_le (norm_neg _) h2))
      (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (Nv * δ)) (.const (Ce * (δ * eδ)))) (e2 := .const ((Nv + Ce * eδ) * δ))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  -- `|e^Δ − 1 − Δ| ≤ (Aδ)² eA / 2`
  have hB1 : R.Le (norm (exp (v * ofR (x + -m) + -(ofR (C * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1)))) +
      -(ofR (R.ofQ 1) + (v * ofR (x + -m) + -(ofR (C * R.exp m) * (ofR (R.exp (x + -m)) + -ofR (R.ofQ 1)))))))
      (R.ofQ (invSucc 1 * (((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ) * eA))) := by
    refine R.le_trans (exp_rem1 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1))
      (R.le_trans (R.mul_le_mul_nonneg (sq_le_of (norm_nonneg _) hΔ) (R.exp_nonneg _))
        (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (Q.add_nonneg hNv0 (Q.mul_nonneg hCe0 heδ0)) hδ0)
          (Q.mul_nonneg (Q.add_nonneg hNv0 (Q.mul_nonneg hCe0 heδ0)) hδ0))) (R.le_trans (R.exp_mono hΔ) heA))))
      (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.mul (.const (((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ))) (.const eA)))
      (e2 := .const (invSucc 1 * (((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ) * eA))) fun _ => Q.eqv_refl _
  -- `|C e^m (E − 1 − h)| ≤ Ce δ² eδ / 2`
  have hB2 : R.Le (norm (ofR (C * R.exp m) * (ofR (R.exp (x + -m)) + -(ofR (R.ofQ 1) + ofR (x + -m)))))
      (R.ofQ (Ce * (invSucc 1 * (δ * δ * eδ)))) := by
    refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg hCabs (norm_nonneg _))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hCe0) ?_) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const Ce) (.const (invSucc 1 * (δ * δ * eδ)))) (e2 := .const (Ce * (invSucc 1 * (δ * δ * eδ))))
        fun _ => Q.eqv_refl _))))
    refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects (ofR_sub1 _ _)) (norm_ofR _)) (R.le_trans (rexp_rem1 _) ?_)
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans (R.mul_le_mul_nonneg
      (sq_le_of hh0 hh) (R.exp_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg hδ0 hδ0)) heh)))
      (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.mul (.const (δ * δ)) (.const eδ)))
      (e2 := .const (invSucc 1 * (δ * δ * eδ))) fun _ => Q.eqv_refl _
  -- assemble
  refine R.le_of_eqv_of_le (norm_respects eL) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (R.mul_le_mul_nonneg hF (norm_nonneg _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (R.ofQ_le_reflect
      (R.le_trans (norm_nonneg _) hF))) (R.le_trans (norm_add_le _ _) (R.add_le_add hB1
        (R.le_of_eqv_of_le (norm_neg _) hB2)))) (R.le_of_eqv ?_))))
  exact RE.eqv [] (e1 := .mul (.const Fm) (.add (.const (invSucc 1 * (((Nv + Ce * eδ) * δ) * ((Nv + Ce * eδ) * δ) * eA)))
      (.const (Ce * (invSucc 1 * (δ * δ * eδ))))))
    (e2 := .const (Fm * (δ * δ) * ((Nv + Ce * eδ) * (Nv + Ce * eδ) * eA * invSucc 1 + Ce * eδ * invSucc 1)))
    fun v => by
      simp only [RE.ev]; generalize Nv + Ce * eδ = A; unfold Q.Eqv invSucc
      simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

end Cx

end TDLean.Constructive
