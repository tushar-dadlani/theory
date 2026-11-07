/-
  TDLean.PureReal.CMidpoint2 -- **H120: the quadratic term of a second-order midpoint rule, with no axioms at all** (the
  parts of `TDLean.Constructive.CxMidpoint2` the RH chain uses): `G(x) = D(x − m)²/2` is uniformly continuous on
  `[−M, M]` (`C.uci_sq`), it is the derivative of `D(x − m)³/6` there (`C.cubG_deriv`, from a local quadratic bound
  `C.hasDerivRM_of_quadM`), hence `∫_{m−δ}^{m+δ} D(x − m)²/2 = Dδ³/3` (**`C.intI_sq`**).

  Guards: `TDLean/Audit/PureRealWave160.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaCubic

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `D(x − m)²/2`. -/
abbrev sqG (D : C) (m : Q) (x : R) : C := D * ofR ((x + -R.ofQ m) * (x + -R.ofQ m) * R.ofQ (invSucc 1))
/-- `D(x − m)³/6`. -/
abbrev cubG (D : C) (m : Q) (x : R) : C :=
  D * ofR ((x + -R.ofQ m) * (x + -R.ofQ m) * (x + -R.ofQ m) * R.ofQ (invSucc 5))

theorem cub_alg (D : C) (m : Q) (x h : R) :
    Eqv (cubG D m (x + h) + -cubG D m x + -(sqG D m x * ofR h))
      (D * ofR ((x + -R.ofQ m) * h * h * R.ofQ (invSucc 1) + h * h * h * R.ofQ (invSucc 5))) :=
  ⟨RE.eqvQ [D.re, D.im, x, h, R.ofQ m]
      (e1 := (.add (.add (.add (.mul (.var 0) (.mul (.mul (.mul (.add (.add (.var 2) (.var 3)) (.neg (.var 4))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.const (invSucc 5)))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.var 0) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 5)))) (.neg (.mul (.var 1) (.const 0)))))) (.neg (.add (.mul (.add (.mul (.var 0) (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 1)))) (.neg (.mul (.var 1) (.const 0)))) (.var 3)) (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 1))))) (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.add (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.var 3)) (.var 3)) (.const (invSucc 1))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.const (invSucc 5))))) (.neg (.mul (.var 1) (.const 0)))))
      (by decide +kernel),
    RE.eqvQ [D.re, D.im, x, h, R.ofQ m]
      (e1 := (.add (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.add (.add (.var 2) (.var 3)) (.neg (.var 4))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.add (.add (.var 2) (.var 3)) (.neg (.var 4)))) (.const (invSucc 5))))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 5))))))) (.neg (.add (.mul (.add (.mul (.var 0) (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 1)))) (.neg (.mul (.var 1) (.const 0)))) (.const 0)) (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 1))))) (.var 3))))))
      (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.mul (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.var 3)) (.var 3)) (.const (invSucc 1))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.const (invSucc 5)))))))
      (by decide +kernel)⟩

theorem sq_diff_alg (D : C) (m : Q) (x y : R) :
    Eqv (sqG D m x + -sqG D m y) (D * ofR ((x + -y) * ((x + -R.ofQ m) + (y + -R.ofQ m)) * R.ofQ (invSucc 1))) :=
  ⟨RE.eqvQ [D.re, D.im, x, y, R.ofQ m]
      (e1 := (.add (.add (.mul (.var 0) (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 1)))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.var 0) (.mul (.mul (.add (.var 3) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4)))) (.const (invSucc 1)))) (.neg (.mul (.var 1) (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.mul (.mul (.add (.var 2) (.neg (.var 3))) (.add (.add (.var 2) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4))))) (.const (invSucc 1)))) (.neg (.mul (.var 1) (.const 0)))))
      (by decide +kernel),
    RE.eqvQ [D.re, D.im, x, y, R.ofQ m]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.add (.var 2) (.neg (.var 4))) (.add (.var 2) (.neg (.var 4)))) (.const (invSucc 1))))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.add (.var 3) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4)))) (.const (invSucc 1))))))))
      (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.add (.var 2) (.neg (.var 3))) (.add (.add (.var 2) (.neg (.var 4))) (.add (.var 3) (.neg (.var 4))))) (.const (invSucc 1))))))
      (by decide +kernel)⟩

theorem ce_re (a b m δ : Q) :
    Q.Eqv (a * ((m + δ + -m) * (m + δ + -m) * (m + δ + -m) * invSucc 5) + -(b * 0) +
        -(a * ((m + -δ + -m) * (m + -δ + -m) * (m + -δ + -m) * invSucc 5) + -(b * 0)))
      (a * (δ * δ * δ * invSucc 2) + -(b * 0)) := by pring

theorem ce_im (a b m δ : Q) :
    Q.Eqv (a * 0 + b * ((m + δ + -m) * (m + δ + -m) * (m + δ + -m) * invSucc 5) +
        -(a * 0 + b * ((m + -δ + -m) * (m + -δ + -m) * (m + -δ + -m) * invSucc 5)))
      (a * 0 + b * (δ * δ * δ * invSucc 2)) := by pring

theorem cub_ends_alg (D : C) (m δ : Q) :
    Eqv (cubG D m (R.ofQ (m + δ)) + -cubG D m (R.ofQ (m + -δ))) (D * ofR (R.ofQ (δ * δ * δ * invSucc 2))) :=
  ⟨RE.eqv [D.re, D.im]
      (e1 := (.add (.add (.mul (.var 0) (.mul (.mul (.mul (.add (.const (m + δ)) (.neg (.const m))) (.add (.const (m + δ)) (.neg (.const m)))) (.add (.const (m + δ)) (.neg (.const m)))) (.const (invSucc 5)))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.var 0) (.mul (.mul (.mul (.add (.const (m + -δ)) (.neg (.const m))) (.add (.const (m + -δ)) (.neg (.const m)))) (.add (.const (m + -δ)) (.neg (.const m)))) (.const (invSucc 5)))) (.neg (.mul (.var 1) (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.const (δ * δ * δ * invSucc 2))) (.neg (.mul (.var 1) (.const 0)))))
      fun v => ce_re (v 0) (v 1) m δ,
    RE.eqv [D.re, D.im]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.add (.const (m + δ)) (.neg (.const m))) (.add (.const (m + δ)) (.neg (.const m)))) (.add (.const (m + δ)) (.neg (.const m)))) (.const (invSucc 5))))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.mul (.add (.const (m + -δ)) (.neg (.const m))) (.add (.const (m + -δ)) (.neg (.const m)))) (.add (.const (m + -δ)) (.neg (.const m)))) (.const (invSucc 5))))))))
      (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (δ * δ * δ * invSucc 2)))))
      fun v => ce_im (v 0) (v 1) m δ⟩

theorem abs_sub_le {x : R} {m : Q} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hm : Q.Le (Q.abs m) (qn M)) :
    R.Le (R.abs (x + -R.ofQ m)) (R.ofQ (qn M + qn M)) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx (R.le_of_eqv_of_le (R.abs_neg_eqv _) (abs_ofQ_le hm)))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qn M)) (.const (qn M))) (e2 := .const (qn M + qn M))
      fun _ => Q.eqv_refl' _)))

/-- A derivative from a quadratic bound on `[−M, M]`. -/
theorem hasDerivRM_of_quadM {G g : R → C} {B M : Nat}
    (hq : ∀ x h, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs h) (R.ofQ (qn M)) →
      R.Le (n1 (G (x + h) + -G x + -(g x * ofR h))) (R.ofQ (qn B) * (R.abs h * R.abs h))) :
    HasDerivRM G g M (fun k => B * (k + 1)) := by
  intro k x h hx hh hs
  have ha := R.abs_nonneg h
  refine R.le_trans (hq x h hx hh) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg B))
    (R.mul_le_mul_both ha hs ha (R.le_refl _))) ?_)
  generalize R.abs h = n at ha ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .mul (.const (qn B)) (.mul (.const (invSucc (B * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (qn B * invSucc (B * (k + 1)))) (.var 0)) fun v => by
      show Q.Eqv (qn B * (invSucc (B * (k + 1)) * v 0)) (qn B * invSucc (B * (k + 1)) * v 0)
      generalize v 0 = x; generalize qn B = b; generalize invSucc (B * (k + 1)) = i; pring)) ?_
  exact R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv
    (R.mul_le_mul_left ha (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))) (R.mul_comm _ _))

theorem cubc_le (M : Nat) : Q.Le ((qn M + qn M) * invSucc 1 + qn M * invSucc 5) (qn (2 * M)) :=
  Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.mul_le_mul (Q.ofNat_nonneg M) (Q.le_refl _) (Q.invSucc_nonneg 5)
    (Q.invSucc_le_one 5))) (Q.le_of_eqv (show Q.Eqv ((qn M + qn M) * invSucc 1 + qn M * 1) (qn (2 * M)) by pring))

theorem cubr_alg (a s i j : Q) : Q.Eqv ((a + a) * s * i + a * s * j) (((a + a) * i + a * j) * s) := by pring

theorem abs3_alg (a b i : Q) : Q.Eqv (a * b * b * i) (a * (b * b) * i) := by pring

theorem abs3b_alg (b i : Q) : Q.Eqv (b * b * b * i) (b * (b * b) * i) := by pring

theorem uq_alg (A Bn : Nat) (s : Q) : Q.Eqv (qn (2 * A) * s * qn Bn) (qn (Bn * (2 * A)) * s) := by pring

theorem uq3_alg (A Bn : Nat) (i : Q) : Q.Eqv (qn (Bn * (2 * A)) * i) (qn (2 * A) * i * qn Bn) := by pring

/-- `|D·ofR r| ≤ |r|·(cxM D)`. -/
theorem n1_cmul_ofR (D : C) (r : R) : R.Le (n1 (D * ofR r)) (R.abs r * R.ofQ (qn (cxM D))) :=
  R.le_of_eqv_of_le (R.eqv_trans (n1_respects (mul_comm' _ _)) (n1_ofR_mul_eqv _ _))
    (R.mul_le_mul_left (R.abs_nonneg r) (n1_le_cxM D))

theorem cubG_deriv (D : C) {m : Q} {M : Nat} (hm : Q.Le (Q.abs m) (qn M)) :
    HasDerivRM (cubG D m) (sqG D m) M (fun k => cxM D * (2 * M) * (k + 1)) := by
  refine hasDerivRM_of_quadM fun x h hx hh => ?_
  have ha := R.abs_nonneg h
  have hxm := abs_sub_le hx hm
  have hhh := R.mul_nonneg ha ha
  have hi1 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (Q.invSucc_nonneg 1)
  have hi5 : R.Le (R.ofQ 0) (R.ofQ (invSucc 5)) := R.ofQ_le (Q.invSucc_nonneg 5)
  have hr : R.Le (R.abs ((x + -R.ofQ m) * h * h * R.ofQ (invSucc 1) + h * h * h * R.ofQ (invSucc 5)))
      (R.ofQ (qn (2 * M)) * (R.abs h * R.abs h)) := by
    have e1 : R.Eqv (R.abs ((x + -R.ofQ m) * h * h * R.ofQ (invSucc 1)))
        (R.abs (x + -R.ofQ m) * (R.abs h * R.abs h) * R.ofQ (invSucc 1)) :=
      R.eqv_trans (R.abs_mul_eqv _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.abs_mul_eqv _ _)
        (R.mul_respects (R.abs_mul_eqv _ _) (R.eqv_refl _))) (R.abs_of_nonneg' hi1))
        (RE.eqv [R.abs (x + -R.ofQ m), R.abs h]
          (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.const (invSucc 1)))
          (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.const (invSucc 1))) fun v => abs3_alg (v 0) (v 1) _))
    have e2 : R.Eqv (R.abs (h * h * h * R.ofQ (invSucc 5))) (R.abs h * (R.abs h * R.abs h) * R.ofQ (invSucc 5)) :=
      R.eqv_trans (R.abs_mul_eqv _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.abs_mul_eqv _ _)
        (R.mul_respects (R.abs_mul_eqv _ _) (R.eqv_refl _))) (R.abs_of_nonneg' hi5))
        (RE.eqv [R.abs h] (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.const (invSucc 5)))
          (e2 := .mul (.mul (.var 0) (.mul (.var 0) (.var 0))) (.const (invSucc 5))) fun v => abs3b_alg (v 0) _))
    refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv e1) (R.le_of_eqv e2)) ?_)
    refine R.le_trans (R.add_le_add (R.mul_le_mul_right_r (R.mul_le_mul_right_r hxm hhh) hi1)
      (R.mul_le_mul_right_r (R.mul_le_mul_right_r hh hhh) hi5)) ?_
    generalize R.abs h * R.abs h = s at hhh
    refine R.le_trans (R.le_of_eqv (RE.eqv [s] (e1 := .add (.mul (.mul (.const (qn M + qn M)) (.var 0)) (.const (invSucc 1)))
      (.mul (.mul (.const (qn M)) (.var 0)) (.const (invSucc 5))))
      (e2 := .mul (.const ((qn M + qn M) * invSucc 1 + qn M * invSucc 5)) (.var 0))
      fun v => cubr_alg (qn M) (v 0) _ _)) (R.mul_le_mul_right_r (R.ofQ_le (cubc_le M)) hhh)
  have e := cub_alg D m x h
  refine R.le_of_eqv_of_le (n1_respects e) (R.le_trans (n1_cmul_ofR D _) ?_)
  refine R.le_trans (R.mul_le_mul_right_r hr (R.ofQ_le (Q.ofNat_nonneg _))) (R.le_of_eqv ?_)
  generalize R.abs h * R.abs h = s
  exact RE.eqv [s] (e1 := .mul (.mul (.const (qn (2 * M))) (.var 0)) (.const (qn (cxM D))))
    (e2 := .mul (.const (qn (cxM D * (2 * M)))) (.var 0)) fun v => uq_alg M (cxM D) (v 0)

theorem sq4_alg (a M : Q) (A : Nat) (h : M = qn A) :
    Q.Eqv (a * ((M + M) + (M + M)) * invSucc 1) (qn (2 * A) * a) := by
  subst h; pring

theorem uci_sq (D : C) {m : Q} {M : Nat} (hm : Q.Le (Q.abs m) (qn M)) :
    UCI (sqG D m) M (fun k => cxM D * (2 * M) * (k + 1)) := by
  intro k x y hx hy hxy
  have e := sq_diff_alg D m x y
  have hs : R.Le (R.abs ((x + -R.ofQ m) + (y + -R.ofQ m))) (R.ofQ ((qn M + qn M) + (qn M + qn M))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (abs_sub_le hx hm) (abs_sub_le hy hm))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qn M + qn M)) (.const (qn M + qn M)))
        (e2 := .const ((qn M + qn M) + (qn M + qn M))) fun _ => Q.eqv_refl' _)))
  have hd := R.abs_nonneg (x + -y)
  have hi1 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (Q.invSucc_nonneg 1)
  have hr : R.Le (R.abs ((x + -y) * ((x + -R.ofQ m) + (y + -R.ofQ m)) * R.ofQ (invSucc 1)))
      (R.ofQ (qn (2 * M)) * R.abs (x + -y)) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_mul_eqv _ _)
      (R.abs_of_nonneg' hi1))) ?_
    refine R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left hd hs) hi1)
      (R.le_of_eqv (RE.eqv [R.abs (x + -y)]
        (e1 := .mul (.mul (.var 0) (.const ((qn M + qn M) + (qn M + qn M)))) (.const (invSucc 1)))
        (e2 := .mul (.const (qn (2 * M))) (.var 0)) fun v => sq4_alg (v 0) (qn M) M rfl))
  have hp0 : R.Le (R.ofQ 0) (R.ofQ (qn (2 * M)) * R.ofQ (invSucc (cxM D * (2 * M) * (k + 1)))) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.invSucc_nonneg _))
  refine R.le_of_eqv_of_le (n1_respects e) (R.le_trans (R.le_of_eqv (R.eqv_trans (n1_respects (mul_comm' _ _))
    (n1_ofR_mul_eqv _ _))) ?_)
  refine R.le_trans (R.mul_le_mul_right_r hr (n1_nonneg D)) ?_
  refine R.le_trans (R.mul_le_mul_right_r (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hxy) (n1_nonneg D)) ?_
  refine R.le_trans (R.mul_le_mul_left hp0 (n1_le_cxM D)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.mul (.const (qn (2 * M))) (.const (invSucc (cxM D * (2 * M) * (k + 1))))) (.const (qn (cxM D))))
    (e2 := .const (qn (2 * M) * invSucc (cxM D * (2 * M) * (k + 1)) * qn (cxM D))) fun _ => Q.eqv_refl' _)) ?_
  exact R.ofQ_le (Q.le_of_eqv_of_le (uq3_alg M (cxM D) _) (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))

theorem sqG_respects (D : C) (m : Q) (x y : R) (h : R.Eqv x y) : Eqv (sqG D m x) (sqG D m y) :=
  mul_respects (eqv_refl D) (ofR_respects' (R.mul_respects (R.mul_respects (R.add_respects h (R.eqv_refl _))
    (R.add_respects h (R.eqv_refl _))) (R.eqv_refl _)))

theorem cubG_respects (D : C) (m : Q) (x y : R) (h : R.Eqv x y) : Eqv (cubG D m x) (cubG D m y) :=
  mul_respects (eqv_refl D) (ofR_respects' (R.mul_respects (R.mul_respects (R.mul_respects
    (R.add_respects h (R.eqv_refl _)) (R.add_respects h (R.eqv_refl _))) (R.add_respects h (R.eqv_refl _)))
    (R.eqv_refl _)))

/-- **`∫_{m−δ}^{m+δ} D(x − m)²/2 = Dδ³/3`.** -/
theorem intI_sq (D : C) {M : Nat} (hM : 1 ≤ M) {m δ : Q} (hm : Q.Le (Q.abs m) (qn M))
    (ha : Q.Le (Q.abs (m + -δ)) (qn M)) (hb : Q.Le (Q.abs (m + δ)) (qn M)) :
    Eqv (intI (sqG D m) (uci_sq D hm) ha hb) (D * ofR (R.ofQ (δ * δ * δ * invSucc 2))) :=
  eqv_trans (intI_ftc (uci_sq D hm) (cubG_deriv D hm) (fun h => cubG_respects D m _ _ h) hM ha hb) (cub_ends_alg D m δ)

def mzr2L : CE := .mul (.ofQ 0) (.var 0)

theorem mul_zero_r (W : C) : Eqv (ofR (R.ofQ 0) * W) (ofR (R.ofQ 0)) := by
  have e : Eqv (mzr2L.toC [W]) ((CE.ofQ 0).toC [W]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

end C

end TDLean.PureReal
