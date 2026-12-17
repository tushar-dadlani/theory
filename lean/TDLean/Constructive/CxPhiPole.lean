/-
  TDLean.Constructive.CxPhiPole -- `Φ(s) − 1/(s−1)` near `s = 1`, including `s = 1`.

  * With `ζ = 1/(s−1) + η` and `ζ' = −1/(s−1)² + η'`, the pole of `−ζ'/ζ` cancels:
    `−ζ'/ζ − 1/(s−1) = −(η + (s−1)η')/(1 + (s−1)η)`. So
    **`Ψ(s) = −(η + (s−1)η')/(1 + (s−1)η) − R(s)`** (`Cx.PsiOne`) needs only `1 + (s−1)η` apart
    from `0` (as data), and is defined at `s = 1`.
  * **`Ψ(s) + 1/(s−1) = Φ(s)` on `Re s > 1`** (`Cx.PsiOne_eq`): `ζ` has the explicit inverse
    `(s−1)/(1 + (s−1)η)` (`Cx.zeta_inv_alg`), so no bounds are needed.
  * **On the disk `‖s − 1‖ ≤ 1/(2B+8)`** (`B` bounds `η`), `‖(s−1)η‖ ≤ 1/2` gives the apartness
    with rate `1/2` (`Cx.apartOneAdd`): `Cx.PhiPole` is `Φ(s) − 1/(s−1)` there
    (`Cx.PhiPole_eq`), and **`Ψ(1) = −γ − R(1)`** (`Cx.PhiPole_one`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhiCont
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem pd_alg (u e e1 w v : Cx) :
    Eqv ((-((e + w * e1) * v) + u) + -((-(-(u * u) + e1)) * (w * v)))
      ((w * u + -ofR (R.ofQ 1)) * (e * v + -(u * v)) +
        -(u * ((ofR (R.ofQ 1) + w * e) * v + -ofR (R.ofQ 1)))) :=
  ⟨RE.eqv [u.re, u.im, e.re, e.im, e1.re, e1.im, w.re, w.im, v.re, v.im]
    (e1 := (.add (.add (.neg (.add (.mul (.add (.var 2) (.add (.mul (.var 6) (.var 4)) (.neg (.mul
      (.var 7) (.var 5))))) (.var 8)) (.neg (.mul (.add (.var 3) (.add (.mul (.var 6) (.var 5))
      (.mul (.var 7) (.var 4)))) (.var 9))))) (.var 0)) (.neg (.add (.mul (.neg (.add (.neg (.add
      (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.var 4))) (.add (.mul (.var 6)
      (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.neg (.add (.neg (.add (.mul (.var
      0) (.var 1)) (.mul (.var 1) (.var 0)))) (.var 5))) (.add (.mul (.var 6) (.var 9)) (.mul
      (.var 7) (.var 8)))))))))
    (e2 := (.add (.add (.mul (.add (.add (.mul (.var 6) (.var 0)) (.neg (.mul (.var 7) (.var 1))))
      (.neg (.const 1))) (.add (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))
      (.neg (.add (.mul (.var 0) (.var 8)) (.neg (.mul (.var 1) (.var 9))))))) (.neg (.mul (.add
      (.add (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 0))) (.neg (.const 0))) (.add (.add
      (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8))) (.neg (.add (.mul (.var 0) (.var 9))
      (.mul (.var 1) (.var 8)))))))) (.neg (.add (.mul (.var 0) (.add (.add (.mul (.add (.const 1)
      (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3))))) (.var 8)) (.neg (.mul (.add
      (.const 0) (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2)))) (.var 9)))) (.neg
      (.const 1)))) (.neg (.mul (.var 1) (.add (.add (.mul (.add (.const 1) (.add (.mul (.var 6)
      (.var 2)) (.neg (.mul (.var 7) (.var 3))))) (.var 9)) (.mul (.add (.const 0) (.add (.mul
      (.var 6) (.var 3)) (.mul (.var 7) (.var 2)))) (.var 8))) (.neg (.const 0)))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [u.re, u.im, e.re, e.im, e1.re, e1.im, w.re, w.im, v.re, v.im]
    (e1 := (.add (.add (.neg (.add (.mul (.add (.var 2) (.add (.mul (.var 6) (.var 4)) (.neg (.mul
      (.var 7) (.var 5))))) (.var 9)) (.mul (.add (.var 3) (.add (.mul (.var 6) (.var 5)) (.mul
      (.var 7) (.var 4)))) (.var 8)))) (.var 1)) (.neg (.add (.mul (.neg (.add (.neg (.add (.mul
      (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (.var 4))) (.add (.mul (.var 6) (.var
      9)) (.mul (.var 7) (.var 8)))) (.mul (.neg (.add (.neg (.add (.mul (.var 0) (.var 1)) (.mul
      (.var 1) (.var 0)))) (.var 5))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var
      9)))))))))
    (e2 := (.add (.add (.mul (.add (.add (.mul (.var 6) (.var 0)) (.neg (.mul (.var 7) (.var 1))))
      (.neg (.const 1))) (.add (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8))) (.neg
      (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8)))))) (.mul (.add (.add (.mul (.var 6)
      (.var 1)) (.mul (.var 7) (.var 0))) (.neg (.const 0))) (.add (.add (.mul (.var 2) (.var 8))
      (.neg (.mul (.var 3) (.var 9)))) (.neg (.add (.mul (.var 0) (.var 8)) (.neg (.mul (.var 1)
      (.var 9)))))))) (.neg (.add (.mul (.var 0) (.add (.add (.mul (.add (.const 1) (.add (.mul
      (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3))))) (.var 9)) (.mul (.add (.const 0) (.add
      (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2)))) (.var 8))) (.neg (.const 0)))) (.mul
      (.var 1) (.add (.add (.mul (.add (.const 1) (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var
      7) (.var 3))))) (.var 8)) (.neg (.mul (.add (.const 0) (.add (.mul (.var 6) (.var 3)) (.mul
      (.var 7) (.var 2)))) (.var 9)))) (.neg (.const 1))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem zeta_inv_alg (u e w v : Cx) :
    Eqv ((u + e) * (w * v)) ((w * u + -ofR (R.ofQ 1)) * v + (ofR (R.ofQ 1) + w * e) * v) :=
  ⟨RE.eqv [u.re, u.im, e.re, e.im, w.re, w.im, v.re, v.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var
      5) (.var 7))))) (.neg (.mul (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.var 7)) (.mul
      (.var 5) (.var 6)))))))
    (e2 := (.add (.add (.mul (.add (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))
      (.neg (.const 1))) (.var 6)) (.neg (.mul (.add (.add (.mul (.var 4) (.var 1)) (.mul (.var 5)
      (.var 0))) (.neg (.const 0))) (.var 7)))) (.add (.mul (.add (.const 1) (.add (.mul (.var 4)
      (.var 2)) (.neg (.mul (.var 5) (.var 3))))) (.var 6)) (.neg (.mul (.add (.const 0) (.add
      (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))) (.var 7))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [u.re, u.im, e.re, e.im, w.re, w.im, v.re, v.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5)
      (.var 6)))) (.mul (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var
      5) (.var 7)))))))
    (e2 := (.add (.add (.mul (.add (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))
      (.neg (.const 1))) (.var 7)) (.mul (.add (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var
      0))) (.neg (.const 0))) (.var 6))) (.add (.mul (.add (.const 1) (.add (.mul (.var 4) (.var
      2)) (.neg (.mul (.var 5) (.var 3))))) (.var 7)) (.mul (.add (.const 0) (.add (.mul (.var 4)
      (.var 3)) (.mul (.var 5) (.var 2)))) (.var 6)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem sum_alg (A B C : Cx) : Eqv ((A + -B) + C) ((A + C) + -B) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.var 4)))
    (e2 := (.add (.add (.var 0) (.var 4)) (.neg (.var 2))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.var 5)))
    (e2 := (.add (.add (.var 1) (.var 5)) (.neg (.var 3))))
    fun v => by qring⟩

theorem addsub2_alg (P R : Cx) : Eqv ((P + R) + -R) P :=
  ⟨RE.eqv [P.re, P.im, R.re, R.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 2))))
    (e2 := (.var 0))
    fun v => by qring,
  RE.eqv [P.re, P.im, R.re, R.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 3))))
    (e2 := (.var 1))
    fun v => by qring⟩

theorem onesplit_alg (x : Cx) : Eqv (ofR (R.ofQ 1)) ((ofR (R.ofQ 1) + x) + -x) :=
  ⟨RE.eqv [x.re, x.im]
    (e1 := (.const 1))
    (e2 := (.add (.add (.const 1) (.var 0)) (.neg (.var 0))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [x.re, x.im]
    (e1 := (.const 0))
    (e2 := (.add (.add (.const 0) (.var 1)) (.neg (.var 1))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-- **`Ψ(s) = −(η + (s−1)η')/(1 + (s−1)η) − R(s)`**, given `1 + (s−1)η(s)` apart from `0`. -/
def PsiOne {j S j' : Nat} (s : Cx) (hE : EDom j S s) (hR : RHalf j' s)
    (b : Apart0 (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hE.1 hE.2)) : Cx :=
  -((eta j S s hE.1 hE.2 + (s + -ofR (R.ofQ 1)) * etaD j S s hE.1 hE.2) * inv _ b) +
    -Rh j' s hR

/-- **`Ψ(s) + 1/(s−1) = Φ(s)`** on `Re s > 1`. -/
theorem PsiOne_eq {j0 j S j' : Nat} {s : Cx} (hs : ZHalf j0 s) (hE : EDom j S s)
    (hR : RHalf j' s)
    (b : Apart0 (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hE.1 hE.2)) :
    Eqv (PsiOne s hE hR b + pinv j0 s (pdom_of_zhalf hs)) (Phi j0 s hs) := by
  have hC : CDom j S j0 s := ⟨hE, pdom_of_zhalf hs⟩
  have hPR := Phi_R_zeta hs
  have hZ := zeta_eqv_zetaC hs hE.1 hE.2 ⟨j0, pdom_of_zhalf hs⟩
  have hD := zetaD_eq_zetaCD hs hC
  have hRR : Eqv (Rh j' s hR) (Rs j0 s hs) := eqv_trans (Rh_eqv _ _) (Rh_eq_Rs hs)
  have hu := mul_inv (s + -ofR (R.ofQ 1)) ⟨j0, pdom_of_zhalf hs⟩
  have hv := mul_inv _ b
  unfold PsiOne pinv
  unfold zetaC at hZ
  unfold zetaCD pinv at hD
  generalize inv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hE.1 hE.2) b = v at hv ⊢
  generalize inv (s + -ofR (R.ofQ 1)) ⟨j0, pdom_of_zhalf hs⟩ = u at hu hZ hD ⊢
  generalize eta j S s hE.1 hE.2 = e at hv hZ ⊢
  generalize etaD j S s hE.1 hE.2 = e1 at hD ⊢
  generalize s + -ofR (R.ofQ 1) = w at hu hv ⊢
  generalize Rh j' s hR = R' at hRR ⊢
  generalize zeta j0 s hs = Z at hPR hZ
  generalize zetaD j0 s hs = D at hPR hD
  generalize Rs j0 s hs = W at hPR hRR
  generalize Phi j0 s hs = P at hPR ⊢
  -- `ζ (s−1)/(1 + (s−1)η) = 1`
  have hZY : Eqv (Z * (w * v)) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects hZ (eqv_refl _)) (eqv_trans (zeta_inv_alg u e w v) (eqv_trans
      (add_respects (eqv_trans (mul_respects (eqv_trans (add_respects hu (eqv_refl _))
        (sub_self_zero _)) (eqv_refl _)) (zero_mul_eqv _)) hv) (zero_add' _)))
  have hXu : Eqv (-((e + w * e1) * v) + u) ((-D) * (w * v)) := by
    refine eqv_trans (eqv_of_norm_sub (R.le_of_eqv (norm_zero_eqv (eqv_trans (pd_alg u e e1 w v)
      (eqv_trans (add_respects (eqv_trans (mul_respects (eqv_trans (add_respects hu (eqv_refl _))
        (sub_self_zero _)) (eqv_refl _)) (zero_mul_eqv _)) (eqv_trans (neg_respects (eqv_trans
          (mul_respects (eqv_refl _) (eqv_trans (add_respects hv (eqv_refl _)) (sub_self_zero _)))
          (mul_zero_eqv _))) neg_zero_eqv)) (zero_add' _)))))) ?_
    exact mul_respects (neg_respects (eqv_symm hD)) (eqv_refl _)
  have hP : Eqv (P + W) ((-D) * (w * v)) :=
    eqv_trans (eqv_symm (mul_one_eqv _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hZY))
      (eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects hPR (eqv_refl _))))
  exact eqv_trans (sum_alg _ _ _) (eqv_trans (add_respects (eqv_trans hXu (eqv_symm hP))
    (neg_respects hRR)) (addsub2_alg _ _))

/-! ## The disk around `s = 1` -/

/-- `1 + x` is apart from `0` for `‖x‖ ≤ 1/2`. -/
def apartOneAdd {x : Cx} (hx : R.Le (norm x) (R.ofQ (invSucc 1))) : Apart0 (ofR (R.ofQ 1) + x) where
  k := 1
  bound := by
    have h : R.Le (R.ofQ 1) (norm (ofR (R.ofQ 1) + x) + R.ofQ (invSucc 1)) :=
      R.le_of_eqv_of_le (R.eqv_symm norm_ofR_one) (R.le_of_eqv_of_le (norm_respects
        (onesplit_alg x)) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _)
          (R.le_of_eqv_of_le (norm_neg _) hx))))
    generalize norm (ofR (R.ofQ 1) + x) = Y at h ⊢
    exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 1))
      (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; decide)
      (R.le_of_le_of_eqv (R.add_le_add h (R.le_refl (-R.ofQ (invSucc 1)))) (RE.eqv [Y]
        (e1 := .add (.add (.var 0) (.const (invSucc 1))) (.neg (.const (invSucc 1))))
        (e2 := .var 0) fun v => by qring))

/-- The radius `1/(2B+8)` with `B = etaB 1 2`. -/
abbrev poleR : Nat := 2 * etaB 1 2 + 7

theorem re_near_one {s : Cx} (hd : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc poleR))) :
    R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (invSucc 7)) :=
  R.le_trans (abs_re_le (s + -ofR (R.ofQ 1))) (R.le_trans hd (R.ofQ_le (invSucc_anti
    (by unfold poleR; omega))))

theorem edom_pole {s : Cx} (hd : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc poleR))) :
    EDom 1 2 s :=
  ⟨near_lower_re (re_near_one hd), R.le_of_eqv_of_le (norm_respects (addback_alg s
    (ofR (R.ofQ 1)))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans hd
      (R.ofQ_le (invSucc_le_one _))) (R.le_of_eqv norm_ofR_one)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const 1) (.const 1)) (e2 := .const (mq 2)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide))))⟩

theorem rhalf_pole {s : Cx} (hd : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc poleR))) :
    RHalf 3 s :=
  rhalf_near (t := s.im) (re_near_one hd)

theorem pole_q : Q.Le (invSucc poleR * mq (etaB 1 2)) (invSucc 1) := by
  unfold Q.Le poleR; simp only [mul_num, mul_den, invSucc, mq, ofInt]; push_cast; omega

theorem pole_small {s : Cx} (hd : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc poleR))) :
    R.Le (norm ((s + -ofR (R.ofQ 1)) * eta 1 2 s (edom_pole hd).1 (edom_pole hd).2))
      (R.ofQ (invSucc 1)) :=
  R.le_trans (norm_mul_le_of hd) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _)
    (eta_norm_le _ _)) (R.ofQ_le pole_q))

/-- **`Φ(s) − 1/(s−1)` on the disk `‖s − 1‖ ≤ 1/(2B+8)`**, including `s = 1`. -/
def PhiPole (s : Cx) (hd : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc poleR))) : Cx :=
  PsiOne s (edom_pole hd) (rhalf_pole hd) (apartOneAdd (pole_small hd))

/-- **`PhiPole(s) + 1/(s−1) = Φ(s)`** on the disk with `Re s > 1`. -/
theorem PhiPole_eq {j0 : Nat} {s : Cx}
    (hd : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc poleR))) (hs : ZHalf j0 s) :
    Eqv (PhiPole s hd + pinv j0 s (pdom_of_zhalf hs)) (Phi j0 s hs) :=
  PsiOne_eq hs _ _ _

theorem pole_one : R.Le (norm (ofR (R.ofQ 1) + -ofR (R.ofQ 1))) (R.ofQ (invSucc poleR)) :=
  R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (invSucc_nonneg _))

/-- **`Ψ(1) = −γ − R(1)`**: the value of `Φ(s) − 1/(s−1)` at `s = 1`. -/
theorem PhiPole_one :
    Eqv (PhiPole (ofR (R.ofQ 1)) pole_one)
      (-eulerGamma + -Rh 3 (ofR (R.ofQ 1)) (rhalf_pole pole_one)) := by
  have hw : Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) := sub_self_zero _
  have hb := mul_inv _ (apartOneAdd (pole_small pole_one))
  have hg : Eqv (eta 1 2 (ofR (R.ofQ 1)) (edom_pole pole_one).1 (edom_pole pole_one).2)
      eulerGamma :=
    eta_eqv _ _ _ _ (eqv_refl _)
  unfold PhiPole PsiOne
  generalize inv (ofR (R.ofQ 1) + (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) *
    eta 1 2 (ofR (R.ofQ 1)) (edom_pole pole_one).1 (edom_pole pole_one).2)
    (apartOneAdd (pole_small pole_one)) = v at hb ⊢
  generalize eta 1 2 (ofR (R.ofQ 1)) (edom_pole pole_one).1 (edom_pole pole_one).2 = e at hb hg ⊢
  generalize etaD 1 2 (ofR (R.ofQ 1)) (edom_pole pole_one).1 (edom_pole pole_one).2 = e1
  generalize ofR (R.ofQ 1) + -ofR (R.ofQ 1) = w at hw hb ⊢
  have hv : Eqv v (ofR (R.ofQ 1)) := by
    refine eqv_trans (eqv_symm (one_mul_eqv v)) (eqv_trans (mul_respects ?_ (eqv_refl _)) hb)
    exact eqv_symm (eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects hw (eqv_refl _))
      (zero_mul_eqv _))) (eqv_symm (add_zero' _)))
  refine add_respects (neg_respects (eqv_trans (mul_respects (eqv_trans (add_respects (eqv_refl _)
    (eqv_trans (mul_respects hw (eqv_refl _)) (zero_mul_eqv _))) (eqv_symm (add_zero' _))) hv)
      (eqv_trans (mul_one_eqv _) hg))) (eqv_refl _)

end Cx

end TDLean.Constructive
