/-
  TDLean.Constructive.CxQShiftG -- **W1114: the moment side of the local identity, `s·E(s) = C − s·Σ c_k a_k + …`**
  (move 16, option B, step 2, T6 of route T, part 2).

  With `c_k = (3 − s)ᵏ/k!` and `m̃_k = ∫₀^∞ F(u)uᵏe^{−3u} du = C·k!/3^{k+1} − a_k` (`Cx.qt_mom`, `Cx.qo_mu3`):
  * `c_k·k!/3^{k+1} = (3 − s)ᵏ/3^{k+1}` (`Cx.qg_ck`) and the geometric sum
    **`Cx.qg_geo`**: `s·Σ_{k≤n} (3 − s)ᵏ/3^{k+1} + (3 − s)^{n+1}/3^{n+1} = 1`;
  * **`Cx.qg_main`**: `‖s·E(s) − C + C(3 − s)^{n+1}/3^{n+1} + s·Σ_{k≤n} c_k a_k‖ ≤ ‖s‖·2θ^{n+1}(C + M)(j_b + 1)`
    for `‖3 − s‖ ≤ θ(3 − 1/(j_b+1))` (from W1113, `Cx.qx_taylor`).

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftX
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `c_k·μ_k(3) = (3 − s)ᵏ/3^{k+1}`. -/
theorem qg_ck (s : Cx) (k : Nat) :
    Eqv (qxc s k * ofR (R.ofQ (qzB k))) (pow (qxr s) k * ofR (R.ofQ (qz3 (k + 1)))) := by
  have e : Eqv (ecoef k * ofR (R.ofQ (qzB k))) (ofR (R.ofQ (qz3 (k + 1)))) := by
    refine eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' ?_)
    have h := R.ofQ_eqv (tm_fact k)
    refine R.eqv_trans (RE.eqv [] (e1 := .mul (.const (tm (mq 1) k)) (.const (mq (fact k) * qz3 (k + 1))))
      (e2 := .mul (.const (mq (fact k) * tm (mq 1) k)) (.const (qz3 (k + 1)))) fun v => by
        simp only [RE.ev]; generalize tm (mq 1) k = t; generalize qz3 (k + 1) = z; generalize fact k = F
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring) ?_
    refine R.eqv_trans (R.mul_respects h (R.eqv_refl _)) ?_
    exact RE.eqv [] (e1 := .mul (.const 1) (.const (qz3 (k + 1)))) (e2 := .const (qz3 (k + 1))) fun v => by
      simp only [RE.ev]; generalize qz3 (k + 1) = z; unfold Q.Eqv
      simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  exact eqv_trans (CE.eqv [ecoef k, pow (qxr s) k, ofR (R.ofQ (qzB k))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)) (mul_respects (eqv_refl _) e)

/-- `m̃_k = C·μ_k(3) − a_k`. -/
theorem qg_hint (H : QsH) (k : Nat) :
    Eqv (HInt (qtF H.C k) (qt_loc H.hG H.C k).2 (qt_dec H.hG H.C k))
      (ofR H.C * ofR (R.ofQ (qzB k)) + ofR (R.ofQ (-1)) * qak H.hG k) :=
  eqv_trans (qt_mom H.hG H.C k) (add_respects (mul_respects (eqv_refl _) (qo_mu3 k)) (eqv_refl _))

theorem qg_term (H : QsH) (s : Cx) (k : Nat) :
    Eqv (qxc s k * HInt (qtF H.C k) (qt_loc H.hG H.C k).2 (qt_dec H.hG H.C k))
      (ofR H.C * (pow (qxr s) k * ofR (R.ofQ (qz3 (k + 1)))) + ofR (R.ofQ (-1)) * (qxc s k * qak H.hG k)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (qg_hint H k)) ?_
  refine eqv_trans (CE.eqv [qxc s k, ofR H.C, ofR (R.ofQ (qzB k)), qak H.hG k]
    (e1 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.const (-1)) (.var 3))))
    (e2 := .add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.const (-1)) (.mul (.var 0) (.var 3))))
    (fun v => by cering) (fun v => by cering)) ?_
  exact add_respects (mul_respects (eqv_refl _) (qg_ck s k)) (eqv_refl _)

theorem qg_sum (H : QsH) (s : Cx) : ∀ n,
    Eqv (dsum (fun k => qxc s k * HInt (qtF H.C k) (qt_loc H.hG H.C k).2 (qt_dec H.hG H.C k)) n)
      (ofR H.C * dsum (fun k => pow (qxr s) k * ofR (R.ofQ (qz3 (k + 1)))) n +
        ofR (R.ofQ (-1)) * dsum (fun k => qxc s k * qak H.hG k) n)
  | 0 => qg_term H s 0
  | n + 1 => eqv_trans (add_respects (qg_sum H s n) (qg_term H s (n + 1)))
      (CE.eqv [ofR H.C, dsum (fun k => pow (qxr s) k * ofR (R.ofQ (qz3 (k + 1)))) n,
        dsum (fun k => qxc s k * qak H.hG k) n, pow (qxr s) (n + 1) * ofR (R.ofQ (qz3 (n + 1 + 1))),
        qxc s (n + 1) * qak H.hG (n + 1)]
        (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.const (-1)) (.var 2)))
          (.add (.mul (.var 0) (.var 3)) (.mul (.const (-1)) (.var 4))))
        (e2 := .add (.mul (.var 0) (.add (.var 1) (.var 3))) (.mul (.const (-1)) (.add (.var 2) (.var 4))))
        (fun v => by cering) (fun v => by cering))

theorem qg_z3 (n : Nat) : Eqv (ofR (R.ofQ (qz3 (n + 1)))) (ofR (R.ofQ (qz3 n)) * ofR (R.ofQ (invSucc 2))) :=
  eqv_trans (ofR_respects' (R.eqv_symm (ofQ_mulE _ _))) (ofR_mul' _ _)

/-- **The geometric sum**: `s·Σ_{k≤n} (3 − s)ᵏ/3^{k+1} + (3 − s)^{n+1}/3^{n+1} = 1`. -/
theorem qg_geo (s : Cx) : ∀ n,
    Eqv (s * dsum (fun k => pow (qxr s) k * ofR (R.ofQ (qz3 (k + 1)))) n +
      pow (qxr s) (n + 1) * ofR (R.ofQ (qz3 (n + 1)))) (ofR (R.ofQ 1))
  | 0 => by
    show Eqv (s * (ofR (R.ofQ 1) * ofR (R.ofQ (1 * invSucc 2))) +
      (ofR (R.ofQ 1) * (ofR (R.ofQ 3) + -s)) * ofR (R.ofQ (1 * invSucc 2))) (ofR (R.ofQ 1))
    refine eqv_trans (add_respects (eqv_refl _) (mul_respects (mul_respects (eqv_refl _)
      (add_respects qz_three (eqv_refl _))) (eqv_refl _))) ?_
    exact CE.eqv [s] (e1 := .add (.mul (.var 0) (.mul (.const 1) (.const (1 * invSucc 2))))
        (.mul (.mul (.const 1) (.add (.const (mq 3)) (.neg (.var 0)))) (.const (1 * invSucc 2))))
      (e2 := .const 1) (fun v => by cering) (fun v => by cering)
  | n + 1 => by
    have ih := qg_geo s n
    refine eqv_trans ?_ ih
    show Eqv (s * (dsum (fun k => pow (qxr s) k * ofR (R.ofQ (qz3 (k + 1)))) n +
        pow (qxr s) (n + 1) * ofR (R.ofQ (qz3 (n + 1 + 1)))) +
      (pow (qxr s) (n + 1) * (ofR (R.ofQ 3) + -s)) * ofR (R.ofQ (qz3 (n + 1 + 1)))) _
    refine eqv_trans (add_respects (mul_respects (eqv_refl _) (add_respects (eqv_refl _)
      (mul_respects (eqv_refl _) (qg_z3 (n + 1))))) (mul_respects (mul_respects (eqv_refl _)
        (add_respects qz_three (eqv_refl _))) (qg_z3 (n + 1)))) ?_
    exact CE.eqv [s, dsum (fun k => pow (qxr s) k * ofR (R.ofQ (qz3 (k + 1)))) n, pow (qxr s) (n + 1),
        ofR (R.ofQ (qz3 (n + 1)))]
      (e1 := .add (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.mul (.var 3) (.const (invSucc 2))))))
        (.mul (.mul (.var 2) (.add (.const (mq 3)) (.neg (.var 0)))) (.mul (.var 3) (.const (invSucc 2)))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun v => by cering) (fun v => by cering)

theorem qg_alg (s E C GS AS P : Cx) (hg : Eqv (s * GS + P) (ofR (R.ofQ 1))) :
    Eqv (s * E + ofR (R.ofQ (-1)) * C + C * P + s * AS)
      (s * (E + ofR (R.ofQ (-1)) * (C * GS + ofR (R.ofQ (-1)) * AS))) := by
  have e : Eqv (s * (E + ofR (R.ofQ (-1)) * (C * GS + ofR (R.ofQ (-1)) * AS)))
      (s * E + ofR (R.ofQ (-1)) * C * (s * GS + P) + C * P + s * AS) :=
    CE.eqv [s, E, C, GS, AS, P]
      (e1 := .mul (.var 0) (.add (.var 1) (.mul (.const (-1)) (.add (.mul (.var 2) (.var 3))
        (.mul (.const (-1)) (.var 4))))))
      (e2 := .add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.mul (.const (-1)) (.var 2))
        (.add (.mul (.var 0) (.var 3)) (.var 5)))) (.mul (.var 2) (.var 5))) (.mul (.var 0) (.var 4)))
      (fun v => by cering) (fun v => by cering)
  refine eqv_symm (eqv_trans e (add_respects (add_respects (add_respects (eqv_refl _) (eqv_trans
    (mul_respects (eqv_refl _) hg) (mul_one_eqv _))) (eqv_refl _)) (eqv_refl _)))

/-- **The moment side of the local identity**:
  `‖s·E(s) − C + C(3 − s)^{n+1}/3^{n+1} + s·Σ_{k≤n} c_k a_k‖ ≤ ‖s‖·2θ^{n+1}(C + M)(j_b + 1)`. -/
theorem qg_main (H : QsH) {j : Nat} {s : Cx} (hs : qeDom j s) {θ : Q} (hθ0 : Q.Le 0 θ) (hθ1 : Q.Le θ 1)
    {jb : Nat} (hr : R.Le (norm (qxr s)) (R.ofQ θ * R.ofQ (qxb jb))) (n : Nat) :
    R.Le (norm (s * qE H j s hs + ofR (R.ofQ (-1)) * ofR H.C +
        ofR H.C * (pow (qxr s) (n + 1) * ofR (R.ofQ (qz3 (n + 1)))) + s * dsum (fun k => qxc s k * qak H.hG k) n))
      (norm s * ((R.ofQ (mq 2) * R.pw (R.ofQ θ) (n + 1)) * ((H.C + R.ofQ (mq H.M)) * R.ofQ (mq (jb + 1))))) := by
  have t := qx_taylor H hs hθ0 hθ1 hr n
  have e := qg_alg s (qE H j s hs) (ofR H.C) (dsum (fun k => pow (qxr s) k * ofR (R.ofQ (qz3 (k + 1)))) n)
    (dsum (fun k => qxc s k * qak H.hG k) n) (pow (qxr s) (n + 1) * ofR (R.ofQ (qz3 (n + 1)))) (qg_geo s n)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _)
    (R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (eqv_symm (qg_sum H s n)))))) t)))

end Cx

end TDLean.Constructive
