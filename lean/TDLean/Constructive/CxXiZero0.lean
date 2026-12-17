/-
  TDLean.Constructive.CxXiZero0 -- **`Ξ(0) ≥ 1/4`**: on `u ≥ n`, each theta term of `I(1/4)` is at most
  `2 exp(u/4 − π(m+1)²e^u) ≤ (1/8)(m+1)^{−2}(n+1)^{−2}` (from `π ≥ 3`, `e^u ≥ 1 + u`, `e³ ≥ 16`,
  `log(k+1) ≤ k`), so `|I(1/4)| ≤ 1` and `Ξ(0) = 1/2 − I(1/4)/4 ≥ 1/4` (`Cx.RXi0_pos`). The left end of
  the certified sign change.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxExpCert
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `e^{−3} ≤ 1/16`. -/
theorem exp_m3_le : R.Le (R.exp (-R.ofQ (mq 3))) (R.ofQ (invSucc 15)) := by
  have h1 : R.Eqv (R.exp (-R.ofQ (mq 3)) * R.exp (R.ofQ (mq 3))) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .add (.neg (.const (mq 3)))
      (.const (mq 3))) (e2 := .const 0) fun v => by qr2)) R.exp_zero)
  have h2 := R.mul_le_mul_left' (R.exp_nonneg (-R.ofQ (mq 3))) e3_ge16
  have h3 := R.mul_le_mul_nonneg (R.le_trans h2 (R.le_of_eqv h1)) (R.ofQ_le (invSucc_nonneg 15))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc 15)))
    (e2 := .const (invSucc 15)) fun v => by qrh2)))
  exact RE.eqv [R.exp (-R.ofQ (mq 3))] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.const (mq 16))) (.const (invSucc 15))) fun v => by qrh2

theorem q12m_nonneg (m : Nat) : Q.Le 0 (1 + mq 2 * mq m) := by
  unfold Q.Le mq ofInt
  simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; omega

/-- **The exponent inequality** for the theta terms at `t = 0`. -/
theorem xi0_exp {x : R} {m n : Nat} (hx : R.Le (R.ofQ (mq n)) x) :
    R.Le (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x))
      (-R.ofQ (mq 3) + (-(R.ofQ 2 * R.lnat n) + -(R.ofQ 2 * R.lnat m))) := by
  have h0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (ofInt_nonneg n)) hx
  have hpi : R.Le (R.ofQ 3) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) pi_ge_cert
  have hm : R.Le (R.ofQ (1 + mq 2 * mq m)) (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) :=
    R.le_trans (R.ofQ_le (show Q.Le (1 + mq 2 * mq m) (mq (m + 1) * mq (m + 1)) by
      unfold Q.Le mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring_nf
      have h := Int.natCast_nonneg (m ^ 2); push_cast at h; omega))
      (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1) * mq (m + 1)))
        (e2 := .mul (.const (mq (m + 1))) (.const (mq (m + 1)))) fun _ => Q.eqv_refl _))
  have he := R.one_add_le_exp h0
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (1 + mq 2 * mq m)) := R.ofQ_le (q12m_nonneg m)
  have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + x) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) h0)
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hpi
  have hM0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) := R.le_trans hq0 hm
  -- `3(1+2m)(1+x) ≤ π(m+1)²eˣ`
  have hP : R.Le ((R.ofQ 3 * R.ofQ (1 + mq 2 * mq m)) * (R.ofQ 1 + x))
      (R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x) :=
    R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hpi hq0) h1x) (R.le_trans (R.mul_le_mul_nonneg
      (R.mul_le_mul_left' hpi0 hm) h1x) (R.mul_le_mul_left' (R.mul_nonneg hpi0 hM0) he))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hP)) ?_
  -- rearrange: `x/4 − 3(1+2m)(1+x) = −3 + (−2x − 2m) + (−3x/4 − 4m − 6mx)`
  have hln := R.lnat_le_nat n
  have hlm := R.lnat_le_nat m
  have hmx : R.Le (R.ofQ 0) (R.ofQ (mq m) * x) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg m)) h0
  refine R.le_trans (R.le_of_eqv (RE.eqv [x]
    (e1 := .add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.const 3) (.const (1 + mq 2 * mq m)))
      (.add (.const 1) (.var 0)))))
    (e2 := .add (.add (.neg (.const (mq 3))) (.add (.neg (.mul (.const 2) (.var 0))) (.neg (.mul (.const 2) (.const (mq m))))))
      (.add (.add (.neg (.mul (.const (mq 3 * invSucc 3)) (.var 0))) (.neg (.mul (.const (mq 4)) (.const (mq m)))))
        (.neg (.mul (.const (mq 6)) (.mul (.const (mq m)) (.var 0)))))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]; push_cast; iring)) ?_
  have hxn : R.Le (R.lnat n) x := R.le_trans hln hx
  have A : R.Le (-(R.ofQ 2 * x)) (-(R.ofQ 2 * R.lnat n)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hxn)
  have B : R.Le (-(R.ofQ 2 * R.ofQ (mq m))) (-(R.ofQ 2 * R.lnat m)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hlm)
  have C1 : R.Le (-(R.ofQ (mq 3 * invSucc 3) * x)) (R.ofQ 0) :=
    R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 3) (invSucc_nonneg 3))) h0))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
  have C2 : R.Le (-(R.ofQ (mq 4) * R.ofQ (mq m))) (R.ofQ 0) :=
    R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 4)) (R.ofQ_le (ofInt_nonneg m))))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
  have C3 : R.Le (-(R.ofQ (mq 6) * (R.ofQ (mq m) * x))) (R.ofQ 0) :=
    R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 6)) hmx))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.add_le_add A B))
    (R.add_le_add (R.add_le_add C1 C2) C3)) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat n, R.ofQ 2 * R.lnat m]
    (e1 := .add (.add (.neg (.const (mq 3))) (.add (.neg (.var 0)) (.neg (.var 1)))) (.add (.add (.const 0) (.const 0)) (.const 0)))
    (e2 := .add (.neg (.const (mq 3))) (.add (.neg (.var 0)) (.neg (.var 1)))) fun v => by qr2

/-- The theta terms of `I(1/4)`: `|exp((1/4)x − π(m+1)²eˣ)| ≤ (1/8)(n+1)^{−2}(m+1)^{−2}` for `x ≥ n`. -/
theorem xi0_term {x : R} {m n : Nat} (hx : R.Le (R.ofQ (mq n)) x) :
    R.Le (norm (thT (wLine (R.ofQ 0)) m x)) ((R.ofQ (invSucc 7) * r2 n) * r2 m) := by
  have hre : R.Eqv (wLine (R.ofQ 0) * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re
      (R.ofQ (invSucc 3) * x + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp x)) := by
    show R.Eqv (R.ofQ (invSucc 3) * x + -((R.ofQ (invSucc 1) * R.ofQ 0) * R.ofQ 0) + -(R.exp (R.Lm m) * R.exp x)) _
    refine R.eqv_trans (R.add_respects (RE.eqv [x] (e1 := .add (.mul (.const (invSucc 3)) (.var 0))
      (.neg (.mul (.mul (.const (invSucc 1)) (.const 0)) (.const 0)))) (e2 := .mul (.const (invSucc 3)) (.var 0))
      fun v => by qrh2) (R.neg_respects (R.mul_respects (R.exp_Lm m) (R.eqv_refl _)))) (R.eqv_refl _)
  have hE := xi0_exp (m := m) hx
  have h1 := norm_exp_le2 (wLine (R.ofQ 0) * ofR x + -ofR (R.exp (R.Lm m) * R.exp x))
  have h2 : R.Le (R.exp (wLine (R.ofQ 0) * ofR x + -ofR (R.exp (R.Lm m) * R.exp x)).re)
      (R.exp (-R.ofQ (mq 3)) * (r2 n * r2 m)) := by
    refine R.le_trans (R.exp_mono (R.le_of_eqv_of_le hre hE)) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.exp_respects ?_) (R.exp_respects ?_))))
    · exact RE.eqv [R.lnat n] (e1 := .neg (.mul (.const 2) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by qrh2
    · exact RE.eqv [R.lnat m] (e1 := .neg (.mul (.const 2) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by qrh2
  have hr0 : R.Le (R.ofQ 0) (r2 n * r2 m) := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_trans h2 (R.mul_le_mul_nonneg exp_m3_le hr0))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 n, r2 m] (e1 := .mul (.const (mq 2)) (.mul (.const (invSucc 15)) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.mul (.const (invSucc 7)) (.var 0)) (.var 1)) fun v => by qrh2

/-- **`|ψ`-integrand of `I(1/4)| ≤ (1/4)(n+1)^{−2}` on `u ≥ n`.** -/
theorem GV0_bd (n : Nat) (u : R) (hu : R.Le (R.ofQ (mq n)) u) :
    R.Le (norm (GV (wLine (R.ofQ 0)) u)) (R.ofQ (invSucc 3) * r2 n) := by
  have hx : R.Le (R.ofQ (mq n)) (R.rpos u) := R.le_trans hu (R.le_rpos u)
  have hc : R.Le (R.ofQ 0) (R.ofQ (invSucc 7) * r2 n) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 7)) (R.exp_nonneg _)
  have h := dLim_norm_real (rpb_dbound (thTc_rpb (norm_le_cxM (wLine (R.ofQ 0)))) u) hc
    (fun m => xi0_term (m := m) hx)
  refine R.le_trans h (R.le_of_eqv ?_)
  exact RE.eqv [r2 n] (e1 := .mul (.mul (.const (invSucc 7)) (.var 0)) (.const (mq (0 + 2))))
    (e2 := .mul (.const (invSucc 3)) (.var 0)) fun v => by qrh2

/-- **`|I(1/4)| ≤ 1`.** -/
theorem Iw0_bd : R.Le (norm (Iw (wLine (R.ofQ 0)))) (R.ofQ 1) :=
  R.le_trans (HInt_le _ _ (R.ofQ_le (invSucc_nonneg 3)) GV0_bd) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (invSucc 3)) (.const (mq 4))) (e2 := .const 1) fun v => by qrh2))

/-- **`Ξ(0) ≥ 1/4`.** -/
theorem RXi0_pos : R.Le (R.ofQ (invSucc 3)) (RXi (R.ofQ 0)) := by
  have hre : R.Le (Iw (wLine (R.ofQ 0))).re (R.ofQ 1) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) Iw0_bd)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (RXi_real (R.ofQ 0))))
  refine R.le_trans ?_ (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_le_mul_left'
    (R.add_nonneg' (R.ofQ_le (invSucc_nonneg 3)) (R.mul_self_nonneg _)) hre)))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3))
    (e2 := .add (.const (invSucc 1)) (.neg (.mul (.add (.const (invSucc 3)) (.mul (.const 0) (.const 0))) (.const 1))))
    fun v => by qrh2)

end Cx

end TDLean.Constructive
