/-
  TDLean.Constructive.CxGeom -- the geometric expansion of `1/(w − z)` on the circle.

  On `γ(t) = z₀ + r e(t)`, `r = 1/(m+1)`, put `b(t) = (m+1) e(−t) = 1/(γ(t) − z₀)` (`Cx.bt`,
  `Cx.ab_one`) and `u = z − z₀`. Then
  * **`1/(γ − z) = Σ_{n<N} (ub)ⁿ b + (ub)ᴺ/(γ − z)`** (`Cx.civ_expand`), by
    `1/(γ − z) = b + ub/(γ − z)`;
  * for `‖u‖ ≤ r/4`, **`‖ub‖ ≤ 1/2`** (`Cx.norm_ub`; the `L¹` norm costs a factor `2`), and
    `‖(ub)ᴺ‖ ≤ 2^{−N}` (`Cx.pow_le_qpw`);
  * **`bⁿ⁺¹ γ' = 2πi (m+1)ⁿ e(−nt)`** (`Cx.bdp`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFourier
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem geo1_alg (cv b u a : Cx) :
    Eqv (cv + -(b + (u * b) * cv))
      (cv * (ofR (R.ofQ 1) + -(a * b)) + b * ((a + -u) * cv + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [cv.re, cv.im, b.re, b.im, u.re, u.im, a.re, a.im]
    (e1 := (.add (.var 0) (.neg (.add (.var 2) (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg
      (.mul (.var 5) (.var 3)))) (.var 0)) (.neg (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var
      5) (.var 2))) (.var 1))))))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.const 1) (.neg (.add (.mul (.var 6) (.var 2)) (.neg
      (.mul (.var 7) (.var 3))))))) (.neg (.mul (.var 1) (.add (.const 0) (.neg (.add (.mul (.var
      6) (.var 3)) (.mul (.var 7) (.var 2)))))))) (.add (.mul (.var 2) (.add (.add (.mul (.add
      (.var 6) (.neg (.var 4))) (.var 0)) (.neg (.mul (.add (.var 7) (.neg (.var 5))) (.var 1))))
      (.neg (.const 1)))) (.neg (.mul (.var 3) (.add (.add (.mul (.add (.var 6) (.neg (.var 4)))
      (.var 1)) (.mul (.add (.var 7) (.neg (.var 5))) (.var 0))) (.neg (.const 0))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [cv.re, cv.im, b.re, b.im, u.re, u.im, a.re, a.im]
    (e1 := (.add (.var 1) (.neg (.add (.var 3) (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg
      (.mul (.var 5) (.var 3)))) (.var 1)) (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5)
      (.var 2))) (.var 0)))))))
    (e2 := (.add (.add (.mul (.var 0) (.add (.const 0) (.neg (.add (.mul (.var 6) (.var 3)) (.mul
      (.var 7) (.var 2)))))) (.mul (.var 1) (.add (.const 1) (.neg (.add (.mul (.var 6) (.var 2))
      (.neg (.mul (.var 7) (.var 3)))))))) (.add (.mul (.var 2) (.add (.add (.mul (.add (.var 6)
      (.neg (.var 4))) (.var 1)) (.mul (.add (.var 7) (.neg (.var 5))) (.var 0))) (.neg (.const
      0)))) (.mul (.var 3) (.add (.add (.mul (.add (.var 6) (.neg (.var 4))) (.var 0)) (.neg (.mul
      (.add (.var 7) (.neg (.var 5))) (.var 1)))) (.neg (.const 1)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem exp_alg (S P b q cv : Cx) : Eqv (S + P * (b + q * cv)) ((S + P * b) + (P * q) * cv) :=
  ⟨RE.eqv [S.re, S.im, P.re, P.im, b.re, b.im, q.re, q.im, cv.re, cv.im]
    (e1 := (.add (.var 0) (.add (.mul (.var 2) (.add (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg
      (.mul (.var 7) (.var 9)))))) (.neg (.mul (.var 3) (.add (.var 5) (.add (.mul (.var 6) (.var
      9)) (.mul (.var 7) (.var 8)))))))))
    (e2 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
      (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 8)) (.neg
      (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 9))))))
    fun v => by qring,
  RE.eqv [S.re, S.im, P.re, P.im, b.re, b.im, q.re, q.im, cv.re, cv.im]
    (e1 := (.add (.var 1) (.add (.mul (.var 2) (.add (.var 5) (.add (.mul (.var 6) (.var 9)) (.mul
      (.var 7) (.var 8))))) (.mul (.var 3) (.add (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg
      (.mul (.var 7) (.var 9)))))))))
    (e2 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.add
      (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.var 9)) (.mul (.add
      (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.var 8)))))
    fun v => by qring⟩

theorem r5_alg (A E B c F : Cx) : Eqv ((A * E) * (B * (c * F))) (c * ((A * B) * (E * F))) :=
  ⟨RE.eqv [A.re, A.im, E.re, E.im, B.re, B.im, c.re, c.im, F.re, F.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul
      (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.var
      5) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))) (.neg (.mul (.add (.mul
      (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var
      9)) (.mul (.var 7) (.var 8)))) (.mul (.var 5) (.add (.mul (.var 6) (.var 8)) (.neg (.mul
      (.var 7) (.var 9))))))))))
    (e2 := (.add (.mul (.var 6) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1)
      (.var 5)))) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul
      (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 9))
      (.mul (.var 3) (.var 8))))))) (.neg (.mul (.var 7) (.add (.mul (.add (.mul (.var 0) (.var
      4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var
      8)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2)
      (.var 8)) (.neg (.mul (.var 3) (.var 9))))))))))
    fun v => by qring,
  RE.eqv [A.re, A.im, E.re, E.im, B.re, B.im, c.re, c.im, F.re, F.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul
      (.var 4) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.var 5) (.add
      (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))) (.mul (.add (.mul (.var 0)
      (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 8))
      (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.var 9)) (.mul
      (.var 7) (.var 8)))))))))
    (e2 := (.add (.mul (.var 6) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1)
      (.var 5)))) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.add (.mul
      (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 8)) (.neg (.mul
      (.var 3) (.var 9))))))) (.mul (.var 7) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg
      (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9)))))
      (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2)
      (.var 9)) (.mul (.var 3) (.var 8)))))))))
    fun v => by qring⟩

theorem fuxd_alg (F U X D : Cx) : Eqv ((F * (U * X)) * D) (U * ((F * X) * D)) :=
  ⟨RE.eqv [F.re, F.im, U.re, U.im, X.re, X.im, D.re, D.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3)
      (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var
      4)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul
      (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3)
      (.var 5)))))) (.var 7)))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1)
      (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
      (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul
      (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var
      4))) (.var 6)))))))
    fun v => by qring,
  RE.eqv [F.re, F.im, U.re, U.im, X.re, X.im, D.re, D.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3)
      (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var
      4)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3)
      (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
      (.var 6))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1)
      (.var 5)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var
      6)))) (.mul (.var 3) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var
      5)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var
      7)))))))
    fun v => by qring⟩

/-! ## Powers -/

theorem pow_le_qpw {z : Cx} {q : Q} (hq : Q.Le 0 q) (hz : R.Le (norm z) (R.ofQ q)) :
    ∀ n, R.Le (norm (pow z n)) (R.ofQ (qpw q n))
  | 0 => R.le_of_eqv norm_ofR_one
  | n + 1 => R.le_trans (norm_mul_le_of (pow_le_qpw hq hz n)) (R.le_trans (R.mul_le_mul_ofQ
      (qpw_nonneg' hq n) hz) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qpw q n)) (.const q))
        (e2 := .const (qpw q n * q)) fun _ => Q.eqv_refl _)))

theorem pow_ofQ (q : Q) : ∀ n, Eqv (pow (ofR (R.ofQ q)) n) (ofR (R.ofQ (qpw q n)))
  | 0 => eqv_refl _
  | n + 1 => eqv_trans (mul_respects (pow_ofQ q n) (eqv_refl _)) (eqv_trans
      (eqv_symm (ofR_mul' _ _)) (ofR_respects (RE.eqv [] (e1 := .mul (.const (qpw q n)) (.const q))
        (e2 := .const (qpw q n * q)) fun _ => Q.eqv_refl _)))

theorem pow_ee (s : R) : ∀ n, Eqv (pow (ee s) n) (ee (R.ofQ (mq n) * s))
  | 0 => eqv_symm (eqv_trans (ee_respects (RE.eqv [s] (e1 := .mul (.const (mq 0)) (.var 0))
      (e2 := .const 0) fun v => by qr2)) ee_zero)
  | n + 1 => eqv_trans (mul_respects (pow_ee s n) (eqv_refl _)) (eqv_trans (ee_add _ _)
      (ee_respects (RE.eqv [s] (e1 := .add (.mul (.const (mq n)) (.var 0)) (.var 0))
        (e2 := .mul (.const (mq (n + 1))) (.var 0)) fun v => by qr2)))

/-! ## `b = 1/(γ − z₀)` -/

/-- `b(t) = (m+1) e(−t)`. -/
def bt (m : Nat) (t : R) : Cx := ofR (R.ofQ (mq (m + 1))) * ee (-t)

theorem ab_one (m : Nat) (t : R) : Eqv ((ofR (R.ofQ (rho m)) * ee t) * bt m t) (ofR (R.ofQ 1)) := by
  unfold bt
  refine eqv_trans (pow_step _ _ _ _) (eqv_trans (mul_respects (eqv_trans (eqv_symm (ofR_mul' _ _))
    (ofR_respects (RE.eqv [] (e1 := .mul (.const (rho m)) (.const (mq (m + 1))))
      (e2 := .const 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv rho; simp only [mul_num, mul_den, mq, ofInt, invSucc,
          Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
        first | iring | (push_cast; iring)))) (eqv_trans (ee_add _ _) (eqv_trans (ee_respects (R.sub_self_eqv _))
          ee_zero))) (one_mul_eqv _))

theorem norm_bt_le (m : Nat) (t : R) : R.Le (norm (bt m t)) (R.ofQ (mq (2 * (m + 1)))) :=
  R.le_trans (norm_mul_le_of (norm_ofR_le (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le
    (ofInt_nonneg _)))))) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (norm_ee_le _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const (mq 2)))
        (e2 := .const (mq (2 * (m + 1)))) fun v => by qr2)))

theorem hz_half {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) :
    R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))) :=
  R.le_trans hz (R.ofQ_le (invSucc_anti (by omega)))

/-- **`‖u b‖ ≤ 1/2`** for `‖u‖ ≤ r/4`. -/
theorem norm_ub {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3))))
    (t : R) : R.Le (norm ((z + -z0) * bt m t)) (R.ofQ (invSucc 1)) :=
  R.le_trans (norm_mul_le_of hz) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _)
    (norm_bt_le m t)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc (4 * m + 3))) (.const (mq (2 * (m + 1)))))
      (e2 := .const (invSucc 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
          Int.natCast_mul]; first | iring | (push_cast; iring))))

/-! ## The expansion -/

theorem civ_step {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    (t : R) : Eqv (civ z0 m z hz t) (bt m t + ((z + -z0) * bt m t) * civ z0 m z hz t) := by
  have hW := mul_inv (cpath z0 (R.ofQ (rho m)) t + -z) ⟨2 * m + 1, circ_apart hz t⟩
  have hW' : Eqv ((ofR (R.ofQ (rho m)) * ee t + -(z + -z0)) * civ z0 m z hz t) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_symm (wz_alg' _ _ _)) (eqv_refl _)) hW
  refine eqv_of_norm_sub (R.le_of_eqv (norm_zero_eqv (eqv_trans (geo1_alg _ _ _
    (ofR (R.ofQ (rho m)) * ee t)) ?_)))
  exact eqv_trans (add_respects (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects
    (eqv_refl _) (neg_respects (ab_one m t))) (sub_self_zero _))) (mul_zero_eqv _))
    (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects hW' (eqv_refl _))
      (sub_self_zero _))) (mul_zero_eqv _))) (zero_add' _)

/-- **`1/(γ − z) = Σ_{n<N} (ub)ⁿ b + (ub)ᴺ/(γ − z)`.** -/
theorem civ_expand {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) : ∀ N,
    Eqv (civ z0 m z hz t) (esum (fun n => pow ((z + -z0) * bt m t) n * bt m t) N +
      pow ((z + -z0) * bt m t) N * civ z0 m z hz t)
  | 0 => eqv_symm (eqv_trans (zero_add' _) (one_mul_eqv _))
  | N + 1 => eqv_trans (civ_expand hz t N) (eqv_trans (add_respects (eqv_refl _)
      (mul_respects (eqv_refl _) (civ_step hz t))) (exp_alg _ _ _ _ _))

theorem pow_term (u b : Cx) (n : Nat) : Eqv (pow (u * b) n * b) (pow u n * (pow b n * b)) :=
  eqv_trans (mul_respects (pow_mul u b n) (eqv_refl _)) (mul_assoc _ _ _)

/-- **`bⁿ⁺¹ γ' = 2πi (m+1)ⁿ e(−nt)`.** -/
theorem bdp (m n : Nat) (t : R) :
    Eqv ((pow (bt m t) n * bt m t) * dpath (R.ofQ (rho m)) t)
      (c2pi * (ofR (R.ofQ (qpw (mq (m + 1)) n)) * ee (-R.ofQ (mq n) * t))) := by
  have hp : Eqv (pow (bt m t) (n + 1)) (ofR (R.ofQ (qpw (mq (m + 1)) (n + 1))) *
      ee (R.ofQ (mq (n + 1)) * -t)) :=
    eqv_trans (pow_mul (ofR (R.ofQ (mq (m + 1)))) (ee (-t)) (n + 1))
      (mul_respects (pow_ofQ _ _) (pow_ee _ _))
  change Eqv (pow (bt m t) (n + 1) * (ofR (R.ofQ (rho m)) * (c2pi * ee t))) _
  refine eqv_trans (mul_respects hp (eqv_refl _)) (eqv_trans (r5_alg _ _ _ _ _)
    (mul_respects (eqv_refl _) (mul_respects (eqv_trans (eqv_symm (ofR_mul' _ _))
      (ofR_respects (RE.eqv [] (e1 := .mul (.const (qpw (mq (m + 1)) (n + 1))) (.const (rho m)))
        (e2 := .const (qpw (mq (m + 1)) n)) fun v => ?_))) (eqv_trans (ee_add _ _)
          (ee_respects (RE.eqv [t] (e1 := .add (.mul (.const (mq (n + 1))) (.neg (.var 0)))
            (.var 0)) (e2 := .mul (.neg (.const (mq n))) (.var 0)) fun v => by qr2))))))
  simp only [RE.ev]
  change Q.Eqv (qpw (mq (m + 1)) n * mq (m + 1) * invSucc m) (qpw (mq (m + 1)) n)
  refine Q.eqv_trans (Q.mul_assoc _ _ _) (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) ?_)
    (qmul_one _))
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
