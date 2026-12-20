/-
  TDLean.Constructive.CxHardyNum -- **G7m (Hardy): exponentials beat polynomials, with explicit thresholds**.

  `(K+1)^D e^{−(K+1)/80} ≤ (81(D+1))^D/(j+1)` for `K + 1 = 81(D+1)(j+1)` (`Cx.blockK`): `e^{−1/80} ≤ 80/81`, and by
  Bernoulli in blocks of length `81(j+1)`, `(80/81)^{81(j+1)} ≤ 1/(j+1)` (`qpw_small`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyWin

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem qpwR (q : Q) : ∀ n, R.Eqv (R.pw (R.ofQ q) n) (R.ofQ (Constructive.qpw q n))
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.mul_respects (qpwR q n) (R.eqv_refl _)) (ofQ_mulE _ _)

theorem qpw_addE (q : Q) (a : Nat) : ∀ b, Q.Eqv (Constructive.qpw q (a + b)) (Constructive.qpw q a * Constructive.qpw q b)
  | 0 => by
    show Q.Eqv (Constructive.qpw q a) (Constructive.qpw q a * 1)
    unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  | b + 1 => by
    show Q.Eqv (Constructive.qpw q (a + b) * q) (Constructive.qpw q a * (Constructive.qpw q b * q))
    exact Q.eqv_trans (Q.mul_respects (qpw_addE q a b) (Q.eqv_refl _)) (Q.mul_assoc _ _ _)

theorem qpw_mulexp (q : Q) (b : Nat) : ∀ a, Q.Eqv (Constructive.qpw q (b * a)) (Constructive.qpw (Constructive.qpw q b) a)
  | 0 => Q.eqv_refl _
  | a + 1 => by
    rw [show b * (a + 1) = b * a + b by iring]
    exact Q.eqv_trans (qpw_addE q _ _) (Q.mul_respects (qpw_mulexp q b a) (Q.eqv_refl _))

theorem qpw_leR {q c : Q} (h0 : Q.Le 0 q) (hc : Q.Le q c) (k : Nat) : Q.Le (Constructive.qpw q k) (Constructive.qpw c k) :=
  R.ofQ_le_reflect (R.le_of_eqv_of_le (R.eqv_symm (qpwR q k)) (R.le_of_le_of_eqv (R.pw_mono (R.ofQ_le h0) (R.ofQ_le hc) k)
    (qpwR c k)))

theorem qpw_nonnegR {q : Q} (h0 : Q.Le 0 q) (k : Nat) : Q.Le 0 (Constructive.qpw q k) :=
  R.ofQ_le_reflect (R.le_of_le_of_eqv (R.pw_nonneg (R.ofQ_le h0) k) (qpwR q k))

theorem qpw_inv_cancel (j : Nat) : ∀ D, Q.Eqv (mq ((j + 1) ^ D) * Constructive.qpw (invSucc j) D) 1
  | 0 => by unfold Q.Eqv mq ofInt; simp [Constructive.qpw]
  | D + 1 => by
    have ih := qpw_inv_cancel j D
    have e : Q.Eqv (mq ((j + 1) ^ (D + 1)) * Constructive.qpw (invSucc j) (D + 1))
        ((mq ((j + 1) ^ D) * Constructive.qpw (invSucc j) D) * (mq (j + 1) * invSucc j)) := by
      show Q.Eqv (mq ((j + 1) ^ (D + 1)) * (Constructive.qpw (invSucc j) D * invSucc j)) _
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; rw [Int.pow_succ]; iring
    refine Q.eqv_trans e (Q.eqv_trans (Q.mul_respects ih (show Q.Eqv (mq (j + 1) * invSucc j) 1 by
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl];
      push_cast; iring)) ?_)
    decide

theorem exp_neg80 : R.Le (R.exp (-R.ofQ (invSucc 79))) (R.ofQ (rad 80)) := by
  have hY := R.one_add_le_exp (R.ofQ_le (invSucc_nonneg 79))
  have hX0 := R.exp_nonneg (-R.ofQ (invSucc 79))
  have XY : R.Eqv (R.exp (-R.ofQ (invSucc 79)) * R.exp (R.ofQ (invSucc 79))) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .add (.neg (.const (invSucc 79)))
      (.const (invSucc 79))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)) R.exp_zero)
  have l1 := R.le_of_le_of_eqv (R.mul_le_mul_left' hX0 hY) XY
  have l2 := R.mul_le_mul_nonneg l1 (R.ofQ_le (show Q.Le 0 (rad 80) by decide))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans l2 (R.le_of_eqv ?_))
  · exact RE.eqv [R.exp (-R.ofQ (invSucc 79))] (e1 := .var 0)
      (e2 := .mul (.mul (.var 0) (.add (.const 1) (.const (invSucc 79)))) (.const (rad 80))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv rad invSucc
        simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  · exact RE.eqv [] (e1 := .mul (.const 1) (.const (rad 80))) (e2 := .const (rad 80)) fun v => by simp only [RE.ev]; decide

theorem exp_K80 (K : Nat) : R.Le (R.exp (-R.ofQ (mq (K + 1) * invSucc 79))) (R.ofQ (Constructive.qpw (rad 80) (K + 1))) := by
  have e : R.Eqv (R.exp (-R.ofQ (mq (K + 1) * invSucc 79))) (R.pw (R.exp (-R.ofQ (invSucc 79))) (K + 1)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq (K + 1) * invSucc 79)))
      (e2 := .mul (.const (mq (K + 1))) (.neg (.const (invSucc 79)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, neg_num, neg_den]; push_cast; iring))
      (R.eqv_symm (R.pw_exp _ _))
  exact R.le_of_eqv_of_le e (R.le_of_le_of_eqv (R.pw_mono (R.exp_nonneg _) exp_neg80 (K + 1)) (qpwR _ _))

/-- **Exponentials beat polynomials**: `(K+1)^D e^{−(K+1)/80} ≤ (81(D+1))^D/(j+1)` for `K+1 = (D+1)·81(j+1)`. -/
theorem blockK (D j K : Nat) (hK : K + 1 = 81 * (j + 1) * (D + 1)) :
    R.Le (R.ofQ (mq ((K + 1) ^ D)) * R.exp (-R.ofQ (mq (K + 1) * invSucc 79))) (R.ofQ (mq ((81 * (D + 1)) ^ D) * invSucc j)) := by
  have r0 : Q.Le 0 (rad 80) := by decide
  have b1 : Q.Le (Constructive.qpw (rad 80) (81 * (j + 1))) (invSucc j) := qpw_small 80 j _ (Nat.le_refl _)
  have b2 : Q.Le (Constructive.qpw (rad 80) (K + 1)) (Constructive.qpw (invSucc j) (D + 1)) := by
    rw [hK]
    exact Q.le_trans (Q.le_of_eqv (qpw_mulexp _ _ _)) (qpw_leR (qpw_nonnegR r0 _) b1 (D + 1))
  have hp : (K + 1) ^ D = (81 * (D + 1)) ^ D * (j + 1) ^ D := by
    rw [hK, show 81 * (j + 1) * (D + 1) = (81 * (D + 1)) * (j + 1) by iring, Nat.mul_pow]
  have e : Q.Eqv (mq ((K + 1) ^ D) * Constructive.qpw (invSucc j) (D + 1)) (mq ((81 * (D + 1)) ^ D) * invSucc j) := by
    have c := qpw_inv_cancel j D
    have e1 : Q.Eqv (mq ((K + 1) ^ D) * Constructive.qpw (invSucc j) (D + 1))
        (mq ((81 * (D + 1)) ^ D) * ((mq ((j + 1) ^ D) * Constructive.qpw (invSucc j) D) * invSucc j)) := by
      rw [hp]; show Q.Eqv (mq ((81 * (D + 1)) ^ D * (j + 1) ^ D) * (Constructive.qpw (invSucc j) D * invSucc j)) _
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
    refine Q.eqv_trans e1 (Q.mul_respects (Q.eqv_refl _) (Q.eqv_trans (Q.mul_respects c (Q.eqv_refl _)) ?_))
    unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (exp_K80 K)) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _))
    (R.ofQ_le (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) b2) (Q.le_of_eqv e))))

/-- The θ-decay factor `e^{−(K+1)/80}`. -/
abbrev eK80 (K : Nat) : R := R.exp (-R.ofQ (mq (K + 1) * invSucc 79))

theorem eK80_nonneg (K : Nat) : R.Le (R.ofQ 0) (eK80 K) := R.exp_nonneg _

/-- **`nearB K ≤ 1024E₁(K+1)²·e^{−(K+1)/80}`**. -/
theorem nearBd_le (K : Nat) : R.Le (nearBd K) (R.ofQ (mq (1024 * E1 * (K + 1) ^ 2)) * eK80 K) := by
  have ee : R.Le (R.exp (R.ofQ (invSucc 3) * R.ofQ 1)) (R.ofQ (mq E1)) :=
    R.le_trans (R.exp_mono (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (by decide)))) exp_one_le_E1
  have e2 := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (eK80_nonneg K)
  have e3 := R.mul_nonneg e2 (R.ofQ_le (ofInt_nonneg (0 + 2)))
  have rest0 : R.Le (R.ofQ 0) ((R.ofQ (mq 4) * R.ofQ (mq ((4 * K + 4) * (4 * K + 4)))) *
      ((R.ofQ (mq 2) * eK80 K) * R.ofQ (mq (0 + 2)) + (R.ofQ (mq 2) * eK80 K) * R.ofQ (mq (0 + 2)))) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (R.add_nonneg' e3 e3)
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ee) rest0) (R.le_of_eqv ?_)
  exact RE.eqv [eK80 K] (e1 := .mul (.mul (.const (mq 2)) (.const (mq E1))) (.mul (.mul (.const (mq 4))
      (.const (mq ((4 * K + 4) * (4 * K + 4))))) (.add (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (0 + 2))))
        (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (0 + 2)))))))
    (e2 := .mul (.const (mq (1024 * E1 * (K + 1) ^ 2))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize E1 = e; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; iring

/-- **`b_HD ≤ 353(K+1)²`** for `C₀ = 8K+7`. -/
theorem bHD_le (A K : Nat) : bHD A (8 * K + 7) ≤ 353 * (K + 1) ^ 2 := by
  unfold bHD bPs0
  have : (8 * K + 7 + 1) * ((8 * K + 7 + 1) * (0 + 2) + 2 + 4) ≤ 176 * (K + 1) ^ 2 := by
    have e : (8 * K + 7 + 1) * ((8 * K + 7 + 1) * (0 + 2) + 2 + 4) = 128 * (K + 1) ^ 2 + 48 * (K + 1) := by iring
    rw [e]; have : K + 1 ≤ (K + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos K)
    omega
  have : 1 ≤ (K + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos K)
  omega

/-- **`C_E := 8 + 96·e_B(1)·(E+1)²`** is the Gaussian constant `cE`. -/
theorem cE_eq (E : Nat) : R.Eqv (cE E) (R.ofQ (mq (8 + 8 * gHK 1 0 E))) :=
  RE.eqv [] (e1 := .add (.const (mq 8)) (.mul (.const (mq 8)) (.const (mq (gHK 1 0 E)))))
    (e2 := .const (mq (8 + 8 * gHK 1 0 E))) fun v => by
      simp only [RE.ev]; generalize gHK 1 0 E = g; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]
      push_cast; iring

/-- **`e^{−J} ≤ 1/(J+1)`**. -/
theorem expJ_le_inv (J : Nat) : R.Le (R.exp (-R.ofQ (mq J))) (R.ofQ (invSucc J)) := by
  have hY := R.one_add_le_exp (R.ofQ_le (ofInt_nonneg J))
  have hX0 := R.exp_nonneg (-R.ofQ (mq J))
  have XY : R.Eqv (R.exp (-R.ofQ (mq J)) * R.exp (R.ofQ (mq J))) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .add (.neg (.const (mq J)))
      (.const (mq J))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring)) R.exp_zero)
  have l1 := R.le_of_le_of_eqv (R.mul_le_mul_left' hX0 hY) XY
  have l2 := R.mul_le_mul_nonneg l1 (R.ofQ_le (invSucc_nonneg J))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans l2 (R.le_of_eqv ?_))
  · exact RE.eqv [R.exp (-R.ofQ (mq J))] (e1 := .var 0)
      (e2 := .mul (.mul (.var 0) (.add (.const 1) (.const (mq J)))) (.const (invSucc J))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
        simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  · exact RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc J))) (e2 := .const (invSucc J)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem mq_nn (X : Nat) : R.Le (R.ofQ 0) (R.ofQ (mq X)) := R.ofQ_le (ofInt_nonneg _)

/-- `mq a · mq b = mq (ab)`. -/
theorem mqmul (a b : Nat) : R.Eqv (R.ofQ (mq a) * R.ofQ (mq b)) (R.ofQ (mq (a * b))) :=
  R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))

theorem mqpw (X : Nat) : ∀ k, R.Eqv (R.pw (R.ofQ (mq X)) k) (R.ofQ (mq (X ^ k)))
  | 0 => R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [Nat.pow_zero]; decide)
  | k + 1 => R.eqv_trans (R.mul_respects (mqpw X k) (R.eqv_refl _)) (R.eqv_trans (mqmul _ _) (R.ofQ_eqv (by
      rw [Nat.pow_succ]; exact Q.eqv_refl _)))

theorem exp_le_eB (B : Nat) : R.Le (R.exp (R.ofQ (mq B))) (R.ofQ (mq (eB B))) :=
  R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)

/-- **The window error `8cG ≤ 128E₁/(J+1)`** for `N + 1 = (E+1)J`. -/
theorem gw8_le (E J N : Nat) (hN : N + 1 = (E + 1) * J) : R.Le (gw8 E N) (R.ofQ (mq (128 * E1)) * R.ofQ (invSucc J)) := by
  have hq : Q.Le (mq J) (invSucc E * (mq (N + 1) * mq (N + 1))) := by
    have k : J * (E + 1) ≤ (N + 1) * (N + 1) := by
      rw [hN]; have := Nat.le_mul_self ((E + 1) * J)
      calc J * (E + 1) = (E + 1) * J := Nat.mul_comm _ _
        _ ≤ _ := this
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
    have k' := Int.ofNat_le.mpr k
    push_cast at k'
    rw [Int.mul_one, Int.one_mul, Int.mul_one]; exact k'
  have ex := R.le_trans (R.exp_mono (R.neg_le_neg (R.ofQ_le hq))) (expJ_le_inv J)
  have c1 : R.Le (cG E N) (R.ofQ (mq (16 * E1)) * R.ofQ (invSucc J)) := R.mul_le_mul_left' (mq_nn _) ex
  have t := R.mul_le_mul_nonneg (R.mul_le_mul_left' (mq_nn 2) c1) (mq_nn (0 + 2))
  refine R.le_trans (R.add_le_add t t) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (invSucc J)] (e1 := .add (.mul (.mul (.const (mq 2)) (.mul (.const (mq (16 * E1))) (.var 0)))
      (.const (mq (0 + 2)))) (.mul (.mul (.const (mq 2)) (.mul (.const (mq (16 * E1))) (.var 0))) (.const (mq (0 + 2)))))
    (e2 := .mul (.const (mq (128 * E1))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize E1 = e; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

theorem expU_le (U L : Nat) (hU : U + 1 = 1 + 4 * (L + 1)) :
    R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1))))) (R.ofQ (invSucc (L + 1))) := by
  refine R.le_trans (R.exp_mono (R.neg_le_neg ?_)) (expJ_le_inv (L + 1))
  refine R.le_trans (R.ofQ_le (show Q.Le (mq (L + 1)) (invSucc 3 * mq (U + 1)) by
    rw [hU]; unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega)) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))

/-- **`8c_H(U) ≤ 8·9·256E₁/(L+2)`** for `U = 4(L+1)`. -/
theorem e8_le (U L : Nat) (hU : U + 1 = 1 + 4 * (L + 1)) : R.Le (e8 U) (R.ofQ (mq (8 * (9 * (256 * E1)))) * R.ofQ (invSucc (L + 1))) := by
  have c1 : R.Le (cH U) (R.ofQ (mq (9 * (256 * E1))) * R.ofQ (invSucc (L + 1))) := R.mul_le_mul_left' (mq_nn _) (expU_le U L hU)
  have t := R.mul_le_mul_nonneg (R.mul_le_mul_left' (mq_nn 2) c1) (mq_nn (0 + 2))
  refine R.le_trans (R.add_le_add t t) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (invSucc (L + 1))] (e1 := .add (.mul (.mul (.const (mq 2)) (.mul (.const (mq (9 * (256 * E1)))) (.var 0)))
      (.const (mq (0 + 2)))) (.mul (.mul (.const (mq 2)) (.mul (.const (mq (9 * (256 * E1)))) (.var 0))) (.const (mq (0 + 2)))))
    (e2 := .mul (.const (mq (8 * (9 * (256 * E1))))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize E1 = e; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; iring

/-- **The contour error**: `err ≤ 256·e_B(B_βT₀)e_B(T₀)·b_HD·T₀·e^{−(U+1)/4}` for `0 ≤ y ≤ 2`. -/
theorem errL_le (A C0 Bβ T0 U : Nat) {y1 : Q} (hy0 : Q.Le 0 y1) (hy2 : Q.Le y1 2) :
    R.Le (errL A C0 Bβ T0 U y1) (R.ofQ (mq (256 * eB (Bβ * T0) * eB T0 * bHD A C0 * T0)) *
      R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1))))) := by
  let ex := R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1))))
  have ex0 : R.Le (R.ofQ 0) ex := R.exp_nonneg _
  have hY : R.Le (R.ofQ (Q.abs (y1 - 0))) (R.ofQ (mq 2)) := R.le_trans (R.le_of_eqv (qabs_sub0 hy0))
    (R.ofQ_le (Q.le_trans hy2 (by decide)))
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (Q.abs (y1 - 0))) := R.ofQ_le (abs_nonneg _)
  have vB : R.Le (vC A C0 T0 U) ((R.ofQ (mq (bHD A C0)) * ex) * (R.ofQ (mq 2) * R.ofQ (mq (eB T0)))) :=
    R.mul_le_mul_left' (R.mul_nonneg (mq_nn _) ex0) (R.mul_le_mul_left' (mq_nn 2) (exp_le_eB T0))
  have vB0 := vC_nonneg A C0 T0 U
  have m1 := rmul_le2 vB hY (R.le_trans vB0 vB) hY0
  have s4 := R.add_le_add (R.add_le_add m1 m1) (R.add_le_add m1 m1)
  have lc : R.Le (lamCt A C0 Bβ T0 U y1) (R.ofQ (mq 2) * (R.ofQ (mq (2 * eB (Bβ * T0))) *
      ((((R.ofQ (mq (bHD A C0)) * ex) * (R.ofQ (mq 2) * R.ofQ (mq (eB T0)))) * R.ofQ (mq 2) +
        ((R.ofQ (mq (bHD A C0)) * ex) * (R.ofQ (mq 2) * R.ofQ (mq (eB T0)))) * R.ofQ (mq 2)) +
       (((R.ofQ (mq (bHD A C0)) * ex) * (R.ofQ (mq 2) * R.ofQ (mq (eB T0)))) * R.ofQ (mq 2) +
        ((R.ofQ (mq (bHD A C0)) * ex) * (R.ofQ (mq 2) * R.ofQ (mq (eB T0)))) * R.ofQ (mq 2))))) :=
    R.mul_le_mul_left' (mq_nn 2) (R.mul_le_mul_left' (mq_nn _) s4)
  have eT : Q.Eqv (mq T0 - -(mq T0)) (mq (2 * T0)) := by
    unfold Q.Eqv mq ofInt; show (_ + -_ : Q).num * _ = _ * ((_ + -_ : Q).den : Int)
    simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have hT : R.Eqv (R.ofQ (Q.abs (mq T0 - -(mq T0)))) (R.ofQ (mq (2 * T0))) :=
    R.ofQ_eqv (Q.eqv_trans (Q.abs_respects eT) (Q.abs_of_nonneg (ofInt_nonneg _)))
  have lc0 := lamCt_nonneg A C0 Bβ T0 U y1
  have t := R.le_trans (R.mul_le_mul_nonneg lc (R.ofQ_le (abs_nonneg _))) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hT))
  refine R.le_trans (R.add_le_add t t) (R.le_of_eqv ?_)
  exact RE.eqv [ex] (e1 := .add (.mul (.mul (.const (mq 2)) (.mul (.const (mq (2 * eB (Bβ * T0))))
      (.add (.add (.mul (.mul (.mul (.const (mq (bHD A C0))) (.var 0)) (.mul (.const (mq 2)) (.const (mq (eB T0))))) (.const (mq 2)))
        (.mul (.mul (.mul (.const (mq (bHD A C0))) (.var 0)) (.mul (.const (mq 2)) (.const (mq (eB T0))))) (.const (mq 2))))
      (.add (.mul (.mul (.mul (.const (mq (bHD A C0))) (.var 0)) (.mul (.const (mq 2)) (.const (mq (eB T0))))) (.const (mq 2)))
        (.mul (.mul (.mul (.const (mq (bHD A C0))) (.var 0)) (.mul (.const (mq 2)) (.const (mq (eB T0))))) (.const (mq 2)))))))
      (.const (mq (2 * T0))))
    (.mul (.mul (.const (mq 2)) (.mul (.const (mq (2 * eB (Bβ * T0))))
      (.add (.add (.mul (.mul (.mul (.const (mq (bHD A C0))) (.var 0)) (.mul (.const (mq 2)) (.const (mq (eB T0))))) (.const (mq 2)))
        (.mul (.mul (.mul (.const (mq (bHD A C0))) (.var 0)) (.mul (.const (mq 2)) (.const (mq (eB T0))))) (.const (mq 2))))
      (.add (.mul (.mul (.mul (.const (mq (bHD A C0))) (.var 0)) (.mul (.const (mq 2)) (.const (mq (eB T0))))) (.const (mq 2)))
        (.mul (.mul (.mul (.const (mq (bHD A C0))) (.var 0)) (.mul (.const (mq 2)) (.const (mq (eB T0))))) (.const (mq 2)))))))
      (.const (mq (2 * T0)))))
    (e2 := .mul (.const (mq (256 * eB (Bβ * T0) * eB T0 * bHD A C0 * T0))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize eB (Bβ * T0) = a; generalize eB T0 = b; generalize bHD A C0 = c
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; iring

theorem exp_qT_le {q : Q} (h0 : Q.Le 0 q) (h1 : Q.Le q 1) (B : Nat) :
    R.Le (R.exp (R.ofQ q * R.ofQ (mq B))) (R.ofQ (mq (eB B))) :=
  R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le h1) (mq_nn B)) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const 1) (.const (mq B))) (e2 := .const (mq B)) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num,
      mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)))) (exp_le_eB B)

/-- **`W_max ≤ (e_B(N+1)+1)^{n+1}e_B(N+1)`** for `0 ≤ h ≤ 1`, `|β| ≤ 1`. -/
theorem WM_le {h β : Q} (h0 : Q.Le 0 h) (h1 : Q.Le h 1) (hb : Q.Le (Q.abs β) 1) (n N : Nat) :
    R.Le (R.pw (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) (n + 1) * R.exp (R.ofQ (Q.abs β) * R.ofQ (mq (N + 1))))
      (R.ofQ (mq ((eB (N + 1) + 1) ^ (n + 1) * eB (N + 1)))) := by
  have b0 : R.Le (R.ofQ 0) (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) := R.add_nonneg' (R.exp_nonneg _) (R.ofQ_le (by decide))
  have bb : R.Le (R.exp (R.ofQ h * R.ofQ (mq (N + 1))) + R.ofQ 1) (R.ofQ (mq (eB (N + 1) + 1))) :=
    R.le_trans (R.add_le_add (exp_qT_le h0 h1 (N + 1)) (R.le_refl _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (qofQ_add _ _))
      (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))))
  have p := R.le_of_le_of_eqv (R.pw_mono b0 bb (n + 1)) (mqpw _ _)
  exact R.le_trans (rmul_le2 p (exp_qT_le (abs_nonneg _) hb (N + 1)) (mq_nn _) (R.exp_nonneg _)) (R.le_of_eqv (mqmul _ _))

theorem gauss_half {E : Nat} {b1 : Q} (h : Q.Le (invSucc E * (b1 * b1)) (invSucc 1)) :
    R.Le (R.ofQ (invSucc 1)) (R.exp (-(R.ofQ (invSucc E) * (R.ofQ b1 * R.ofQ b1)))) := by
  have e : R.Eqv (R.ofQ (invSucc E) * (R.ofQ b1 * R.ofQ b1)) (R.ofQ (invSucc E * (b1 * b1))) :=
    RE.eqv [] (e1 := .mul (.const (invSucc E)) (.mul (.const b1) (.const b1))) (e2 := .const (invSucc E * (b1 * b1)))
      fun _ => Q.eqv_refl _
  have s0 : R.Le (R.ofQ 0) (R.ofQ (invSucc E) * (R.ofQ b1 * R.ofQ b1)) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.mul_self_nonneg _)
  refine R.le_trans ?_ (R.one_sub_le_exp_neg s0)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1))))
    fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_eqv_of_le e (R.ofQ_le h))))

/-- **`B₀ = ((ha)²/8)^{n+1} ≥ (h²/8)^{n+1}`** for `h = 1/(H+1)`, `a ≥ 1`. -/
theorem B0_low (H : Nat) {a1 : Q} (ha1 : Q.Le 1 a1) (n : Nat) :
    R.Le (R.ofQ (Constructive.qpw (invSucc 7 * (invSucc H * invSucc H)) (n + 1)))
      (R.pw (R.ofQ (invSucc 7) * ((R.ofQ (invSucc H) * R.ofQ a1) * (R.ofQ (invSucc H) * R.ofQ a1))) (n + 1)) := by
  have hh := R.ofQ_le (invSucc_nonneg H)
  have x1 : R.Le (R.ofQ (invSucc H) * R.ofQ 1) (R.ofQ (invSucc H) * R.ofQ a1) := R.mul_le_mul_left' hh (R.ofQ_le ha1)
  have x0 : R.Le (R.ofQ 0) (R.ofQ (invSucc H) * R.ofQ 1) := R.mul_nonneg hh (R.ofQ_le (by decide))
  have sq := rmul_le2 x1 x1 (R.le_trans x0 x1) x0
  have base0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 7 * (invSucc H * invSucc H))) :=
    R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have bl : R.Le (R.ofQ (invSucc 7 * (invSucc H * invSucc H)))
      (R.ofQ (invSucc 7) * ((R.ofQ (invSucc H) * R.ofQ a1) * (R.ofQ (invSucc H) * R.ofQ a1))) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) sq)
    exact RE.eqv [] (e1 := .const (invSucc 7 * (invSucc H * invSucc H)))
      (e2 := .mul (.const (invSucc 7)) (.mul (.mul (.const (invSucc H)) (.const 1)) (.mul (.const (invSucc H)) (.const 1))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring
  exact R.le_of_eqv_of_le (R.eqv_symm (qpwR _ _)) (R.pw_mono base0 bl (n + 1))

theorem qpw_cancel3 (H n : Nat) :
    Q.Eqv (mq (8 ^ (n + 1) * (H + 1) ^ (n + 1) * (H + 1) ^ (n + 1)) * Constructive.qpw (invSucc 7 * (invSucc H * invSucc H)) (n + 1)) 1 := by
  have m1 := qpw_mul (invSucc 7) (invSucc H * invSucc H) (n + 1)
  have m2 := qpw_mul (invSucc H) (invSucc H) (n + 1)
  have c7 := qpw_inv_cancel 7 (n + 1)
  have cH := qpw_inv_cancel H (n + 1)
  have e : Q.Eqv (mq (8 ^ (n + 1) * (H + 1) ^ (n + 1) * (H + 1) ^ (n + 1)) * Constructive.qpw (invSucc 7 * (invSucc H * invSucc H)) (n + 1))
      ((mq ((7 + 1) ^ (n + 1)) * Constructive.qpw (invSucc 7) (n + 1)) *
        ((mq ((H + 1) ^ (n + 1)) * Constructive.qpw (invSucc H) (n + 1)) * (mq ((H + 1) ^ (n + 1)) * Constructive.qpw (invSucc H) (n + 1)))) := by
    refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.eqv_trans m1 (Q.mul_respects (Q.eqv_refl _) m2))) ?_
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  refine Q.eqv_trans e (Q.eqv_trans (Q.mul_respects c7 (Q.mul_respects cH cH)) ?_)
  decide

theorem natCT (C T : Nat) : 8 * (C * T ^ 2) + 1 ≤ 8 * ((C + 1) * (T + 1)) ^ 2 := by
  have a1 : C * T ^ 2 ≤ C * (T + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ T) 2)
  have a2 : 1 ≤ (T + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos T)
  have a3 : (C + 1) * (T + 1) ^ 2 ≤ ((C + 1) * (T + 1)) ^ 2 := by
    rw [Nat.mul_pow]; exact Nat.mul_le_mul_right _ (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos C))
  have e : (C + 1) * (T + 1) ^ 2 = C * (T + 1) ^ 2 + (T + 1) ^ 2 := by iring
  omega

/-- **`W_T ≤ 2^{−(n+1)}·B₀·e_B(T)`** when `a ≥ 4(c_Q+1)(T+1)`. -/
theorem WTT_le {h a1 β : Q} (h0 : Q.Le 0 h) (hb : Q.Le (Q.abs β) 1) {T : Nat}
    (ha : Q.Le (mq (4 * (Cbd 3 + 1) * (T + 1))) a1) (n : Nat) :
    R.Le (R.pw (R.ofQ (h * h) * (cQ * R.ofQ (mq T * mq T) + R.ofQ (invSucc 7))) (n + 1) * R.exp (R.ofQ (Q.abs β) * R.ofQ (mq T)))
      ((R.ofQ (Constructive.qpw (invSucc 1) (n + 1)) *
        R.pw (R.ofQ (invSucc 7) * ((R.ofQ h * R.ofQ a1) * (R.ofQ h * R.ofQ a1))) (n + 1)) * R.ofQ (mq (eB T))) := by
  have a0 : Q.Le 0 a1 := Q.le_trans (ofInt_nonneg _) ha
  -- `c_Q T² + 1/8 ≤ a²/16`
  have qn : Q.Le (ofInt (Cbd 3 : Int) * (mq T * mq T) + invSucc 7) (invSucc 15 * (mq (4 * (Cbd 3 + 1) * (T + 1)) * mq (4 * (Cbd 3 + 1) * (T + 1)))) := by
    have k := Int.ofNat_le.mpr (natCT (Cbd 3) T)
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast at k ⊢
    have k16 := Int.mul_le_mul_of_nonneg_left k (show (0 : Int) ≤ 16 by decide)
    have e1 : ((Cbd 3 : Int) * ((T : Int) * T) * 8 + 1) * 16 = 16 * (8 * ((Cbd 3 : Int) * (T : Int) ^ 2) + 1) := by iring
    have e2 : 1 * (4 * ((Cbd 3 : Int) + 1) * ((T : Int) + 1) * (4 * ((Cbd 3 : Int) + 1) * ((T : Int) + 1))) * 8 =
        16 * (8 * (((Cbd 3 : Int) + 1) * ((T : Int) + 1)) ^ 2) := by iring
    rw [e1, e2]; exact k16
  -- `a² ≥ (4(c_Q+1)(T+1))²`
  have hA0 : R.Le (R.ofQ 0) (R.ofQ (mq (4 * (Cbd 3 + 1) * (T + 1)))) := mq_nn _
  have asq := rmul_le2 (R.ofQ_le ha) (R.ofQ_le ha) (R.ofQ_le a0) hA0
  -- base: `h²(c_Q T² + 1/8) ≤ ½·(ha)²/8`
  have hh0 : R.Le (R.ofQ 0) (R.ofQ (h * h)) := R.ofQ_le (Q.mul_nonneg h0 h0)
  have inner : R.Le (cQ * R.ofQ (mq T * mq T) + R.ofQ (invSucc 7)) (R.ofQ (invSucc 15) * (R.ofQ a1 * R.ofQ a1)) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.ofQ_le qn) (R.le_trans (R.le_of_eqv ?_)
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) asq)))
    · exact RE.eqv [] (e1 := .add (.mul (.const (ofInt (Cbd 3 : Int))) (.const (mq T * mq T))) (.const (invSucc 7)))
        (e2 := .const (ofInt (Cbd 3 : Int) * (mq T * mq T) + invSucc 7)) fun _ => Q.eqv_refl _
    · exact RE.eqv [] (e1 := .const (invSucc 15 * (mq (4 * (Cbd 3 + 1) * (T + 1)) * mq (4 * (Cbd 3 + 1) * (T + 1)))))
        (e2 := .mul (.const (invSucc 15)) (.mul (.const (mq (4 * (Cbd 3 + 1) * (T + 1)))) (.const (mq (4 * (Cbd 3 + 1) * (T + 1))))))
        fun _ => Q.eqv_refl _
  have base : R.Le (R.ofQ (h * h) * (cQ * R.ofQ (mq T * mq T) + R.ofQ (invSucc 7)))
      (R.ofQ (invSucc 1) * (R.ofQ (invSucc 7) * ((R.ofQ h * R.ofQ a1) * (R.ofQ h * R.ofQ a1)))) := by
    refine R.le_trans (R.mul_le_mul_left' hh0 inner) (R.le_of_eqv ?_)
    exact RE.eqv [R.ofQ a1] (e1 := .mul (.const (h * h)) (.mul (.const (invSucc 15)) (.mul (.var 0) (.var 0))))
      (e2 := .mul (.const (invSucc 1)) (.mul (.const (invSucc 7)) (.mul (.mul (.const h) (.var 0)) (.mul (.const h) (.var 0)))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring
  have b0 : R.Le (R.ofQ 0) (R.ofQ (h * h) * (cQ * R.ofQ (mq T * mq T) + R.ofQ (invSucc 7))) :=
    R.mul_nonneg hh0 (R.add_nonneg' (R.mul_nonneg cQ_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))))
      (R.ofQ_le (invSucc_nonneg _)))
  have pw1 := R.le_of_le_of_eqv (R.pw_mono b0 base (n + 1)) (R.eqv_trans (R.pw_mul _ _ _)
    (R.mul_respects (qpwR _ _) (R.eqv_refl _)))
  exact rmul_le2 pw1 (exp_qT_le (abs_nonneg _) hb T) (R.mul_nonneg (R.ofQ_le (qpw_nonnegR (invSucc_nonneg 1) _))
    (R.pw_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.mul_self_nonneg _)) _)) (R.exp_nonneg _)

/-- `Ξ = 2E₁(K+1)²`, `ξ = 1/(Ξ+1)`. -/
abbrev hXi (K : Nat) : Nat := 2 * E1 * (K + 1) ^ 2

/-- `E + 1 = 16(Ξ+1)²(K+1)`, so that the Gaussian exponent at `ξ` is `K + 1`. -/
abbrev hEp (K : Nat) : Nat := 16 * (hXi K + 1) ^ 2 * (K + 1)

theorem hEp_pos (K : Nat) : 1 ≤ hEp K := by
  unfold hEp; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))) (Nat.succ_pos K)

theorem hEp_le (K : Nat) : hEp K ≤ 144 * E1 ^ 2 * (K + 1) ^ 5 := by
  have hE1 : 1 ≤ E1 := Nat.succ_pos _
  have k1 : 1 ≤ E1 * (K + 1) ^ 2 := Nat.le_trans hE1 (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos K)))
  have x1 : hXi K + 1 ≤ 3 * (E1 * (K + 1) ^ 2) := by unfold hXi; rw [show 2 * E1 * (K + 1) ^ 2 = 2 * (E1 * (K + 1) ^ 2) by iring]; omega
  have x2 := Nat.pow_le_pow_left x1 2
  unfold hEp
  calc 16 * (hXi K + 1) ^ 2 * (K + 1) ≤ 16 * (3 * (E1 * (K + 1) ^ 2)) ^ 2 * (K + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ x2)
    _ = 144 * E1 ^ 2 * (K + 1) ^ 5 := by iring

/-- The constant of `cE ≤ C_E(K+1)^{10}`. -/
abbrev cEc : Nat := 8 + 96 * eB 1 * (20736 * E1 ^ 4)

theorem cE_K (K : Nat) : R.Le (cE (hEp K - 1)) (R.ofQ (mq (cEc * (K + 1) ^ 10))) := by
  have hp := hEp_pos K
  have hE : hEp K - 1 + 1 = hEp K := by omega
  refine R.le_of_eqv_of_le (cE_eq _) (R.ofQ_le ?_)
  have nat : 8 + 8 * gHK 1 0 (hEp K - 1) ≤ cEc * (K + 1) ^ 10 := by
    unfold gHK; rw [hE]
    have e1 : eB (1 * (0 * 0 + 1)) = eB 1 := rfl
    rw [e1]
    have s := Nat.pow_le_pow_left (hEp_le K) 2
    have s' : hEp K * hEp K ≤ 20736 * E1 ^ 4 * (K + 1) ^ 10 := by
      calc hEp K * hEp K = hEp K ^ 2 := by iring
        _ ≤ (144 * E1 ^ 2 * (K + 1) ^ 5) ^ 2 := s
        _ = 20736 * E1 ^ 4 * (K + 1) ^ 10 := by iring
    have p10 : 1 ≤ (K + 1) ^ 10 := Nat.one_le_pow _ _ (Nat.succ_pos K)
    have m := Nat.mul_le_mul_left (96 * eB 1) s'
    calc 8 + 8 * (2 * eB 1 * (6 * hEp K * hEp K)) = 8 + 96 * eB 1 * (hEp K * hEp K) := by iring
      _ ≤ 8 * (K + 1) ^ 10 + 96 * eB 1 * (20736 * E1 ^ 4 * (K + 1) ^ 10) := by omega
      _ = cEc * (K + 1) ^ 10 := by unfold cEc; iring
  unfold Q.Le mq ofInt; simp only []
  have n' := Int.ofNat_le.mpr nat
  rw [show ((1 : Nat) : Int) = 1 from rfl, Int.mul_one, Int.mul_one]; exact n'

end Cx

end TDLean.Constructive
