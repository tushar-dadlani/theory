/-
  TDLean.Constructive.CxQShiftK -- **W1108: the kernel bounds `‖P_k‖ ≤ 2k!/3^{k+1}` and the line identity of `Φ_k`**
  (move 16, option B, step 2, T3 of route T, part 2).

  The tower norm is `|Re| + |Im|`, not multiplicative, so the geometric rate `3^{−k−1}` is obtained through `normSq`
  (multiplicative) and `‖x‖² ≤ 2 normSq x`:
  * `Cx.qz3 n = 3^{−n}`, `Cx.qzB k = k!/3^{k+1}` (`= μ_k(3)`);
  * `Cx.qz_nsq9`: `c·a = 1`, `normSq c ≥ 9` ⇒ `normSq a ≤ 1/9`; `Cx.qz_norm_pow`: then `‖aⁿ‖ ≤ 2·3^{−n}`;
  * `Cx.qz_mu`: `μ_k(c) = k!·(1/c)^{k+1}` (from `Cx.qm_closed`), **`Cx.qz_mu_bd`**: `‖μ_k(c)‖ ≤ 2·k!/3^{k+1}`
    when `normSq c ≥ 9`; **`Cx.qz_mP_bd`**: `‖P_k(z)‖ ≤ 2·k!/3^{k+1}` when `normSq(3 ∓ iz) ≥ 9`;
    **`Cx.qz_P_bd`**: the same for the closed form `P̃_k(w)` of W1107;
  * `Cx.qz_A`, `Cx.qz_B`: `3 − iz(w) = 7/2 − 2w`, `3 + iz(w) = 5/2 + 2w`;
  * **`Cx.qz_line`**: on the segment `|t| ≤ 2` of the line `Re w = 3/4`, `Φ_k(3/4 + it) = G(t)·P_k(z_t)`, the
    integrand of `a_k` (`ξ′·kern(ξ) = ξ′/ξ = splitE` by `Cx.xi_split`, `P̃_k = P_k` by `Cx.qz_mu`).

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftB
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Powers of `1/3` -/

/-- `3^{−n}`. -/
def qz3 : Nat → Q
  | 0 => 1
  | n + 1 => qz3 n * invSucc 2

theorem qz3_pos : ∀ n, 0 < (qz3 n).num
  | 0 => by decide
  | n + 1 => by
    show 0 < (qz3 n * invSucc 2).num
    rw [mul_num]; exact Int.mul_pos (qz3_pos n) (by decide)

theorem qz3_nonneg (n : Nat) : Q.Le 0 (qz3 n) := by
  have h := qz3_pos n
  unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

/-- `k!/3^{k+1} = μ_k(3)`. -/
abbrev qzB (k : Nat) : Q := mq (fact k) * qz3 (k + 1)

theorem qzB_nonneg (k : Nat) : Q.Le 0 (qzB k) := Q.mul_nonneg (ofInt_nonneg _) (qz3_nonneg _)

/-! ## `normSq` bounds -/

theorem qz_nsq_one : R.Eqv (normSq (ofR (R.ofQ 1))) (R.ofQ 1) :=
  RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))) (e2 := .const 1) fun v => by
    simp only [RE.ev]; decide

/-- **`c·a = 1`, `normSq c ≥ 9` ⇒ `normSq a ≤ 1/9`.** -/
theorem qz_nsq9 {c a : Cx} (ha : Eqv (c * a) (ofR (R.ofQ 1))) (hc : R.Le (R.ofQ (mq 9)) (normSq c)) :
    R.Le (normSq a) (R.ofQ (invSucc 8)) := by
  have E : R.Eqv (normSq c * normSq a) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul c a)) (R.eqv_trans (normSq_respects ha) qz_nsq_one)
  refine R.le_trans (R.le_of_eqv (RE.eqv [normSq a] (e1 := .var 0)
    (e2 := .mul (.const (invSucc 8)) (.mul (.const (mq 9)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]
      push_cast; iring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 8))
        (R.le_trans (R.mul_le_mul_nonneg hc (normSq_nn a)) (R.le_of_eqv E))) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (invSucc 8)) (.const 1)) (e2 := .const (invSucc 8)) fun v => by
            simp only [RE.ev]; decide)))

theorem qz_q9 (q : Q) : R.Eqv (R.ofQ (q * q) * R.ofQ (invSucc 8)) (R.ofQ ((q * invSucc 2) * (q * invSucc 2))) :=
  RE.eqv [] (e1 := .mul (.const (q * q)) (.const (invSucc 8))) (e2 := .const ((q * invSucc 2) * (q * invSucc 2)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- `normSq a ≤ 1/9` ⇒ `normSq (aⁿ) ≤ 9^{−n}`. -/
theorem qz_nsq_pow {a : Cx} (h : R.Le (normSq a) (R.ofQ (invSucc 8))) :
    ∀ n, R.Le (normSq (qmpw a n)) (R.ofQ (qz3 n * qz3 n))
  | 0 => R.le_of_eqv (R.eqv_trans qz_nsq_one (R.ofQ_eqv (by decide)))
  | n + 1 => by
    show R.Le (normSq (qmpw a n * a)) (R.ofQ ((qz3 n * invSucc 2) * (qz3 n * invSucc 2)))
    exact R.le_trans (R.le_of_eqv (normSq_mul _ _)) (R.le_trans (rmul_le2 (qz_nsq_pow h n) h
      (R.ofQ_le (Q.mul_nonneg (qz3_nonneg n) (qz3_nonneg n))) (normSq_nn a)) (R.le_of_eqv (qz_q9 _)))

theorem qz_two_sq (q : Q) (hq : Q.Le 0 q) :
    R.Le (R.ofQ (mq 2) * R.ofQ (q * q)) (R.ofQ (mq 2 * q) * R.ofQ (mq 2 * q)) :=
  R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le (mq 2) (mq 4) by decide)) (R.ofQ_le (Q.mul_nonneg hq hq)))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 4)) (.const (q * q)))
      (e2 := .mul (.const (mq 2 * q)) (.const (mq 2 * q))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring))

theorem qz_pos2 (n : Nat) : 0 < (mq 2 * qz3 n).num := by
  rw [mul_num]; exact Int.mul_pos (by decide) (qz3_pos n)

/-- **`normSq a ≤ 1/9` ⇒ `‖aⁿ‖ ≤ 2·3^{−n}`.** -/
theorem qz_norm_pow {a : Cx} (h : R.Le (normSq a) (R.ofQ (invSucc 8))) (n : Nat) :
    R.Le (norm (qmpw a n)) (R.ofQ (mq 2 * qz3 n)) :=
  R.le_of_sq_le_q (qz_pos2 n) (norm_nonneg _) (R.le_trans (norm_sq_le_two _) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (by decide)) (qz_nsq_pow h n)) (qz_two_sq _ (qz3_nonneg n))))

/-- `|Re c| ≥ 3` ⇒ `normSq c ≥ 9`. -/
theorem qz_nsq_re {c : Cx} (h : R.Le (R.ofQ (mq 3)) (R.abs c.re)) : R.Le (R.ofQ (mq 9)) (normSq c) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 9)) (e2 := .add (.mul (.const (mq 3)) (.const (mq 3))) (.const 0))
    fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_trans (rmul_le2 h h (R.abs_nonneg _)
      (R.ofQ_le (by decide))) (R.le_of_eqv (abs_sq_eqv _))) (R.mul_self_nonneg _))

/-- `|Im c| ≥ 3` ⇒ `normSq c ≥ 9`. -/
theorem qz_nsq_im {c : Cx} (h : R.Le (R.ofQ (mq 3)) (R.abs c.im)) : R.Le (R.ofQ (mq 9)) (normSq c) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 9)) (e2 := .add (.const 0) (.mul (.const (mq 3)) (.const (mq 3))))
    fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.mul_self_nonneg _) (R.le_trans (rmul_le2 h h
      (R.abs_nonneg _) (R.ofQ_le (by decide))) (R.le_of_eqv (abs_sq_eqv _))))

/-! ## `μ_k(c) = k!·(1/c)^{k+1}` and the bounds of `P_k`, `P̃_k` -/

theorem qz_pw_mul (x y : Cx) : ∀ n, Eqv (qmpw x n * qmpw y n) (qmpw (x * y) n)
  | 0 => ⟨RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .const 1)
      fun v => by simp only [RE.ev]; decide,
    RE.eqv [] (e1 := .add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide⟩
  | n + 1 => by
    show Eqv ((qmpw x n * x) * (qmpw y n * y)) (qmpw (x * y) n * (x * y))
    refine eqv_trans (CE.eqv [qmpw x n, x, qmpw y n, y] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering)) ?_
    exact mul_respects (qz_pw_mul x y n) (eqv_refl _)

theorem qz_pw_one : ∀ n, Eqv (qmpw (ofR (R.ofQ 1)) n) (ofR (R.ofQ 1))
  | 0 => eqv_refl _
  | n + 1 => eqv_trans (mul_respects (qz_pw_one n) (eqv_refl _))
      ⟨RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .const 1)
      fun v => by simp only [RE.ev]; decide,
    RE.eqv [] (e1 := .add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide⟩

/-- **`μ_k(c) = k!·(1/c)^{k+1}`.** -/
theorem qz_mu {c : Cx} (hc : R.Le (R.ofQ 2) c.re) (a : Apart0 c) (k : Nat) :
    Eqv (qmu c hc k) (ofR (R.ofQ (mq (fact k))) * qmpw (inv c a) (k + 1)) := by
  have h1 : Eqv (qmpw c (k + 1) * qmpw (inv c a) (k + 1)) (ofR (R.ofQ 1)) :=
    eqv_trans (qz_pw_mul _ _ _) (eqv_trans (qmpw_resp (mul_inv c a) _) (qz_pw_one _))
  refine eqv_trans (CE.eqv [qmu c hc k] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (fun v => by cering)
    (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm h1)) ?_)
  refine eqv_trans (CE.eqv [qmu c hc k, qmpw c (k + 1), qmpw (inv c a) (k + 1)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2))
    (fun v => by cering) (fun v => by cering)) (mul_respects (qm_closed hc k) (eqv_refl _))

theorem qz_ofR_fact (k : Nat) : R.Le (norm (ofR (R.ofQ (mq (fact k))))) (R.ofQ (mq (fact k))) := qy_nq _

theorem qz_kB (k : Nat) : R.Le (R.ofQ (mq (fact k)) * R.ofQ (mq 2 * qz3 (k + 1))) (R.ofQ (mq 2 * qzB k)) :=
  R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (fact k))) (.const (mq 2 * qz3 (k + 1))))
    (e2 := .const (mq 2 * qzB k)) fun v => by
      simp only [RE.ev, qzB]; generalize qz3 (k + 1) = q; generalize fact k = F
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring)

/-- **`‖μ_k(c)‖ ≤ 2·k!/3^{k+1}`** when `normSq c ≥ 9`. -/
theorem qz_mu_bd {c : Cx} (hc : R.Le (R.ofQ 2) c.re) (a : Apart0 c) (h9 : R.Le (R.ofQ (mq 9)) (normSq c)) (k : Nat) :
    R.Le (norm (qmu c hc k)) (R.ofQ (mq 2 * qzB k)) :=
  R.le_trans (R.le_of_eqv (norm_respects (qz_mu hc a k))) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (rmul_le2 (qz_ofR_fact k) (qz_norm_pow (qz_nsq9 (mul_inv c a) h9) (k + 1)) (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) (qz_kB k)))

theorem qz_half_sum (T : Q) : R.Eqv (R.ofQ (invSucc 1) * (R.ofQ T + R.ofQ T)) (R.ofQ T) :=
  RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.add (.const T) (.const T))) (e2 := .const T) fun v => by
    simp only [RE.ev]; generalize T = x; unfold Q.Eqv invSucc; simp only [mul_num, mul_den, add_num, add_den,
      Int.natCast_mul]; push_cast; iring

theorem qz_half_bd {X Y : Cx} {T : Q} (hX : R.Le (norm X) (R.ofQ T)) (hY : R.Le (norm Y) (R.ofQ T)) :
    R.Le (norm (ofR (R.ofQ (invSucc 1)) * (X + Y))) (R.ofQ T) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 qm_half_norm (R.le_trans (norm_add_le _ _) (R.add_le_add hX hY))
    (R.ofQ_le (invSucc_nonneg 1)) (norm_nonneg _)) (R.le_of_eqv (qz_half_sum T)))

theorem qz_ap {c : Cx} (h : R.Le (R.ofQ 2) c.re) : R.Le (R.ofQ (invSucc 0)) (norm c) :=
  R.le_trans (R.ofQ_le (by decide)) (R.le_trans h (R.le_trans (R.le_abs_self' _) (abs_re_le _)))

/-- **`‖P_k(z)‖ ≤ 2·k!/3^{k+1}`** when `normSq(3 ∓ iz) ≥ 9`. -/
theorem qz_mP_bd {z : Cx} (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) (hA : R.Le (R.ofQ (mq 9)) (normSq (qmA z)))
    (hB : R.Le (R.ofQ (mq 9)) (normSq (qmB z))) (k : Nat) : R.Le (norm (qmP hy k)) (R.ofQ (mq 2 * qzB k)) :=
  qz_half_bd (qz_mu_bd (qmA_re hy) ⟨0, qz_ap (qmA_re hy)⟩ hA k) (qz_mu_bd (qmB_re hy) ⟨0, qz_ap (qmB_re hy)⟩ hB k)

theorem qz_kinv {c : Cx} (h : R.Le (R.ofQ (invSucc 0)) (norm c)) : Eqv (c * kern 0 0 (3 + 1) c) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_refl _) (kern0_inv (c := 0) (E' := 3) (by decide) h)) (mul_inv c _)

theorem qz_kpow_bd {c : Cx} (h : R.Le (R.ofQ (invSucc 0)) (norm c)) (h9 : R.Le (R.ofQ (mq 9)) (normSq c)) (k : Nat) :
    R.Le (norm (qmpw (kern 0 0 (3 + 1) c) (k + 1))) (R.ofQ (mq 2 * qz3 (k + 1))) :=
  qz_norm_pow (qz_nsq9 (qz_kinv h) h9) (k + 1)

/-- **`‖P̃_k(w)‖ ≤ 2·k!/3^{k+1}`** when `normSq(7/2 − 2w), normSq(5/2 + 2w) ≥ 9`. -/
theorem qz_P_bd {w : Cx} (lA : R.Le (R.ofQ (invSucc 0)) (norm (qyA w))) (lB : R.Le (R.ofQ (invSucc 0)) (norm (qyB w)))
    (hA : R.Le (R.ofQ (mq 9)) (normSq (qyA w))) (hB : R.Le (R.ofQ (mq 9)) (normSq (qyB w))) (k : Nat) :
    R.Le (norm (qyP k w)) (R.ofQ (mq 2 * qzB k)) := by
  have h1 : R.Le (norm (ofR (R.ofQ (mq (fact k))) * (qmpw (kern 0 0 (3 + 1) (qyA w)) (k + 1) +
      qmpw (kern 0 0 (3 + 1) (qyB w)) (k + 1)))) (R.ofQ (mq (fact k) * (mq 2 * qz3 (k + 1) + mq 2 * qz3 (k + 1)))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (qz_ofR_fact k) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (qz_kpow_bd lA hA k) (qz_kpow_bd lB hB k)) (R.le_of_eqv R.ofQ_add)))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (ofQ_mulE _ _)))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 qm_half_norm h1 (R.ofQ_le (invSucc_nonneg 1))
    (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (mq (fact k) * (mq 2 * qz3 (k + 1) + mq 2 * qz3 (k + 1)))))
    (e2 := .const (mq 2 * qzB k)) fun v => by
      simp only [RE.ev, qzB]; generalize qz3 (k + 1) = q; generalize fact k = F
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, Int.natCast_mul]; push_cast; iring

/-! ## `3 ∓ iz(w)` -/

theorem qz_wC : Eqv wC (ofR (R.ofQ (-mq 2)) * cI) :=
  ⟨RE.eqv [] (e1 := .const 0) (e2 := .add (.mul (.const (-mq 2)) (.const 0)) (.neg (.mul (.const 0) (.const 1))))
      fun v => by simp only [RE.ev]; decide,
   RE.eqv [] (e1 := .const (-mq 2)) (e2 := .add (.mul (.const (-mq 2)) (.const 1)) (.mul (.const 0) (.const 0)))
      fun v => by simp only [RE.ev]; decide⟩

theorem qz_wD : Eqv wD (ofR (R.ofQ (invSucc 1)) * cI) :=
  ⟨RE.eqv [] (e1 := .const 0) (e2 := .add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1))))
      fun v => by simp only [RE.ev]; decide,
   RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0)))
      fun v => by simp only [RE.ev]; decide⟩

theorem qz_three : Eqv (ofR (R.ofQ 3)) (ofR (R.ofQ (mq 3))) := ofR_respects' (R.ofQ_eqv (by decide))

/-- **`3 − i z(w) = 7/2 − 2w`.** -/
theorem qz_A (w : Cx) : Eqv (qmA (wC * w + wD)) (qyA w) := by
  refine eqv_trans (add_respects qz_three (neg_respects (mul_respects (eqv_refl _)
    (add_respects (mul_respects qz_wC (eqv_refl _)) qz_wD)))) ?_
  exact CE.eqv [w] (e1 := .add (.const (mq 3)) (.neg (.mul .ci (.add (.mul (.mul (.const (-mq 2)) .ci) (.var 0))
      (.mul (.const (invSucc 1)) .ci)))))
    (e2 := .add (.mul (.const (-mq 2)) (.var 0)) (.const (mq 3 + invSucc 1))) (fun v => by cering) (fun v => by cering)

/-- **`3 + i z(w) = 5/2 + 2w`.** -/
theorem qz_B (w : Cx) : Eqv (qmB (wC * w + wD)) (qyB w) := by
  refine eqv_trans (add_respects qz_three (mul_respects (eqv_refl _)
    (add_respects (mul_respects qz_wC (eqv_refl _)) qz_wD))) ?_
  exact CE.eqv [w] (e1 := .add (.const (mq 3)) (.mul .ci (.add (.mul (.mul (.const (-mq 2)) .ci) (.var 0))
      (.mul (.const (invSucc 1)) .ci))))
    (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.const (mq 2 + invSucc 1))) (fun v => by cering) (fun v => by cering)

/-! ## The line identity -/

theorem qz_rE_in {t : R} (h1 : R.Le (R.ofQ (-mq 2)) t) (h2 : R.Le t (R.ofQ (mq 2))) : qyR.In (rE t) :=
  ⟨⟨R.ofQ_le (by decide), R.ofQ_le (by decide)⟩, ⟨h1, h2⟩⟩

theorem qz_kA_eq {t : R} (lA : R.Le (R.ofQ (invSucc 0)) (norm (qyA (rE t)))) :
    Eqv (kern 0 0 (3 + 1) (qyA (rE t))) (inv (qmA (qsZ t)) ⟨0, qz_ap (qmA_re (qc_zim t))⟩) :=
  eqv_trans (kern0_inv (c := 0) (E' := 3) (by decide) lA) (inv_resp (eqv_symm (qz_A (rE t))) _ _)

theorem qz_kB_eq {t : R} (lB : R.Le (R.ofQ (invSucc 0)) (norm (qyB (rE t)))) :
    Eqv (kern 0 0 (3 + 1) (qyB (rE t))) (inv (qmB (qsZ t)) ⟨0, qz_ap (qmB_re (qc_zim t))⟩) :=
  eqv_trans (kern0_inv (c := 0) (E' := 3) (by decide) lB) (inv_resp (eqv_symm (qz_B (rE t))) _ _)

theorem qz_P_alg (h F A B : Cx) : Eqv (h * (F * A + F * B)) (h * (F * (A + B))) :=
  CE.eqv [h, F, A, B] (e1 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 3))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3)))) (fun v => by cering) (fun v => by cering)

/-- **`P̃_k(3/4 + it) = P_k(z_t)`** on the segment of the box. -/
theorem qz_P_line {t : R} (h1 : R.Le (R.ofQ (-mq 2)) t) (h2 : R.Le t (R.ofQ (mq 2))) (k : Nat) :
    Eqv (qyP k (rE t)) (qmP (qc_zim t) k) := by
  have hw := qz_rE_in h1 h2
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (add_respects
    (qz_mu (qmA_re (qc_zim t)) ⟨0, qz_ap (qmA_re (qc_zim t))⟩ k)
    (qz_mu (qmB_re (qc_zim t)) ⟨0, qz_ap (qmB_re (qc_zim t))⟩ k))) (eqv_trans (qz_P_alg _ _ _ _) ?_))
  exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects
    (qmpw_resp (eqv_symm (qz_kA_eq (qy_lowA hw))) _) (qmpw_resp (eqv_symm (qz_kB_eq (qy_lowB hw))) _)))

/-- **`Φ_k(3/4 + it) = G(t)·P_k(z_t)` for `|t| ≤ 2`.** -/
theorem qz_line {c : Nat} (hl : ∀ z, qyR.In z → R.Le (R.ofQ (invSucc c)) (norm (Xi z))) {t : R}
    (h1 : R.Le (R.ofQ (-mq 2)) t) (h2 : R.Le t (R.ofQ (mq 2))) (k : Nat) :
    Eqv (qyPhi (2 * (2 * c + 1) + 1 + 1) k (rE t)) (gedgeF S0.adm t * qmP (qc_zim t) k) := by
  have hw := qz_rE_in h1 h2
  have e1 : Eqv (Xid (rE t) * kern 0 0 (2 * (2 * c + 1) + 1 + 1) (Xi (rE t))) (splitE t) :=
    eqv_trans (mul_respects (eqv_refl _) (kern0_inv (Nat.le_refl _) (hl _ hw))) (xi_split t _)
  exact mul_respects (mul_respects (eqv_refl _) e1) (qz_P_line h1 h2 k)

end Cx

end TDLean.Constructive
