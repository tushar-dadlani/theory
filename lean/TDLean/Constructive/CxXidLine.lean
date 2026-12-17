/-
  TDLean.Constructive.CxXidLine -- **`ξ'` on the critical line is purely imaginary.**

  `Ξ(t) = ξ(¼ + it/2)` is real (`Cx.Xi_line`), so the derivative of `ξ` along the line has no real part:

  * `Cx.Xid_line_re`: `Re ξ'(¼ + it/2) = 0`, from the derivative of `ξ` along the direction `i/2` and the
    vanishing of `Im ξ` on the line;
  * `Cx.RXd_le_norm`, `Cx.norm_le_RXd`: `|Ξ'(t)| ≤ ‖ξ'(¼ + it/2)‖ ≤ 2|Ξ'(t)|` (the norm is `|Re| + |Im|`
    and `Ξ'(t) = −½ Im ξ'`), so a lower bound for one is a lower bound for the other;
  * `Cx.Xid_line_zero`: `Ξ'(t) = 0` gives `ξ'(¼ + it/2) = 0`.

  Scope: the line only. Nothing is said about zeros of `ξ'` off the line.
-/
import TDLean.Constructive.CxEntire
import TDLean.Constructive.CxXiRolle
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- `Im (A · (d · i/2)) = ½ Re A · d`. -/
theorem im_mul_dir (A : Cx) (d : R) :
    R.Eqv (A * (ofR d * dirU)).im (R.ofQ (invSucc 1) * A.re * d) :=
  RE.eqv [A.re, A.im, d] (e1 := .add (.mul (.var 0) (.add (.mul (.var 2)
        (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0))))
        (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))))
      (.mul (.var 1) (.add (.mul (.var 2)
      (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))
      (.neg (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0))))))))
    (e2 := .mul (.mul (.const (invSucc 1)) (.var 0)) (.var 2)) fun v => by qrh2

theorem norm_dir_step (M : Nat) :
    R.Eqv (norm (ofR (R.ofQ (invSucc M)) * dirU)) (R.ofQ (invSucc M) * R.ofQ (invSucc 1)) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg M))) norm_dirU)

theorem norm_dir_step_le (M : Nat) : R.Le (norm (ofR (R.ofQ (invSucc M)) * dirU)) (R.ofQ (invSucc M)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) norm_dirU)))
    (R.le_trans (half_mul_abs_le _) (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg M)))))

/-- The arithmetic of one step along the line: if `X`, `Y` have no imaginary part and `A` is the derivative
to accuracy `1/(k+1)` for the step `(1/(M+1))·i/2`, then `|Re A| ≤ 1/(k+1)`. -/
theorem re_zero_step {A X Y : Cx} {k M : Nat} (hX : R.Eqv X.im (R.ofQ 0)) (hY : R.Eqv Y.im (R.ofQ 0))
    (H : R.Le (norm (X + -Y + -(A * (ofR (R.ofQ (invSucc M)) * dirU))))
      (R.ofQ (invSucc k) * norm (ofR (R.ofQ (invSucc M)) * dirU))) :
    R.Le (R.abs A.re) (R.ofQ 0 + R.ofQ (ofInt ((1 : Nat) : Int) * invSucc k)) := by
  have h1 : R.Le (R.abs (X.im + -Y.im + -(A * (ofR (R.ofQ (invSucc M)) * dirU)).im))
      (R.ofQ (invSucc k) * norm (ofR (R.ofQ (invSucc M)) * dirU)) :=
    R.le_trans (abs_im_le (X + -Y + -(A * (ofR (R.ofQ (invSucc M)) * dirU)))) H
  have e1 : R.Eqv (X.im + -Y.im + -(A * (ofR (R.ofQ (invSucc M)) * dirU)).im)
      (-(R.ofQ (invSucc 1) * A.re * R.ofQ (invSucc M))) :=
    R.eqv_trans (R.add_respects (R.add_respects hX (R.neg_respects hY)) (R.neg_respects (im_mul_dir A _)))
      (RE.eqv [A.re] (e1 := .add (.add (.const 0) (.neg (.const 0)))
        (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const (invSucc M)))))
        (e2 := .neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const (invSucc M)))) fun v => by qringc)
  have e2 : R.Eqv (R.abs (-(R.ofQ (invSucc 1) * A.re * R.ofQ (invSucc M))))
      (R.ofQ (invSucc 1) * R.abs A.re * R.ofQ (invSucc M)) :=
    R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects
      (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))
        (R.eqv_refl _))) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg M)))))
  have h2 : R.Le (R.ofQ (invSucc 1) * R.abs A.re * R.ofQ (invSucc M))
      (R.ofQ (invSucc k) * (R.ofQ (invSucc M) * R.ofQ (invSucc 1))) :=
    R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (R.abs_respects e1) e2))
      (R.le_of_le_of_eqv h1 (R.mul_respects (R.eqv_refl _) (norm_dir_step M)))
  generalize R.abs A.re = Z at h2 ⊢
  exact R.le_of_eqv_of_le (RE.eqv [Z] (e1 := .var 0)
    (e2 := .mul (.const (mq (2 * (M + 1)))) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const (invSucc M))))
    fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; push_cast; iring)
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) h2) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (2 * (M + 1)))) (.mul (.const (invSucc k))
        (.mul (.const (invSucc M)) (.const (invSucc 1)))))
      (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; iring)))

/-- The step used at `x` for accuracy `1/(k+1)`. -/
abbrev xlM (x : R) (k : Nat) : Nat := (Xi_hasDeriv (R.bound x + 2)).1 k

/-- **`ξ'` is purely imaginary on the critical line**: `Re ξ'(¼ + it/2) = 0`. -/
theorem Xid_line_re (x : R) : R.Eqv (Xid (wLine x)).re (R.ofQ 0) := by
  refine R.eqv_zero_of_abs_le (R.le_of_le_add_small (c := 1) fun k => ?_)
  have hx : Ball (R.bound x + 1) (wLine x) := wLine_ball (R.abs_le_bound x)
  have hb : Ball (R.bound x + 2) (wLine x + ofR (R.ofQ (invSucc (xlM x k))) * dirU) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hx (R.le_trans (norm_dir_step_le _)
      (R.ofQ_le (invSucc_le_one _)))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq (R.bound x + 1))) (.const 1)) (e2 := .const (mq (R.bound x + 1 + 1)))
        fun v => by qringc)))
  have E : Eqv (wLine x + ofR (R.ofQ (invSucc (xlM x k))) * dirU) (wLine (x + R.ofQ (invSucc (xlM x k)))) :=
    eqv_trans (add_respects (eqv_refl _) (mul_respects
      (show Eqv (ofR (R.ofQ (invSucc (xlM x k)))) (ofR (x + R.ofQ (invSucc (xlM x k)) + -x)) from
        ⟨RE.eqv [x] (e1 := .const (invSucc (xlM x k)))
          (e2 := .add (.add (.var 0) (.const (invSucc (xlM x k)))) (.neg (.var 0))) fun v => by qring,
         R.eqv_refl _⟩) (eqv_refl _))) (wLine_add x (x + R.ofQ (invSucc (xlM x k))))
  have hX : R.Eqv (Xi (wLine x + ofR (R.ofQ (invSucc (xlM x k))) * dirU)).im (R.ofQ 0) :=
    R.eqv_trans (Xi_respects E).2 (Xi_line _).2
  have hY : R.Eqv (Xi (wLine x)).im (R.ofQ 0) := (Xi_line x).2
  exact re_zero_step hX hY ((Xi_hasDeriv (R.bound x + 2)).2 k (wLine x) _ (R.le_mq_up hx (Nat.le_succ _)) hb
    (norm_dir_step_le _))

theorem RXd_abs (t : R) : R.Eqv (R.abs (RXd t)) (R.ofQ (invSucc 1) * R.abs (Xid (wLine t)).im) :=
  show R.Eqv (R.abs (-(R.ofQ (invSucc 1) * (Xid (wLine t)).im))) _ from
  R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.eqv_refl _)))

/-- `|Ξ'(t)| ≤ ‖ξ'(¼ + it/2)‖`. -/
theorem RXd_le_norm (t : R) : R.Le (R.abs (RXd t)) (norm (Xid (wLine t))) :=
  R.le_trans (R.le_of_eqv (show R.Eqv (R.abs (-(R.ofQ (invSucc 1) * (Xid (wLine t)).im))) _ from R.abs_neg_eqv _))
    (R.le_trans (abs_half_le _) (abs_im_le (Xid (wLine t))))

/-- `‖ξ'(¼ + it/2)‖ ≤ 2|Ξ'(t)|`. -/
theorem norm_le_RXd (t : R) : R.Le (norm (Xid (wLine t))) (R.ofQ (mq 2) * R.abs (RXd t)) := by
  have h0 : R.Eqv (R.abs (Xid (wLine t)).re) (R.ofQ 0) :=
    R.eqv_trans (R.abs_respects (Xid_line_re t)) R.abs_zero_eqv
  show R.Le (R.abs (Xid (wLine t)).re + R.abs (Xid (wLine t)).im) _
  refine R.le_of_eqv (R.eqv_trans (R.add_respects h0 (R.eqv_refl _)) (R.eqv_symm (R.eqv_trans
    (R.mul_respects (R.eqv_refl _) (RXd_abs t)) ?_)))
  generalize R.abs (Xid (wLine t)).im = Z
  exact RE.eqv [Z] (e1 := .mul (.const (mq 2)) (.mul (.const (invSucc 1)) (.var 0)))
    (e2 := .add (.const 0) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

/-- **A zero of `Ξ'` is a zero of `ξ'`** on the line. -/
theorem Xid_line_zero {t : R} (h : R.Eqv (RXd t) (R.ofQ 0)) : Eqv (Xid (wLine t)) (ofR (R.ofQ 0)) :=
  eqv_zero_of_norm (R.le_trans (norm_le_RXd t) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (R.abs_respects h) R.abs_zero_eqv)) (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 0))
      (e2 := .const 0) fun v => by qr2))))

end Cx

end TDLean.Constructive

