/-
  TDLean.Constructive.CxSpeiserLine -- **Speiser's identity on the critical line.**

  With `Ξ_P(w) = π^{−w} Γ(w) ζ(2w)` (the completed zeta function in the variable `w = s/2`) and
  `w = ¼ + it/2` (so `2w = ½ + it`):

  * `Cx.XiP_line_im`: `Im Ξ_P(¼ + it/2) = 0` (from `ξ(w) = 2w(w − ½)·Ξ_P(w)`, `ξ` real on the line, and
    `2w(w − ½) = −(1/8 + t²/2)` real and apart from `0`);
  * `Cx.XiPD_line_re`: `Re Ξ_P′(¼ + it/2) = 0` (the derivative of a real function along the direction `i/2`);
  * `Cx.speiser_line`: `Re (−log π + ψ(w) + 2·ζ′/ζ(2w)) = 0` at `w = ¼ + it/2`, wherever `ζ(½ + it)` is apart
    from `0`;
  * `Cx.speiser_line_id`: the same with canonical parameters, `2·Re ζ′/ζ(½ + it) = log π − Re ψ(¼ + it/2)`.

  Scope: an identity on the line only, at points where `ζ(½ + it)` is apart from `0` (a hypothesis). The sign of
  `Re ζ′/ζ(½ + it)` is not decided here (it needs a bound for `Re ψ`), and nothing is said off the line.
  Speiser's theorem itself is not proved.
-/
import TDLean.Constructive.CxXiLogd
import TDLean.Constructive.CxXidLine
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-- `p·x = 0` with `|p| ≥ 1/(m+1)` gives `x = 0`. -/
theorem R.eqv_zero_of_mul_apart {p x : R} {m : Nat} (hp : R.Le (R.ofQ (invSucc m)) (R.abs p))
    (h : R.Eqv (p * x) (R.ofQ 0)) : R.Eqv x (R.ofQ 0) := by
  have h1 : R.Le (R.abs x * R.ofQ (invSucc m)) (R.ofQ 0) :=
    R.le_trans (R.mul_le_mul_left' (R.abs_nonneg x) hp)
      (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv p x))
        (R.eqv_trans (R.abs_respects h) (R.abs_of_nonneg (R.le_refl _))))))
  refine R.eqv_zero_of_abs_le ?_
  generalize R.abs x = Z at h1 ⊢
  exact R.le_of_eqv_of_le (RE.eqv [Z] (e1 := .var 0)
    (e2 := .mul (.const (mq (m + 1))) (.mul (.var 0) (.const (invSucc m)))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; push_cast; iring)
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) h1) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (m + 1))) (.const 0)) (e2 := .const 0) fun v => by qringc)))

theorem R.sp_alg {L B C : R} (h : R.Eqv (-(R.ofQ 1 * L + -(R.ofQ 0 * R.ofQ 0)) + B + C) (R.ofQ 0)) :
    R.Eqv (B + C) L :=
  R.eqv_trans (RE.eqv [L, B, C] (e1 := .add (.var 1) (.var 2))
      (e2 := .add (.add (.add (.neg (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.const 0)))))
        (.var 1)) (.var 2)) (.var 0)) fun v => by qringc)
    (R.eqv_trans (R.add_respects h (R.eqv_refl _))
      (RE.eqv [L] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qringc))

theorem R.sp_alg2 {L B z y : R} (h : R.Eqv (B + (z * R.ofQ 2 + -(y * R.ofQ 0))) L) :
    R.Eqv (z * R.ofQ 2) (L + -B) :=
  R.eqv_trans (RE.eqv [B, z, y] (e1 := .mul (.var 1) (.const 2))
      (e2 := .add (.add (.var 0) (.add (.mul (.var 1) (.const 2)) (.neg (.mul (.var 2) (.const 0)))))
        (.neg (.var 0))) fun v => by qrh2)
    (R.add_respects h (R.eqv_refl _))

namespace Cx

/-! ## Algebra of real and imaginary parts -/

/-- `Im (P·X) = 0` with `P` real and apart from `0` gives `Im X = 0`. -/
theorem im_zero_of_mul {P X : Cx} {m : Nat} (hP : R.Eqv P.im (R.ofQ 0))
    (hre : R.Le (R.ofQ (invSucc m)) (R.abs P.re)) (h : R.Eqv (P * X).im (R.ofQ 0)) :
    R.Eqv X.im (R.ofQ 0) :=
  R.eqv_zero_of_mul_apart hre (R.eqv_trans (R.eqv_trans (RE.eqv [P.re, X.im, X.re]
      (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.const 0) (.var 2)))
      fun v => by qringc)
    (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm hP) (R.eqv_refl _)))) h)

/-- If `X` is real and `X·Y = 1`, then `Y` is real. -/
theorem im_zero_of_mul_one {X Y : Cx} (hX : R.Eqv X.im (R.ofQ 0)) (h : Eqv (X * Y) (ofR (R.ofQ 1))) :
    R.Eqv Y.im (R.ofQ 0) :=
  R.eqv_trans (RE.eqv [Y.im] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)
    (R.eqv_trans (R.mul_respects (R.eqv_symm h.1) (R.eqv_refl _))
    (R.eqv_trans (RE.eqv [X.re, X.im, Y.re, Y.im]
      (e1 := .mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 3))
      (e2 := .add (.mul (.var 2) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
        (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))) fun v => by qring)
    (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) h.2)
        (R.neg_respects (R.mul_respects hX (R.eqv_refl _))))
      (RE.eqv [Y.re, Y.im] (e1 := .add (.mul (.var 0) (.const 0))
        (.neg (.mul (.const 0) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))))
        (e2 := .const 0) fun v => by qringc))))

/-- `Re (A·Y) = 0` when `Re A = 0` and `Im Y = 0`. -/
theorem re_mul_zero {A Y : Cx} (hA : R.Eqv A.re (R.ofQ 0)) (hY : R.Eqv Y.im (R.ofQ 0)) :
    R.Eqv (A * Y).re (R.ofQ 0) :=
  R.eqv_trans (R.add_respects (R.mul_respects hA (R.eqv_refl _))
      (R.neg_respects (R.mul_respects (R.eqv_refl _) hY)))
    (RE.eqv [Y.re, A.im] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.var 1) (.const 0))))
      (e2 := .const 0) fun v => by qringc)

theorem norm_le_bd (z : Cx) : R.Le (norm z) (R.ofQ (mq (R.bound z.re + R.bound z.im))) :=
  R.le_trans (R.add_le_add (R.abs_le_bound z.re) (R.abs_le_bound z.im)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq (R.bound z.re))) (.const (mq (R.bound z.im))))
    (e2 := .const (mq (R.bound z.re + R.bound z.im))) fun v => by qringc))

/-! ## The polynomial factor on the line -/

/-- The factor `2w(w − ½)` at `w = ¼ + it/2`. -/
abbrev linP (t : R) : Cx := ofR (R.ofQ 2) * (wLine t * (wLine t + -hf))

/-- `Im 2w(w − ½) = 0` on the line. -/
theorem linP_im (t : R) : R.Eqv (linP t).im (R.ofQ 0) :=
  RE.eqv [t] (e1 := .add (.mul (.const 2)
      (.add (.mul (.const (invSucc 3)) (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.const 0))))
        (.mul (.mul (.const (invSucc 1)) (.var 0)) (.add (.const (invSucc 3)) (.neg (.const (invSucc 1)))))))
      (.mul (.const 0)
        (.add (.mul (.const (invSucc 3)) (.add (.const (invSucc 3)) (.neg (.const (invSucc 1)))))
          (.neg (.mul (.mul (.const (invSucc 1)) (.var 0))
            (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.const 0))))))))
    (e2 := .const 0) fun v => by qrh2

/-- `−Re 2w(w − ½) = 1/8 + t²/2` on the line. -/
theorem linP_re (t : R) : R.Eqv (-(linP t).re) (R.ofQ (invSucc 7) + R.ofQ (invSucc 1) * (t * t)) :=
  RE.eqv [t] (e1 := .neg (.add (.mul (.const 2)
        (.add (.mul (.const (invSucc 3)) (.add (.const (invSucc 3)) (.neg (.const (invSucc 1)))))
          (.neg (.mul (.mul (.const (invSucc 1)) (.var 0))
            (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.const 0)))))))
      (.neg (.mul (.const 0)
        (.add (.mul (.const (invSucc 3)) (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.const 0))))
          (.mul (.mul (.const (invSucc 1)) (.var 0))
            (.add (.const (invSucc 3)) (.neg (.const (invSucc 1))))))))))
    (e2 := .add (.const (invSucc 7)) (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 0)))) fun v => by qrh2

/-- `|Re 2w(w − ½)| ≥ 1/8` on the line. -/
theorem linP_low (t : R) : R.Le (R.ofQ (invSucc 7)) (R.abs (linP t).re) :=
  R.le_trans (R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 7))
      (e2 := .add (.const (invSucc 7)) (.const 0)) fun v => by qringc)
    (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_self_nonneg t))))
    (R.eqv_symm (linP_re t))) (R.neg_le_abs _)

/-! ## The domain on the line -/

/-- The line `Re w = ¼` lies in the domain `FD j S k` for `j, k ≥ 3`. -/
theorem wLine_FD {j k S : Nat} {t : R} (hj : 3 ≤ j) (hk : 3 ≤ k) (hS : Ball S (wLine t)) :
    FD j S k (wLine t) :=
  ⟨R.ofQ_le (invSucc_anti hj), hS, R.le_trans (R.ofQ_le (invSucc_anti hk))
    (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3))
      (e2 := .neg (.add (.const (invSucc 3)) (.neg (.const (invSucc 1))))) fun v => by qrh2))
      (R.neg_le_abs _)) (abs_re_le (wLine t + -hf)))⟩

/-- The canonical domain of the point `¼ + it/2`. -/
theorem line_FD (t : R) : FD 3 (R.bound t + 2) 3 (wLine t) :=
  wLine_FD (Nat.le_refl _) (Nat.le_refl _) (R.le_mq_up (wLine_ball (R.abs_le_bound t)) (Nat.le_succ _))

/-- The shifted points `¼ + i(t + 1/(M+1))/2` lie in the same domain. -/
theorem line_FD_sh (t : R) (M : Nat) : FD 3 (R.bound t + 2) 3 (wLine (t + R.ofQ (invSucc M))) :=
  wLine_FD (Nat.le_refl _) (Nat.le_refl _) (wLine_ball (T := R.bound t + 1)
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_le_bound t)
      (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.abs_of_nonneg (invSucc_nonneg M)) (invSucc_le_one M))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (R.bound t))) (.const 1))
        (e2 := .const (mq (R.bound t + 1))) fun v => by qringc)))))

/-! ## `Ξ_P` is real on the line, `Ξ_P′` is purely imaginary -/

/-- **`Ξ_P = π^{−w} Γ(w) ζ(2w)` is real on the critical line.** -/
theorem XiP_line_im {j S k : Nat} {t : R} (hw : FD j S k (wLine t)) :
    R.Eqv (XiP j S k (wLine t) hw).im (R.ofQ 0) :=
  im_zero_of_mul (P := linP t) (linP_im t) (linP_low t)
    (R.eqv_trans (R.eqv_symm (Xi_strip hw).2) (Xi_line t).2)

/-- **`Ξ_P′` is purely imaginary on the critical line.** -/
theorem XiPD_line_re {j S k : Nat} {t : R} (hw : FD j S k (wLine t)) {M0 : Nat}
    (hsh : ∀ M, M0 ≤ M → FD j S k (wLine (t + R.ofQ (invSucc M)))) :
    R.Eqv (XiPD j S k (wLine t) hw).re (R.ofQ 0) := by
  obtain ⟨ω, H⟩ := XiP_hasDeriv j S k
  refine R.eqv_zero_of_abs_le (R.le_of_le_add_small (c := 1) fun n => ?_)
  have E : Eqv (wLine t + ofR (R.ofQ (invSucc (ω n + M0))) * dirU)
      (wLine (t + R.ofQ (invSucc (ω n + M0)))) :=
    eqv_trans (add_respects (eqv_refl _) (mul_respects
      (show Eqv (ofR (R.ofQ (invSucc (ω n + M0)))) (ofR (t + R.ofQ (invSucc (ω n + M0)) + -t)) from
        ⟨RE.eqv [t] (e1 := .const (invSucc (ω n + M0)))
          (e2 := .add (.add (.var 0) (.const (invSucc (ω n + M0)))) (.neg (.var 0))) fun v => by qring,
         R.eqv_refl _⟩) (eqv_refl _))) (wLine_add t (t + R.ofQ (invSucc (ω n + M0))))
  have hM : FD j S k (wLine (t + R.ofQ (invSucc (ω n + M0)))) := hsh _ (Nat.le_add_left _ _)
  have hzh : FD j S k (wLine t + ofR (R.ofQ (invSucc (ω n + M0))) * dirU) := FD_respects (eqv_symm E) hM
  have hX : R.Eqv (XiP j S k _ hzh).im (R.ofQ 0) :=
    R.eqv_trans (XiP_resp j S k _ _ hzh hM E).2 (XiP_line_im hM)
  exact re_zero_step hX (XiP_line_im hw) (H n (wLine t) _ hw hzh
    (R.le_trans (norm_dir_step_le _) (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))))

/-! ## Speiser's identity on the line -/

/-- **Speiser's identity on the critical line**: `Re (−log π + ψ(w) + 2·ζ′/ζ(2w)) = 0` at `w = ¼ + it/2`,
wherever `ζ(½ + it)` is apart from `0`. -/
theorem speiser_line {j S k : Nat} {t : R} (hw : FD j S k (wLine t)) {M0 : Nat}
    (hsh : ∀ M, M0 ≤ M → FD j S k (wLine (t + R.ofQ (invSucc M))))
    (aE : Apart0 (exp (-(wLine t * ofR R.lpi))))
    (aG : Apart0 (Gam j S (wLine t) (FD_gd hw).1 (FD_gd hw).2))
    (aZ : Apart0 (zetaC j (S + S) (wLine t + wLine t) (FD_cdom hw).1.1 (FD_cdom hw).1.2
      ⟨k, (FD_cdom hw).2⟩)) :
    R.Eqv (-(ofR (R.ofQ 1) * ofR R.lpi) + GamD j S (wLine t) (FD_gd hw).1 (FD_gd hw).2 * inv _ aG +
        zetaCD j (S + S) k (wLine t + wLine t) (FD_cdom hw) * inv _ aZ * ofR (R.ofQ 2)).re (R.ofQ 0) :=
  R.eqv_trans (R.eqv_symm (XiPD_div hw aE aG aZ).1)
    (re_mul_zero (XiPD_line_re hw hsh) (im_zero_of_mul_one (XiP_line_im hw) (XiP_inv hw aE aG aZ)))

/-- **Speiser's identity on the line, solved for `ζ′/ζ`**: `2·Re ζ′/ζ(½ + it) = log π − Re ψ(¼ + it/2)`
wherever `ζ(½ + it)` is apart from `0`; canonical parameters, the apartness of `π^{−w}` and of `Γ(w)`
discharged. -/
theorem speiser_line_id (t : R)
    (aZ : Apart0 (zetaC 3 (R.bound t + 2 + (R.bound t + 2)) (wLine t + wLine t) (FD_cdom (line_FD t)).1.1
      (FD_cdom (line_FD t)).1.2 ⟨3, (FD_cdom (line_FD t)).2⟩)) :
    R.Eqv ((zetaCD 3 (R.bound t + 2 + (R.bound t + 2)) 3 (wLine t + wLine t) (FD_cdom (line_FD t)) *
        inv _ aZ).re * R.ofQ 2)
      (R.lpi + -(GamD 3 (R.bound t + 2) (wLine t) (FD_gd (line_FD t)).1 (FD_gd (line_FD t)).2 *
        inv _ (gaA (FD_gd (line_FD t)).1 (FD_gd (line_FD t)).2)).re) :=
  R.sp_alg2 (R.sp_alg (speiser_line (line_FD t) (M0 := 0) (fun M _ => line_FD_sh t M)
    (apart_exp (norm_le_bd _)) (gaA (FD_gd (line_FD t)).1 (FD_gd (line_FD t)).2) aZ))

end Cx

end TDLean.Constructive

