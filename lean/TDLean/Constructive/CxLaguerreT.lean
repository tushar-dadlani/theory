/-
  TDLean.Constructive.CxLaguerreT -- **`Ξ″` on the critical line, and under RH the Laguerre inequality
  `Ξ′² − ΞΞ″ ≥ Ξ²/192` in the real variable** (a consequence of RH; RH stays open).

  `Ξ(t) = Re ξ(1/4 + it/2)` (`Cx.RXi`) and `Ξ′(t) = −½·Im ξ′(1/4 + it/2)` (`Cx.RXd`, W767) are already on the line. Here:

  * **`Cx.RXdd`**: `Ξ″(t) = −¼·Re ξ″(1/4 + it/2)`. **`Cx.RXd_deriv`**, **`Cx.RXd_der`** (no hypothesis): `Ξ″` is the
    derivative of `Ξ′` on `[−T, T]`, with the modulus `Cx.xddω T` (from `Cx.xidEnt`), in the same two forms as
    `Cx.RXi_deriv` and `Cx.RXi_der` for `Ξ`.
  * **`Cx.rh_laguerre_t`** (under RH): for every real `t`, `Ξ(t)²/192 ≤ Ξ′(t)² − Ξ(t)·Ξ″(t)`. This is `Cx.rh_laguerre`
    (W801) at `w = 1/4 + it/2`, read with `Im ξ(w) = 0` and `Re ξ′(w) = 0` on the line (`Cx.Xi_line`,
    `Cx.Xid_line_re`). Without the constant it is the classical Laguerre inequality for the Laguerre–Pólya class,
    to which `Ξ` belongs under RH. Not progress on RH: the hypothesis RH is used.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLaguerre
import TDLean.Constructive.CxXiRolle
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `Ξ″` on the line -/

/-- **The second derivative of `Ξ`**: `Ξ″(t) = −¼ · Re ξ″(¼ + it/2)`. -/
def RXdd (t : R) : R := -(R.ofQ (invSucc 3) * (Xidd (wLine t)).re)

theorem RXdd_respects {t t' : R} (h : R.Eqv t t') : R.Eqv (RXdd t) (RXdd t') :=
  R.neg_respects (R.mul_respects (R.eqv_refl _)
    (Xidd_respects (show Eqv (wLine t) (wLine t') from ⟨R.eqv_refl _, R.mul_respects (R.eqv_refl _) h⟩)).1)

theorem im_lin_le {A B G h : Cx} {e : R} (H : R.Le (norm (A + -B + -(G * h))) e) :
    R.Le (R.abs (A.im + -B.im + -(G * h).im)) e := R.le_trans (abs_im_le (A + -B + -(G * h))) H

/-- The modulus of differentiability of `Ξ′` on `[−T, T]`. -/
abbrev xddω (T : Nat) : Nat → Nat := xidEnt.ω (T + 1)

/-- **`Ξ′` is differentiable on `[−T, T]` with derivative `Ξ″`**:
`|Ξ′(y) − Ξ′(x) − Ξ″(x)(y − x)| ≤ |y − x|/(k+1)` for `|y − x| ≤ 1/(xddω T k + 1)`. -/
theorem RXd_deriv {T : Nat} (k : Nat) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq T)))
    (hy : R.Le (R.abs y) (R.ofQ (mq T))) (h : R.Le (R.abs (y + -x)) (R.ofQ (invSucc (xddω T k)))) :
    R.Le (R.abs (RXd y + -RXd x + -(RXdd x * (y + -x)))) (R.ofQ (invSucc k) * R.abs (y + -x)) := by
  have E := wLine_add x y
  have hb : Ball (T + 1) (wLine x + ofR (y + -x) * dirU) := Ball_respects (T + 1) (eqv_symm E) (wLine_ball hy)
  have hn : R.Le (norm (ofR (y + -x) * dirU)) (R.abs (y + -x)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.eqv_refl _) norm_dirU)))
      (half_mul_abs_le _)
  have hD := xidEnt.der (T + 1) k (wLine x) (ofR (y + -x) * dirU) (wLine_ball hx) hb (R.le_trans hn h)
  have h1 : R.Le (R.abs ((Xid (wLine x + ofR (y + -x) * dirU)).im + -(Xid (wLine x)).im
      + -(Xidd (wLine x) * (ofR (y + -x) * dirU)).im)) (R.ofQ (invSucc k) * norm (ofR (y + -x) * dirU)) :=
    im_lin_le hD
  -- `Ξ′ = −½ Im ξ′`: the remainder of `Ξ′` is `−½` times the remainder of `Im ξ′`
  have e1 : R.Eqv (Xid (wLine y)).im (Xid (wLine x + ofR (y + -x) * dirU)).im := R.eqv_symm (Xid_respects E).2
  have e2 := im_mul_dir (Xidd (wLine x)) (y + -x)
  have e3 : R.Eqv (RXd y + -RXd x + -(RXdd x * (y + -x)))
      (-(R.ofQ (invSucc 1) * ((Xid (wLine x + ofR (y + -x) * dirU)).im + -(Xid (wLine x)).im
        + -(Xidd (wLine x) * (ofR (y + -x) * dirU)).im))) := by
    refine R.eqv_trans ?_ (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.add_respects e1 (R.eqv_refl _))
      (R.neg_respects (R.eqv_symm e2)))))
    unfold RXd RXdd
    generalize (Xid (wLine y)).im = a; generalize (Xid (wLine x)).im = b
    generalize (Xidd (wLine x)).re = c; generalize y + -x = d
    exact RE.eqv [a, b, c, d]
      (e1 := .add (.add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.neg (.neg (.mul (.const (invSucc 1)) (.var 1)))))
        (.neg (.mul (.neg (.mul (.const (invSucc 3)) (.var 2))) (.var 3))))
      (e2 := .neg (.mul (.const (invSucc 1)) (.add (.add (.var 0) (.neg (.var 1)))
        (.neg (.mul (.mul (.const (invSucc 1)) (.var 2)) (.var 3)))))) fun v => by qrh2
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects e3) (R.abs_neg_eqv _)))
    (R.le_trans (abs_half_le _) (R.le_trans h1 (R.mul_le_mul_ofQ (invSucc_nonneg k) hn)))

theorem RXd_der (T : Nat) : RolleQ.Der RXd RXdd T (xddω T) := fun k x h h1 h2 h3 h4 => by
  have e : R.Eqv (R.ofQ (x + h) + -R.ofQ x) (R.ofQ h) :=
    RE.eqv [] (e1 := .add (.const (x + h)) (.neg (.const x))) (e2 := .const h) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have ea : R.Eqv (R.abs (R.ofQ (x + h) + -R.ofQ x)) (R.ofQ h) :=
    R.eqv_trans (R.abs_respects e) (R.abs_of_nonneg (R.ofQ_le h3))
  have D := RXd_deriv (T := T) k (R.abs_ofQ_le h1) (R.abs_ofQ_le h2) (R.le_of_eqv_of_le ea (R.ofQ_le h4))
  have e2 : R.Eqv (R.abs (RXd (R.ofQ (x + h)) + -RXd (R.ofQ x) + -(RXdd (R.ofQ x) * R.ofQ h)))
      (R.abs (RXd (R.ofQ (x + h)) + -RXd (R.ofQ x) + -(RXdd (R.ofQ x) * (R.ofQ (x + h) + -R.ofQ x)))) :=
    R.abs_respects (R.add_respects (R.eqv_refl _)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm e))))
  have e3 : R.Eqv (R.ofQ (invSucc k) * R.abs (R.ofQ (x + h) + -R.ofQ x)) (R.ofQ (invSucc k * h)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) ea) (RE.eqv [] (e1 := .mul (.const (invSucc k)) (.const h))
      (e2 := .const (invSucc k * h)) fun v => Q.eqv_refl _)
  exact R.le_of_eqv_of_le e2 (R.le_trans D (R.le_of_eqv e3))

/-! ## Under RH: the Laguerre inequality in the real variable -/

/-- **Under RH, for every real `t`: `Ξ(t)²/192 ≤ Ξ′(t)² − Ξ(t)·Ξ″(t)`.** A consequence of RH. -/
theorem rh_laguerre_t (hRH : RiemannHypothesis) (t : R) :
    R.Le (R.ofQ (invSucc 191) * (RXi t * RXi t)) (RXd t * RXd t + -(RXi t * RXdd t)) := by
  have L := R.mul_le_mul_ofQ (invSucc_nonneg 3) (rh_laguerre hRH (R.ofQ (invSucc 1) * t))
  have hb : R.Eqv (Xi (wLine t)).im (R.ofQ 0) := (Xi_line t).2
  have hc : R.Eqv (Xid (wLine t)).re (R.ofQ 0) := Xid_line_re t
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv L ?_)
  · change R.Eqv _ (R.ofQ (invSucc 3) * (R.ofQ (invSucc 47) *
      ((Xi (wLine t)).re * (Xi (wLine t)).re + (Xi (wLine t)).im * (Xi (wLine t)).im)))
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm hb) (R.eqv_symm hb)))))
    unfold RXi
    generalize (Xi (wLine t)).re = a
    exact RE.eqv [a] (e1 := .mul (.const (invSucc 191)) (.mul (.var 0) (.var 0)))
      (e2 := .mul (.const (invSucc 3)) (.mul (.const (invSucc 47))
        (.add (.mul (.var 0) (.var 0)) (.mul (.const 0) (.const 0))))) fun v => by qrh2
  · change R.Eqv (R.ofQ (invSucc 3) * (((Xidd (wLine t)).re * (Xi (wLine t)).re +
      -((Xidd (wLine t)).im * -(Xi (wLine t)).im)) +
      ((Xid (wLine t)).re * (Xid (wLine t)).re + (Xid (wLine t)).im * (Xid (wLine t)).im))) _
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects
      (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.neg_respects hb))))
      (R.add_respects (R.mul_respects hc hc) (R.eqv_refl _)))) ?_
    unfold RXi RXd RXdd
    generalize (Xi (wLine t)).re = a; generalize (Xid (wLine t)).im = d
    generalize (Xidd (wLine t)).re = e; generalize (Xidd (wLine t)).im = f
    exact RE.eqv [a, d, e, f]
      (e1 := .mul (.const (invSucc 3)) (.add (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.neg (.const 0)))))
        (.add (.mul (.const 0) (.const 0)) (.mul (.var 1) (.var 1)))))
      (e2 := .add (.mul (.neg (.mul (.const (invSucc 1)) (.var 1))) (.neg (.mul (.const (invSucc 1)) (.var 1))))
        (.neg (.mul (.var 0) (.neg (.mul (.const (invSucc 3)) (.var 2)))))) fun v => by qrh2

end Cx

end TDLean.Constructive
