/-
  TDLean.Constructive.CxQShift -- **W1100: the continuous-shift Weil function `qSh u` and RH ⇒ `qSh u ≤ qSh 0`**
  (move 16, option B, step 1).

  * `Cx.qsCos u z = cos(u z)` (through `paE`, entire with data `Cx.qsCosE u`), even in `z`, `|cos(u z)| ≤ 2e^{B}` on
    `|Im z| ≤ 1` (`B = bound u`), `Re cos(u t) ≤ 1` and `cos(0·t) = 1` for real `t`.
  * `Cx.AdmW.cosMul u A`: the admissible weight `cos(u z)·A.H(z)` (any real `u`).
  * **`Cx.qAdm u = AdmW.cosMul u S0.adm`**: the weight `cos(u z)·ĝ(z)`, `ĝ = |f̂|²` the hat weight (`S0`,
    `spH S0.L = tfH`, W931). Its Weil functional is that of `(g(· − u) + g(· + u))/2`, `g` the cubic B-spline.
  * **`Cx.qSh u := Re gWArith (qAdm u)`**: π·q(u) in the units of `WArith` (the arithmetic side of the explicit formula,
    `Cx.gweil_explicit`).
  * `Cx.qsD u = lin2 1 (−1) (qAdm 0) (qAdm u)`: the weight `(1 − cos(u z))·ĝ(z) ≥ 0` on the real line, half the weight
    of the odd pair `h(x − u/2) − h(x + u/2)` (`Cx.qsD_linePos`).
  * **`Cx.rh_qshift_le : RiemannHypothesis → ∀ u : R, qSh u ≤ qSh 0`** (every real `u`; route M, `Cx.grh_weil_nonneg`).

  This assumes RH; nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGWRH
import TDLean.Constructive.CxSpecHatDiv

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `cos(u z)` -/

/-- `cos(u z) = ½(e^{iuz} + e^{−iuz})`. -/
abbrev qsCos (u : R) (z : Cx) : Cx := ofR (R.ofQ (invSucc 1)) * (paE (cIm u) z + paE (-cIm u) z)

/-- `cos(u z)` is entire (with its derivative read off the data). -/
def qsCosE (u : R) : (F' : Cx → Cx) ×' Ent (qsCos u) F' :=
  ⟨_, Ent.mul (Ent.cst (ofR (R.ofQ (invSucc 1))) (spq_bd (invSucc 1)))
    (Ent.add (paEEnt (cIm u) (norm_le_cxM _)) (paEEnt (-cIm u) (norm_le_cxM _)))⟩

theorem qs_paE_neg (c z : Cx) : Eqv (paE c (-z)) (paE (-c) z) :=
  expS_respects (CE.eqv [c, z] (e1 := .add (.mul (.var 0) (.neg (.var 1))) (.const 0))
    (e2 := .add (.mul (.neg (.var 0)) (.var 1)) (.const 0)) (fun v => by cering) (fun v => by cering))

theorem qs_paE_nn (c z : Cx) : Eqv (paE (-c) (-z)) (paE c z) :=
  expS_respects (CE.eqv [c, z] (e1 := .add (.mul (.neg (.var 0)) (.neg (.var 1))) (.const 0))
    (e2 := .add (.mul (.var 0) (.var 1)) (.const 0)) (fun v => by cering) (fun v => by cering))

theorem qsCos_even (u : R) (z : Cx) : Eqv (qsCos u (-z)) (qsCos u z) :=
  mul_respects (eqv_refl _) (eqv_trans (add_respects (qs_paE_neg _ _) (qs_paE_nn _ _)) (add_comm' _ _))

theorem qs_re_pos (u : R) (z : Cx) : R.Eqv (cIm u * z).re (-(u * z.im)) :=
  RE.eqv [u, z.re, z.im]
    (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (.var 1))
      (.neg (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (.var 2))))
    (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qrc

theorem qs_re_neg (u : R) (z : Cx) : R.Eqv (-cIm u * z).re (u * z.im) :=
  RE.eqv [u, z.re, z.im]
    (e1 := .add (.mul (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) (.var 1))
      (.neg (.mul (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))) (.var 2))))
    (e2 := .mul (.var 0) (.var 2)) fun v => by qrc

theorem qs_uy_le (u : R) {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq 1))) :
    R.Le (R.abs (u * y)) (R.ofQ (mq (R.bound u))) :=
  R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) hy)
    (R.le_trans (R.le_of_eqv (RE.eqv [R.abs u] (e1 := .mul (.var 0) (.const (mq 1))) (e2 := .var 0)
      fun v => by qrc)) (R.abs_le_bound u)))

theorem qs_exp_bd {w : Cx} {B : Nat} (h : R.Le w.re (R.ofQ (mq B))) :
    R.Le (norm (exp w)) (R.ofQ (mq (2 * spEB B))) :=
  R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg 2) (sp_exp_le h))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq (spEB B))))
      (e2 := .const (mq (2 * spEB B))) fun v => by qr2)))

/-- The strip bound of `cos(u z)`. -/
abbrev qsCB (u : R) : Nat := 1 * (2 * spEB (R.bound u) + 2 * spEB (R.bound u))

/-- **`‖cos(u z)‖ ≤ 4e^{B}`** for `|Im z| ≤ 1`. -/
theorem qsCos_bd (u : R) {z : Cx} (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) :
    R.Le (norm (qsCos u z)) (R.ofQ (mq (qsCB u))) := by
  have hb := qs_uy_le u hy
  have h1 : R.Le (cIm u * z).re (R.ofQ (mq (R.bound u))) :=
    R.le_trans (R.le_of_eqv (qs_re_pos u z)) (R.le_trans (R.neg_le_abs _) hb)
  have h2 : R.Le (-cIm u * z).re (R.ofQ (mq (R.bound u))) :=
    R.le_trans (R.le_of_eqv (qs_re_neg u z)) (R.le_trans (R.le_abs_self' _) hb)
  have e1 : R.Le (norm (paE (cIm u) z)) (R.ofQ (mq (2 * spEB (R.bound u)))) :=
    R.le_of_eqv_of_le (R.eqv_symm (norm_respects (paE_eqv _ _))) (qs_exp_bd h1)
  have e2 : R.Le (norm (paE (-cIm u) z)) (R.ofQ (mq (2 * spEB (R.bound u)))) :=
    R.le_of_eqv_of_le (R.eqv_symm (norm_respects (paE_eqv _ _))) (qs_exp_bd h2)
  exact bd_mul (spq_bd (invSucc 1)) (bd_add e1 e2)

/-! ## `cos(u z)·A.H(z)` is admissible -/

theorem cm_bd {c v : Cx} {Y : R} (hY : R.Le (R.ofQ 0) Y) {Bc CA : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc)))
    (hv : R.Le (norm v * Y) (R.ofQ (mq CA))) : R.Le (norm (c * v) * Y) (R.ofQ (mq (Bc * CA))) := by
  refine R.le_trans (R.mul_le_mul_nonneg (norm_mul_le_of hc) hY) ?_
  have hb : R.Le (R.ofQ 0) (R.ofQ (mq Bc)) := R.ofQ_le (ofInt_nonneg _)
  generalize norm v = V at hv
  refine R.le_trans (R.le_of_eqv (RE.eqv [V, Y, R.ofQ (mq Bc)] (e1 := .mul (.mul (.var 2) (.var 0)) (.var 1))
    (e2 := .mul (.var 2) (.mul (.var 0) (.var 1))) fun v => by qrc)) (R.le_trans (R.mul_le_mul_left' hb hv)
      (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq Bc)) (.const (mq CA))) (e2 := .const (mq (Bc * CA))) fun v => by qr2

/-- **The admissible weight `cos(u z)·A.H(z)`.** -/
def AdmW.cosMul (u : R) (A : AdmW) : AdmW where
  H z := qsCos u z * A.H z
  H' z := (qsCosE u).1 z * A.H z + qsCos u z * A.H' z
  ent := (qsCosE u).2.mul A.ent
  even z := mul_respects (qsCos_even u z) (A.even z)
  CH := qsCB u * A.CH
  dec z hz := cm_bd (lin2_Y z) (qsCos_bd u hz) (A.dec z hz)

/-- **The shifted hat weight `cos(u z)·ĝ(z)`** (`ĝ = |f̂|²`, the spectral weight `S0`). -/
abbrev qAdm (u : R) : AdmW := AdmW.cosMul u S0.adm

/-- **`qSh u`: the arithmetic side of the explicit formula at `cos(u z)·ĝ(z)`** (π·q(u) in Lean units). -/
abbrev qSh (u : R) : R := (gWArith (qAdm u)).re

/-! ## `cos(u t)` on the real line -/

theorem qs_line_re (u t : R) : R.Eqv (cIm u * ofR t).re (R.ofQ 0) :=
  RE.eqv [u, t] (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (.var 1))
      (.neg (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (.const 0))))
    (e2 := .const 0) fun v => by qrc

theorem qs_line_re' (u t : R) : R.Eqv (-cIm u * ofR t).re (R.ofQ 0) :=
  RE.eqv [u, t] (e1 := .add (.mul (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) (.var 1))
      (.neg (.mul (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))) (.const 0))))
    (e2 := .const 0) fun v => by qrc

/-- `Re e^{w} ≤ 1` when `Re w = 0`. -/
theorem qs_exp_re_le {w : Cx} (h : R.Eqv w.re (R.ofQ 0)) : R.Le (exp w).re (R.ofQ 1) := by
  show R.Le (R.exp w.re * R.cos w.im) _
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_trans (R.exp_respects h) R.exp_zero) (R.eqv_refl _))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.cos w.im] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc)) ?_
  exact R.le_trans (R.le_abs_self' _) (R.abs_cos_le_one _)

/-- `Re e^{w} = 1` when `w = 0`. -/
theorem qs_exp_re_one {w : Cx} (h : R.Eqv w.re (R.ofQ 0)) (h' : R.Eqv w.im (R.ofQ 0)) : R.Eqv (exp w).re (R.ofQ 1) := by
  show R.Eqv (R.exp w.re * R.cos w.im) _
  refine R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_respects h) R.exp_zero) (R.eqv_trans (R.cos_respects h') R.cos_zero)) ?_
  exact RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by simp only [RE.ev]; decide

theorem qs_half_re (X : Cx) : R.Eqv (ofR (R.ofQ (invSucc 1)) * X).re (R.ofQ (invSucc 1) * X.re) :=
  RE.eqv [X.re, X.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrc

/-- **`Re cos(u t) ≤ 1`** for real `t`. -/
theorem qsCos_line_le (u t : R) : R.Le (qsCos u (ofR t)).re (R.ofQ 1) := by
  have h1 := R.le_of_eqv_of_le (eqv_symm (paE_eqv (cIm u) (ofR t))).1 (qs_exp_re_le (qs_line_re u t))
  have h2 := R.le_of_eqv_of_le (eqv_symm (paE_eqv (-cIm u) (ofR t))).1 (qs_exp_re_le (qs_line_re' u t))
  refine R.le_trans (R.le_of_eqv (qs_half_re _)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.add_le_add h1 h2)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.add (.const 1) (.const 1))) (e2 := .const 1) fun v => by
    simp only [RE.ev]; decide

theorem qs_line_im0 (t : R) : R.Eqv (cIm (R.ofQ 0) * ofR t).im (R.ofQ 0) :=
  RE.eqv [t] (e1 := .add (.mul (.add (.mul (.const 0) (.const 0)) (.neg (.mul (.const 1) (.const 0)))) (.const 0))
      (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const 0))) (.var 0)))
    (e2 := .const 0) fun v => by qrc

theorem qs_line_im0' (t : R) : R.Eqv (-cIm (R.ofQ 0) * ofR t).im (R.ofQ 0) :=
  RE.eqv [t] (e1 := .add (.mul (.neg (.add (.mul (.const 0) (.const 0)) (.neg (.mul (.const 1) (.const 0))))) (.const 0))
      (.mul (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const 0)))) (.var 0)))
    (e2 := .const 0) fun v => by qrc

/-- **`cos(0·t) = 1`** for real `t`. -/
theorem qsCos_line_zero (t : R) : R.Eqv (qsCos (R.ofQ 0) (ofR t)).re (R.ofQ 1) := by
  have h1 := R.eqv_trans (eqv_symm (paE_eqv (cIm (R.ofQ 0)) (ofR t))).1
    (qs_exp_re_one (qs_line_re _ t) (qs_line_im0 t))
  have h2 := R.eqv_trans (eqv_symm (paE_eqv (-cIm (R.ofQ 0)) (ofR t))).1
    (qs_exp_re_one (qs_line_re' _ t) (qs_line_im0' t))
  refine R.eqv_trans (qs_half_re _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects h1 h2)) ?_)
  exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.add (.const 1) (.const 1))) (e2 := .const 1) fun v => by
    simp only [RE.ev]; decide

/-! ## The difference weight and positivity on the line -/

/-- **`(1 − cos(u z))·ĝ(z)`**: `qAdm 0 − qAdm u` as an admissible weight (half the weight of the odd pair). -/
abbrev qsD (u : R) : AdmW := AdmW.lin2 (ofR (R.ofQ 1)) (ofR (R.ofQ (-1))) (qAdm (R.ofQ 0)) (qAdm u)

theorem qsD_re_alg (a b h : Cx) :
    R.Eqv (ofR (R.ofQ 1) * (a * h) + ofR (R.ofQ (-1)) * (b * h)).re
      ((a.re + -b.re) * h.re + (b.im + -a.im) * h.im) :=
  RE.eqv [a.re, a.im, b.re, b.im, h.re, h.im]
    (e1 := .add (.add (.mul (.const 1) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
      (.add (.mul (.const (-1)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.mul (.add (.var 3) (.neg (.var 1))) (.var 5)))
    fun v => by qrc

/-- **The difference weight is nonnegative on the real line**: `(1 − cos(u t))·ĝ(t) ≥ 0`. -/
theorem qsD_linePos (u : R) : GLinePos (qsD u) := fun t => by
  have hH : Eqv (spH S0.L (ofR t)) (tfH (ofR t)) := spH_S0_eq _
  have hreal : IsReal (ofR t) := R.eqv_refl _
  have hre : R.Le (R.ofQ 0) (spH S0.L (ofR t)).re := R.le_of_le_of_eqv (tfH_nonneg hreal) (R.eqv_symm hH.1)
  have him : R.Eqv (spH S0.L (ofR t)).im (R.ofQ 0) := R.eqv_trans hH.2 (tfH_real hreal)
  have hc : R.Le (R.ofQ 0) ((qsCos (R.ofQ 0) (ofR t)).re + -(qsCos u (ofR t)).re) := by
    refine R.le_trans ?_ (R.add_le_add (R.le_of_eqv (R.eqv_symm (qsCos_line_zero t))) (R.neg_le_neg (qsCos_line_le u t)))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 1) (.neg (.const 1))) fun v => by
      simp only [RE.ev]; decide)
  show R.Le (R.ofQ 0) (ofR (R.ofQ 1) * (qsCos (R.ofQ 0) (ofR t) * spH S0.L (ofR t)) +
    ofR (R.ofQ (-1)) * (qsCos u (ofR t) * spH S0.L (ofR t))).re
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (qsD_re_alg _ _ _)))
  have h2 : R.Eqv (((qsCos u (ofR t)).im + -(qsCos (R.ofQ 0) (ofR t)).im) * (spH S0.L (ofR t)).im) (R.ofQ 0) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) him) (RE.eqv [(qsCos u (ofR t)).im + -(qsCos (R.ofQ 0) (ofR t)).im]
      (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qrc)
  refine R.le_trans ?_ (R.add_le_add (R.mul_nonneg hc hre) (R.le_of_eqv (R.eqv_symm h2)))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
    simp only [RE.ev]; decide)

/-! ## RH ⇒ `qSh u ≤ qSh 0` -/

theorem qs_lin_re (X Y : Cx) : R.Eqv (ofR (R.ofQ 1) * X + ofR (R.ofQ (-1)) * Y).re (X.re + -Y.re) :=
  RE.eqv [X.re, X.im, Y.re, Y.im]
    (e1 := .add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (.add (.mul (.const (-1)) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))
    (e2 := .add (.var 0) (.neg (.var 2))) fun v => by qrc

/-- `Re gWArith (qsD u) = qSh 0 − qSh u`. -/
theorem qsD_val (u : R) : R.Eqv (gWArith (qsD u)).re (qSh (R.ofQ 0) + -qSh u) :=
  R.eqv_trans (gWArith_lin _ _ _ _).1 (qs_lin_re _ _)

/-- **Under RH, `qSh u ≤ qSh 0` for every real `u`** (the direct half of `rh_iff_qshift`; RH is assumed, not proved). -/
theorem rh_qshift_le (hRH : RiemannHypothesis) (u : R) : R.Le (qSh u) (qSh (R.ofQ 0)) := by
  have h := R.le_trans (grh_weil_nonneg (qsD u) (qsD_linePos u) hRH) (R.le_of_eqv (qsD_val u))
  refine R.le_trans (R.le_of_eqv (RE.eqv [qSh u] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv ?_))
  exact RE.eqv [qSh u, qSh (R.ofQ 0)] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1)
    fun v => by qrc

end Cx

end TDLean.Constructive
