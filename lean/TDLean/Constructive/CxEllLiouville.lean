/-
  TDLean.Constructive.CxEllLiouville -- **the elliptic Liouville lemma (U₀)** (route C, C3-4):
  an entire function periodic under `L = ℤ + ℤi` is constant.

  Let `f` be entire (`Cx.Ent f f'`) with `f(z + 1) = f(z)` and `f(z + i) = f(z)`.
  * `Cx.el_core` (`CxEllCore`): `f(iy) = f(0)` for rational `y`, by Fourier–Liouville
    (Cauchy on rectangles + Fejér uniqueness).
  * Affine changes of variable keep `f` entire (`Cx.Ent.affine`). The translate `z ↦ f(z + a)`
    and the rotation `z ↦ f(−iz)` are again `L`-periodic, so `f(a + ib) = f(a) = f(0)` for
    rational `a, b` (`Cx.el_rat`).
  * Every `z` is a limit of rational points and `f` is uniformly continuous on disks, so
    **`f(z) = f(0)` for every `z`** (`Cx.ell_liouville`); two values agree
    (`Cx.ell_liouville2`), and an odd such `f` vanishes (`Cx.ell_liouville_odd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllCore
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem el_norm_one : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le q_abs1)

theorem el_norm_negI : R.Le (norm (-cI)) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_neg _) (R.le_trans norm_cI_le
    (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))

section
variable {f f' : Cx → Cx} (E : Ent f f')
  (h1 : ∀ z, Eqv (f (z + ofR (R.ofQ 1))) (f z)) (hi : ∀ z, Eqv (f (z + cI)) (f z))

/-- The translate `z ↦ f(z + a)`. -/
def elG1 (a : Q) := E.affine (ofR (R.ofQ 1)) (ofR (R.ofQ a)) el_norm_one (norm_le_cxM _)

/-- The rotation `z ↦ f(−iz)`. -/
def elG2 := E.affine (-cI) (ofR (R.ofQ 0)) el_norm_negI zero_le_mq0

include E h1 in
theorem el_g1_1 (a : Q) (z : Cx) :
    Eqv (f (ofR (R.ofQ 1) * (z + ofR (R.ofQ 1)) + ofR (R.ofQ a)))
      (f (ofR (R.ofQ 1) * z + ofR (R.ofQ a))) :=
  eqv_trans (E.eF (CE.eqv [z, ofR (R.ofQ a)]
    (e1 := .add (.mul (.const 1) (.add (.var 0) (.const 1))) (.var 1))
    (e2 := .add (.add (.mul (.const 1) (.var 0)) (.var 1)) (.const 1))
    (fun v => by cering) (fun v => by cering))) (h1 _)

include E hi in
theorem el_g1_i (a : Q) (z : Cx) :
    Eqv (f (ofR (R.ofQ 1) * (z + cI) + ofR (R.ofQ a))) (f (ofR (R.ofQ 1) * z + ofR (R.ofQ a))) :=
  eqv_trans (E.eF (CE.eqv [z, ofR (R.ofQ a)]
    (e1 := .add (.mul (.const 1) (.add (.var 0) .ci)) (.var 1))
    (e2 := .add (.add (.mul (.const 1) (.var 0)) (.var 1)) .ci)
    (fun v => by cering) (fun v => by cering))) (hi _)

include E hi in
theorem el_g2_1 (z : Cx) :
    Eqv (f (-cI * (z + ofR (R.ofQ 1)) + ofR (R.ofQ 0))) (f (-cI * z + ofR (R.ofQ 0))) := by
  generalize hw : -cI * z + ofR (R.ofQ 0) = w
  have e1 : Eqv (-cI * (z + ofR (R.ofQ 1)) + ofR (R.ofQ 0)) (w + -cI) := by
    rw [← hw]
    exact CE.eqv [z] (e1 := .add (.mul (.neg .ci) (.add (.var 0) (.const 1))) (.const 0))
      (e2 := .add (.add (.mul (.neg .ci) (.var 0)) (.const 0)) (.neg .ci))
      (fun v => by cering) (fun v => by cering)
  have e2 : Eqv w (w + -cI + cI) :=
    CE.eqv [w] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg .ci)) .ci)
      (fun v => by cering) (fun v => by cering)
  exact eqv_trans (E.eF e1) (eqv_symm (eqv_trans (E.eF e2) (hi _)))

include E h1 in
theorem el_g2_i (z : Cx) :
    Eqv (f (-cI * (z + cI) + ofR (R.ofQ 0))) (f (-cI * z + ofR (R.ofQ 0))) :=
  eqv_trans (E.eF (CE.eqv [z] (e1 := .add (.mul (.neg .ci) (.add (.var 0) .ci)) (.const 0))
    (e2 := .add (.add (.mul (.neg .ci) (.var 0)) (.const 0)) (.const 1))
    (fun v => by cering) (fun v => by cering))) (h1 _)

include E h1 hi in
/-- **`f(a + ib) = f(0)`** for rational `a, b`. -/
theorem el_rat (a b : Q) : Eqv (f ⟨R.ofQ a, R.ofQ b⟩) (f (elP 0)) := by
  have c1 := el_core (elG1 E a) (el_g1_1 E h1 a) (el_g1_i E hi a) b
  have c2 := el_core (elG2 E) (el_g2_1 E hi) (el_g2_i E h1) a
  have p1 : Eqv (⟨R.ofQ a, R.ofQ b⟩ : Cx) (ofR (R.ofQ 1) * elP b + ofR (R.ofQ a)) :=
    ⟨RE.eqv [] (e1 := .const a) (e2 := .add (.add (.mul (.const 1) (.const 0))
      (.neg (.mul (.const 0) (.const b)))) (.const a)) fun v => by qr2,
     RE.eqv [] (e1 := .const b) (e2 := .add (.add (.mul (.const 1) (.const b))
      (.mul (.const 0) (.const 0))) (.const 0)) fun v => by qr2⟩
  have p2 : Eqv (ofR (R.ofQ 1) * elP 0 + ofR (R.ofQ a)) (-cI * elP a + ofR (R.ofQ 0)) :=
    ⟨RE.eqv [] (e1 := .add (.add (.mul (.const 1) (.const 0))
      (.neg (.mul (.const 0) (.const 0)))) (.const a))
      (e2 := .add (.add (.mul (.neg (.const 0)) (.const 0))
        (.neg (.mul (.neg (.const 1)) (.const a)))) (.const 0)) fun v => by qr2,
     RE.eqv [] (e1 := .add (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 0)))
      (.const 0))
      (e2 := .add (.add (.mul (.neg (.const 0)) (.const a)) (.mul (.neg (.const 1)) (.const 0)))
        (.const 0)) fun v => by qr2⟩
  have p3 : Eqv (-cI * elP 0 + ofR (R.ofQ 0)) (elP 0) :=
    ⟨RE.eqv [] (e1 := .add (.add (.mul (.neg (.const 0)) (.const 0))
        (.neg (.mul (.neg (.const 1)) (.const 0)))) (.const 0)) (e2 := .const 0) fun v => by qr2,
     RE.eqv [] (e1 := .add (.add (.mul (.neg (.const 0)) (.const 0))
        (.mul (.neg (.const 1)) (.const 0))) (.const 0)) (e2 := .const 0) fun v => by qr2⟩
  exact eqv_trans (E.eF p1) (eqv_trans c1 (eqv_trans (E.eF p2) (eqv_trans c2 (E.eF p3))))

include E h1 hi in
/-- **The elliptic Liouville lemma (U₀)**: an entire function with `f(z + 1) = f(z)` and
  `f(z + i) = f(z)` is constant, `f(z) = f(0)` for every `z`. -/
theorem ell_liouville (z : Cx) : Eqv (f z) (f (ofR (R.ofQ 0))) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 1) fun k => ?_)
  generalize hS : cxM z + 1 = S
  generalize hn : E.ωu S k = n
  have hzp : R.Le (norm (z + -(⟨R.ofQ (z.re.seq (2 * n + 1)), R.ofQ (z.im.seq (2 * n + 1))⟩ : Cx)))
      (R.ofQ (invSucc n)) :=
    R.le_trans (R.add_le_add (R.abs_sub_reading _ _) (R.abs_sub_reading _ _))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double n))))
  generalize z.re.seq (2 * n + 1) = qa at hzp
  generalize z.im.seq (2 * n + 1) = qb at hzp
  have r := el_rat E h1 hi qa qb
  generalize (⟨R.ofQ qa, R.ofQ qb⟩ : Cx) = p at hzp r
  have hz : Ball S z := R.le_trans (norm_le_cxM z) (R.ofQ_le (mqw_mono (by omega)))
  have hp : Ball S p := by
    have e : Eqv p (z + -(z + -p)) :=
      CE.eqv [z, p] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
        (fun v => by cering) (fun v => by cering)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans
      (R.add_le_add (norm_le_cxM z) (R.le_of_eqv_of_le (norm_neg _) (R.le_trans hzp
        (R.ofQ_le (Q.le_trans (invSucc_le_one n) (show Q.Le 1 (mq 1) by unfold Q.Le mq ofInt; decide))))))
      (R.le_of_eqv (R.eqv_trans (mq_add _ _) (R.ofQ_eqv ?_)))))
    rw [← hS]; exact Q.eqv_refl _
  have u := E.uc S k z p hz hp (by rw [hn]; exact hzp)
  refine R.le_trans (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _)
    (neg_respects (eqv_symm r)))) u) ?_
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring)

include E h1 hi in
/-- **Two values agree**: `f(z) = f(w)`. -/
theorem ell_liouville2 (z w : Cx) : Eqv (f z) (f w) :=
  eqv_trans (ell_liouville E h1 hi z) (eqv_symm (ell_liouville E h1 hi w))

include E h1 hi in
/-- **An odd entire `L`-periodic function vanishes** (the form used for the link `D′ = 0`). -/
theorem ell_liouville_odd (hodd : ∀ z, Eqv (f (-z)) (-f z)) (z : Cx) :
    Eqv (f z) (ofR (R.ofQ 0)) := by
  refine eqv_trans (ell_liouville E h1 hi z) ?_
  generalize hX : f (ofR (R.ofQ 0)) = X
  have hX' : Eqv X (-X) := by
    rw [← hX]
    exact eqv_trans (E.eF (eqv_symm neg_zero_eqv)) (hodd _)
  have a1 : Eqv X ((X + X) * ofR (R.ofQ (invSucc 1))) :=
    CE.eqv [X] (e1 := .var 0) (e2 := .mul (.add (.var 0) (.var 0)) (.const (invSucc 1)))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans a1 (eqv_trans (mul_respects (eqv_trans (add_respects (eqv_refl X) hX')
    (sub_self_zero X)) (eqv_refl _)) (zero_mul_eqv _))

end

end Cx

end TDLean.Constructive
