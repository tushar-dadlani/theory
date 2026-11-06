/-
  TDLean.PureReal.CLogHolo -- **H48: the log-disk constants, `x · (1/x) = 1` for the clamped inverse and a Lipschitz
  bound for `log`, with no axioms at all** (the parts of `TDLean.Constructive.CxLogHolo` the RH chain uses that do not
  need the complex logarithm or `arctan`).

  * The disks `LD e S` (`Re z ≥ 1/(e+1)`, `n1 z ≤ S`) and their constants `lgCc`, `lgCI`, `lgCL`, `lgK`; bounds for
    `|z|² = x² + y²` on them (`C.N_lo`, `C.N_hi`, `C.N_diff`) and the product rule for differences (`C.prod_diff`).
  * The clamped inverse `R.invC c y = 1/max(y, 1/(c+1))` with `y · R.invC c y = 1` for `y ≥ 1/(c+1)` (`R.mul_invC`).
  * **`exp` is invertibly Lipschitz**: `|v − u| ≤ e^A |e^v − e^u|` for `|u|, |v| ≤ A` (`R.exp_inv_lip`, from
    `e^t ≥ 1 + t`), hence **`|log y − log x| ≤ K |y − x|`** on `[1/(c+1), M]` (`R.log_lip`).
  The constants follow the tower's `log` (bisection, `TDLean.PureReal.Log`): `lgCL e S = e^{S²+e²+2e+1}` as a
  natural bound, in place of the constructive Taylor-inverse constant.

  Guards: `TDLean/Audit/PureRealWave88.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaMisc

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Real facts -/

/-- **Case split on the sign of `u`**, with no excluded middle. -/
theorem R.le_by_cases {a b : R} (u : R) (h1 : R.Le u (R.ofQ 0) → R.Le a b) (h2 : R.Le (R.ofQ 0) u → R.Le a b) : R.Le a b :=
  R.le_of_not_lt fun hlt =>
    have n1 : R.Le u (R.ofQ 0) → False := fun h => R.not_lt_of_le (h1 h) hlt
    have n2 : R.Le (R.ofQ 0) u → False := fun h => R.not_lt_of_le (h2 h) hlt
    n1 (R.le_of_not_lt fun h0u => n2 (R.le_of_lt h0u))

/-- `e^{−u} ≤ e^A` for `|u| ≤ A`, as a natural bound. -/
theorem R.exp_neg_le_eB {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (qn A))) : R.Le (R.exp (-u)) (R.ofQ (qn (C.eB A))) :=
  R.le_trans (R.exp_mono (R.le_trans (R.le_of_le_of_eqv (R.le_abs_self' _) (R.abs_neg_eqv u)) hu))
    (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))

theorem R.exp_inv_lip_pos {u v : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (qn A))) (hvu : R.Le (R.ofQ 0) (v + -u)) :
    R.Le (R.abs (v + -u)) (R.ofQ (qn (C.eB A)) * R.abs (R.exp v + -R.exp u)) := by
  have hE : R.Eqv (R.exp v) (R.exp u * R.exp (v + -u)) := R.eqv_trans (R.exp_respects (RE.eqv [u, v] (e1 := .var 1)
    (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) fun w => by
      show Q.Eqv (w 1) (w 0 + (w 1 + -w 0))
      generalize w 0 = a; generalize w 1 = b; pring)) (R.exp_add _ _)
  have h1 := R.one_add_le_exp hvu
  have hI : R.Eqv (R.exp (-u) * R.exp u) (R.ofQ 1) := R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects
    (RE.eqv [u] (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun w => by
      show Q.Eqv (-w 0 + w 0) 0
      generalize w 0 = a; pring)) R.exp_zero)
  have hb := R.exp_neg_le_eB hu
  have hn := R.exp_nonneg (-u)
  have hp := R.exp_nonneg u
  generalize R.exp (v + -u) = X at hE h1
  generalize v + -u = d at hvu h1 ⊢
  generalize R.exp v = Ev at hE ⊢
  generalize R.exp u = Eu at hE hI hp ⊢
  generalize R.exp (-u) = En at hI hb hn
  have hk : R.Le (Eu * d) (Ev + -Eu) := by
    refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv (R.add_le_add (R.mul_le_mul_left hp h1) (R.le_refl (-Eu)))
      (R.add_respects (R.eqv_symm hE) (R.eqv_refl _)))
    exact RE.eqv [Eu, d] (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.add (.const 1) (.var 1))) (.neg (.var 0)))
      fun w => by
        show Q.Eqv (w 0 * w 1) (w 0 * (1 + w 1) + -w 0)
        generalize w 0 = a; generalize w 1 = b; pring
  have hd : R.Eqv d (En * (Eu * d)) := R.eqv_trans (RE.eqv [d] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun w => by
      show Q.Eqv (w 0) (1 * w 0)
      generalize w 0 = a; pring)
    (R.eqv_trans (R.mul_respects (R.eqv_symm hI) (R.eqv_refl d)) (RE.eqv [En, Eu, d] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun w => by
        show Q.Eqv (w 0 * w 1 * w 2) (w 0 * (w 1 * w 2))
        generalize w 0 = a; generalize w 1 = b; generalize w 2 = c; pring))
  refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_of_nonneg' hvu) hd) (R.le_trans (R.mul_le_mul_left hn (R.le_trans hk
    (R.le_abs_self' _))) (R.mul_le_mul_right_r hb (R.abs_nonneg _)))

/-- **`exp` is invertibly Lipschitz**: `|v − u| ≤ e^A |e^v − e^u|` for `|u|, |v| ≤ A`. -/
theorem R.exp_inv_lip {u v : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (qn A))) (hv : R.Le (R.abs v) (R.ofQ (qn A))) :
    R.Le (R.abs (v + -u)) (R.ofQ (qn (C.eB A)) * R.abs (R.exp v + -R.exp u)) :=
  R.le_by_cases (v + -u) (fun h => R.le_of_eqv_of_le (C.R.abs_sub_comm' u v) (R.le_of_le_of_eqv (R.exp_inv_lip_pos hv
      (R.le_of_le_of_eqv (R.neg_le_neg h) (RE.eqv [u, v] (e1 := .neg (.add (.var 1) (.neg (.var 0)))) (e2 := .add (.var 0) (.neg (.var 1)))
        fun w => by
          show Q.Eqv (-(w 1 + -w 0)) (w 0 + -w 1)
          generalize w 0 = a; generalize w 1 = b; pring)))
      (R.mul_respects (R.eqv_refl _) (C.R.abs_sub_comm' _ _))))
    (fun h => R.exp_inv_lip_pos hu h)

/-- `|log x| ≤ M + c + 1` on `[1/(c+1), M]`. -/
theorem R.log_bound {c M : Nat} {x : R} (hx : R.PosBound x) (hx0 : R.Le (R.ofQ (invSucc c)) x) (hxM : R.Le (R.abs x) (R.ofQ (qn M))) :
    R.Le (R.abs (R.log x hx)) (R.ofQ (qn (M + c + 1))) := by
  have hE := R.exp_log x hx
  have hx0' : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (Q.invSucc_nonneg c)) hx0
  have up : R.Le (R.log x hx) (R.ofQ (qn (M + c + 1))) := by
    have h1 : R.Le x (R.exp x) := R.le_trans (R.le_of_le_of_eqv (R.le_add_nonneg (b := R.ofQ 1) (R.ofQ_le (by decide)))
      (RE.eqv [x] (e1 := .add (.var 0) (.const 1)) (e2 := .add (.const 1) (.var 0)) fun w => by
        show Q.Eqv (w 0 + 1) (1 + w 0)
        generalize w 0 = a; pring)) (R.one_add_le_exp hx0')
    exact R.le_trans (R.le_of_exp_le (R.le_of_eqv_of_le hE h1)) (R.le_trans (R.le_abs_self' x) (R.le_trans hxM
      (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_right M (c + 1)))))))
  have hlow : R.Le (R.exp (R.ofQ (-qn (c + 1)))) x := by
    have hI : R.Eqv (R.exp (R.ofQ (-qn (c + 1))) * R.exp (R.ofQ (qn (c + 1)))) (R.ofQ 1) :=
      R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .add (.const (-qn (c + 1))) (.const (qn (c + 1))))
        (e2 := .const 0) fun _ => show Q.Eqv (-qn (c + 1) + qn (c + 1)) 0 by pring)) R.exp_zero)
    have hN : R.Le (R.ofQ (qn (c + 1))) (R.exp (R.ofQ (qn (c + 1)))) :=
      R.le_trans (R.le_of_le_of_eqv (R.le_add_nonneg (b := R.ofQ 1) (R.ofQ_le (by decide)))
        (RE.eqv [] (e1 := .add (.const (qn (c + 1))) (.const 1)) (e2 := .add (.const 1) (.const (qn (c + 1)))) fun _ =>
          show Q.Eqv (qn (c + 1) + 1) (1 + qn (c + 1)) by pring))
        (R.one_add_le_exp (R.ofQ_le (Q.ofNat_nonneg _)))
    have hn := R.exp_nonneg (R.ofQ (-qn (c + 1)))
    generalize R.exp (R.ofQ (-qn (c + 1))) = En at hI hn ⊢
    generalize R.exp (R.ofQ (qn (c + 1))) = E at hI hN
    refine R.le_trans ?_ hx0
    refine R.le_of_eqv_of_le (RE.eqv [En] (e1 := .var 0) (e2 := .mul (.var 0) (.mul (.const (qn (c + 1))) (.const (invSucc c))))
      fun w => by
        show Q.Eqv (w 0) (w 0 * (qn (c + 1) * invSucc c))
        generalize w 0 = a; pring) (R.le_trans (R.mul_le_mul_left hn (R.mul_le_mul_right_r hN (R.ofQ_le (Q.invSucc_nonneg c))))
      (R.le_of_eqv (R.eqv_trans (RE.eqv [En, E] (e1 := .mul (.var 0) (.mul (.var 1) (.const (invSucc c))))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.const (invSucc c))) fun w => by
          show Q.Eqv (w 0 * (w 1 * invSucc c)) (w 0 * w 1 * invSucc c)
          generalize w 0 = a; generalize w 1 = b; pring)
        (R.eqv_trans (R.mul_respects hI (R.eqv_refl _)) (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc c))) (e2 := .const (invSucc c))
          fun _ => show Q.Eqv (1 * invSucc c) (invSucc c) by pring)))))
  have lo : R.Le (R.ofQ (-qn (M + c + 1))) (R.log x hx) :=
    R.le_trans (R.ofQ_le (Q.neg_le_neg' (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left (c + 1) M)))))
      (R.le_of_exp_le (R.le_of_le_of_eqv hlow (R.eqv_symm hE)))
  exact R.abs_le_of_two lo up

/-- **`|log y − log x| ≤ e^{M+c+1} |y − x|`** on `[1/(c+1), M]`. -/
theorem R.log_lip {c M : Nat} {x y : R} (hx : R.PosBound x) (hy : R.PosBound y)
    (hx0 : R.Le (R.ofQ (invSucc c)) x) (hy0 : R.Le (R.ofQ (invSucc c)) y)
    (hxM : R.Le (R.abs x) (R.ofQ (qn M))) (hyM : R.Le (R.abs y) (R.ofQ (qn M))) :
    R.Le (R.abs (R.log y hy + -R.log x hx)) (R.ofQ (qn (C.eB (M + c + 1))) * R.abs (y + -x)) :=
  R.le_trans (R.exp_inv_lip (R.log_bound hx hx0 hxM) (R.log_bound hy hy0 hyM)) (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (R.abs_respects (R.add_respects (R.exp_log _ _) (R.neg_respects (R.exp_log _ _))))))

/-! ### The clamped inverse -/

/-- `max(y, 1/(c+1))` is positive. -/
def R.clampPB (c : Nat) (y : R) : R.PosBound (R.clampLo (invSucc c) y) := ⟨0, c, fun _ _ => Q.le_max_right _ _⟩

/-- **`1/max(y, 1/(c+1))`**, a total reciprocal. -/
def R.invC (c : Nat) (y : R) : R := R.inv (R.clampLo (invSucc c) y) (R.clampPB c y)

theorem R.mul_invC {c : Nat} {x : R} (h : R.Le (R.ofQ (invSucc c)) x) : R.Eqv (x * R.invC c x) (R.ofQ 1) :=
  R.eqv_trans (R.mul_respects (R.eqv_symm (R.clamp_eqv h)) (R.eqv_refl _)) (R.mul_inv _ _)

theorem R.inv_eq_invC {c : Nat} {x : R} (hx : R.PosBound x) (h : R.Le (R.ofQ (invSucc c)) x) :
    R.Eqv (R.inv x hx) (R.invC c x) := C.R.inv_unique' (R.mul_inv x hx) (R.mul_invC h)

namespace C

/-! ### The log disks -/

/-- The disk `Re z ≥ 1/(e+1)`, `n1 z ≤ S`. -/
abbrev LD (e S : Nat) (z : C) : Prop := R.Le (R.ofQ (invSucc e)) z.re ∧ R.Le (n1 z) (R.ofQ (qn S))

abbrev lgCc (e : Nat) : Nat := e * e + 2 * e

/-- The Lipschitz constant of `log |z|²` on `LD e S` (the tower's `log` constant). -/
abbrev lgCL (e S : Nat) : Nat := eB (S * S + lgCc e + 1)

abbrev lgCI (e S : Nat) : Nat := (e + 1) + S * ((e + 1) * (e + 1))

abbrev lgK (e S : Nat) : Nat := lgCL e S * S + lgCI e S

theorem abs_re_le_S {e S : Nat} {z : C} (hz : LD e S z) : R.Le (R.abs z.re) (R.ofQ (qn S)) := R.le_trans (abs_re_le z) hz.2

theorem abs_im_le_S {e S : Nat} {z : C} (hz : LD e S z) : R.Le (R.abs z.im) (R.ofQ (qn S)) := R.le_trans (abs_im_le z) hz.2

theorem prod_diff {a a' b b' : R} {A B : Nat} (ha : R.Le (R.abs a') (R.ofQ (qn A))) (hb : R.Le (R.abs b) (R.ofQ (qn B))) :
    R.Le (R.abs (a' * b' + -(a * b))) (R.ofQ (qn A) * R.abs (b' + -b) + R.ofQ (qn B) * R.abs (a' + -a)) := by
  have e : R.Eqv (a' * b' + -(a * b)) (a' * (b' + -b) + b * (a' + -a)) :=
    RE.eqv [a, a', b, b'] (e1 := .add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .add (.mul (.var 1) (.add (.var 3) (.neg (.var 2)))) (.mul (.var 2) (.add (.var 1) (.neg (.var 0))))) fun v => by
        show Q.Eqv (v 1 * v 3 + -(v 0 * v 2)) (v 1 * (v 3 + -v 2) + v 2 * (v 1 + -v 0))
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; pring
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.add_le_add
    (R.abs_mul_le_of (Q.ofNat_nonneg _) ha) (R.abs_mul_le_of (Q.ofNat_nonneg _) hb)))

theorem N_lo {e S : Nat} {z : C} (hz : LD e S z) : R.Le (R.ofQ (invSucc (lgCc e))) (z.re * z.re + z.im * z.im) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc e)) := R.ofQ_le (Q.invSucc_nonneg e)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (lgCc e)))
    (e2 := .add (.mul (.const (invSucc e)) (.const (invSucc e))) (.const 0)) fun _ =>
      show Q.Eqv (invSucc (e * e + 2 * e)) (invSucc e * invSucc e + 0) by pring))
    (R.add_le_add (rmul_le2 hz.1 hz.1 (R.le_trans h0 hz.1) h0) (R.sq_nonneg _))

theorem N_hi {e S : Nat} {z : C} (hz : LD e S z) : R.Le (R.abs (z.re * z.re + z.im * z.im)) (R.ofQ (qn (S * S))) := by
  have z00 : R.Eqv (R.ofQ 0) (R.ofQ 0 + R.ofQ 0) := RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ =>
    show Q.Eqv 0 (0 + 0) by pring
  have hN0 : R.Le (R.ofQ 0) (z.re * z.re + z.im * z.im) := R.le_trans (R.le_of_eqv z00) (R.add_le_add (R.sq_nonneg _) (R.sq_nonneg _))
  have hn : R.Le (R.abs z.re + R.abs z.im) (R.ofQ (qn S)) := hz.2
  have e1 : R.Eqv (z.re * z.re + z.im * z.im) (R.abs z.re * R.abs z.re + R.abs z.im * R.abs z.im) :=
    R.add_respects (R.eqv_symm (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg' (R.sq_nonneg _))))
      (R.eqv_symm (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg' (R.sq_nonneg _))))
  have hn0 : R.Le (R.ofQ 0) (R.abs z.re + R.abs z.im) := R.le_trans (R.le_of_eqv z00) (R.add_le_add (R.abs_nonneg _) (R.abs_nonneg _))
  refine R.le_of_eqv_of_le (R.abs_of_nonneg' hN0) (R.le_trans (R.le_of_eqv e1) (R.le_trans ?_
    (R.le_trans (rmul_le2 hn hn (R.ofQ_le (Q.ofNat_nonneg _)) hn0) (R.le_of_eqv (qn_mul_eqv S S)))))
  have hx := R.mul_nonneg (R.abs_nonneg z.re) (R.abs_nonneg z.im)
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.abs z.re * R.abs z.re + R.abs z.im * R.abs z.im]
    (e1 := .var 0) (e2 := .add (.var 0) (.add (.const 0) (.const 0))) fun v => by
      show Q.Eqv (v 0) (v 0 + (0 + 0))
      generalize v 0 = a; pring))
    (R.add_le_add (R.le_refl _) (R.add_le_add hx hx))) (R.le_of_eqv ?_)
  exact RE.eqv [R.abs z.re, R.abs z.im]
    (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun v => by
      show Q.Eqv (v 0 * v 0 + v 1 * v 1 + (v 0 * v 1 + v 0 * v 1)) ((v 0 + v 1) * (v 0 + v 1))
      generalize v 0 = a; generalize v 1 = b; pring

theorem N_diff {e S : Nat} {z w : C} (hz : LD e S z) (hw : LD e S w) :
    R.Le (R.abs ((w.re * w.re + w.im * w.im) + -(z.re * z.re + z.im * z.im))) (R.ofQ (qn (2 * S)) * n1 (w + -z)) := by
  have p1 := prod_diff (a := z.re) (a' := w.re) (b := z.re) (b' := w.re) (abs_re_le_S hw) (abs_re_le_S hz)
  have p2 := prod_diff (a := z.im) (a' := w.im) (b := z.im) (b' := w.im) (abs_im_le_S hw) (abs_im_le_S hz)
  show R.Le _ (R.ofQ (qn (2 * S)) * (R.abs (w.re + -z.re) + R.abs (w.im + -z.im)))
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.re, w.im, z.re, z.im]
    (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.neg (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
    (e2 := .add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 2) (.var 2)))) (.add (.mul (.var 1) (.var 1))
      (.neg (.mul (.var 3) (.var 3))))) fun v => by
        show Q.Eqv (v 0 * v 0 + v 1 * v 1 + -(v 2 * v 2 + v 3 * v 3)) (v 0 * v 0 + -(v 2 * v 2) + (v 1 * v 1 + -(v 3 * v 3)))
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; pring))) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add p1 p2) (R.le_of_eqv ?_)))
  exact RE.eqv [R.abs (w.re + -z.re), R.abs (w.im + -z.im)]
    (e1 := .add (.add (.mul (.const (qn S)) (.var 0)) (.mul (.const (qn S)) (.var 0)))
      (.add (.mul (.const (qn S)) (.var 1)) (.mul (.const (qn S)) (.var 1))))
    (e2 := .mul (.const (qn (2 * S))) (.add (.var 0) (.var 1))) fun v => by
      show Q.Eqv (qn S * v 0 + qn S * v 0 + (qn S * v 1 + qn S * v 1)) (qn (2 * S) * (v 0 + v 1))
      generalize v 0 = x; generalize v 1 = y; pring

end C

end TDLean.PureReal
