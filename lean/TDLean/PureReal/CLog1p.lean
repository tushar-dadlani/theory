/-
  TDLean.PureReal.CLog1p -- **H52: the cubic remainder of `exp` and the quadratic remainder of `log(1 + u)`, with no
  axioms at all** (the parts of `TDLean.Constructive.CxLog1p` and `CxLog1pSharp` the RH chain uses that do not need the
  complex logarithm, `arctan` or the injectivity of `exp` on strips).

  * `n1 (eʷ − 1 − w − w²/2) ≤ (n1 w)³ e^{n1 w}` (`C.exp_rem3`, from the partial sums `C.psumN_rem3`).
  * **If `e^v = 1 + u` and `n1 v ≤ 1`, then `n1 (v − u + u²/2) ≤ K (n1 v)³`** (`C.log_cubic`, with `K = C.lcK (eB 1)`,
    combined by `C.cubic_combine`); the disk facts `C.ld1`, `C.ld1p`.
  * Real logarithms near `1`: `e^{−4x} ≤ 1 − x` on `[0, 1/2]` (`R.exp_neg4_le`), `log Y ≤ |Y − 1|`
    (`R.log_le_abs_sub`), **`|log Y| ≤ 4 |Y − 1|`** for `|Y − 1| ≤ 1/2` (`R.abs_log_le4`); `1/x ≤ 2` for `x ≥ 1/2`
    (`C.inv_le_two`).

  Guards: `TDLean/Audit/PureRealWave92.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGauss

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- `|x| ≤ c` from `x ≤ c` and `−x ≤ c`. -/
theorem R.abs_le_of_both' {x c : R} (h1 : R.Le x c) (h2 : R.Le (-x) c) : R.Le (R.abs x) c := fun n => by
  show Q.Le (Q.abs (x.seq n)) (c.seq n + (invSucc n + invSucc n))
  have a := h1 n
  have b : Q.Le (-x.seq n) (c.seq n + (invSucc n + invSucc n)) := h2 n
  have u : Q.Le (x.seq n) (0 + (c.seq n + (invSucc n + invSucc n))) :=
    Q.le_of_le_of_eqv a (by generalize c.seq n = y; generalize invSucc n = i; pring)
  have l : Q.Le 0 (x.seq n + (c.seq n + (invSucc n + invSucc n))) :=
    Q.le_of_eqv_of_le (show Q.Eqv (x.seq n + -x.seq n) 0 by generalize x.seq n = y; pring)
      (Q.add_le_add (Q.le_refl _) b)
  exact Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (x.seq n - 0) (x.seq n) by generalize x.seq n = y; pring))
    (Q.abs_sub_le_of (a := x.seq n) (b := 0) (c := c.seq n + (invSucc n + invSucc n)) u l)

theorem l1_negabs (x : R) : R.Le (-R.abs x) x :=
  R.le_trans (R.neg_le_neg (R.le_trans (R.le_abs_self' (-x)) (R.le_of_eqv (R.abs_neg_eqv x))))
    (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by
      show Q.Eqv (-(-v 0)) (v 0)
      generalize v 0 = a; pring))

/-- **`e^{−4x} ≤ 1 − x`** on `[0, 1/2]`. -/
theorem R.exp_neg4_le {x : R} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ (invSucc 1))) :
    R.Le (R.exp (-(R.ofQ (qn 4) * x))) (R.ofQ 1 + -x) := by
  have hE0 := R.exp_nonneg (-(R.ofQ (qn 4) * x))
  have hEF : R.Eqv (R.exp (-(R.ofQ (qn 4) * x)) * R.exp (R.ofQ (qn 4) * x)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [x]
      (e1 := .add (.neg (.mul (.const (qn 4)) (.var 0))) (.mul (.const (qn 4)) (.var 0))) (e2 := .const 0) fun v => by
        show Q.Eqv (-(qn 4 * v 0) + qn 4 * v 0) 0
        generalize v 0 = a; pring)) R.exp_zero)
  have h4 : R.Le (R.ofQ 0) (R.ofQ (qn 4) * x) := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 4)) h0
  have hA : R.Le (R.exp (-(R.ofQ (qn 4) * x)) * (R.ofQ 1 + R.ofQ (qn 4) * x)) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left hE0 (R.one_add_le_exp h4)) (R.le_of_eqv hEF)
  have h34 : R.Le (R.ofQ 0) (R.ofQ (qn 3) + -(R.ofQ (qn 4) * x)) := by
    have := R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 4)) h1
    refine R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le 0 1)) (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .add (.const (qn 3)) (.neg (.mul (.const (qn 4)) (.const (invSucc 1))))) fun _ =>
        show Q.Eqv 1 (qn 3 + -(qn 4 * invSucc 1)) by decide)))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg this))
  have hP : R.Le (R.ofQ 1) ((R.ofQ 1 + -x) * (R.ofQ 1 + R.ofQ (qn 4) * x)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun _ =>
      show Q.Eqv 1 (1 + 0) by decide)) (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_nonneg h0 h34)) (R.le_of_eqv ?_))
    exact RE.eqv [x] (e1 := .add (.const 1) (.mul (.var 0) (.add (.const (qn 3)) (.neg (.mul (.const (qn 4)) (.var 0))))))
      (e2 := .mul (.add (.const 1) (.neg (.var 0))) (.add (.const 1) (.mul (.const (qn 4)) (.var 0)))) fun v => by
        show Q.Eqv (1 + v 0 * (qn 3 + -(qn 4 * v 0))) ((1 + -v 0) * (1 + qn 4 * v 0))
        generalize v 0 = a; pring
  have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + -x) :=
    R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le 0 (invSucc 1))) (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) fun _ =>
        show Q.Eqv (invSucc 1) (1 + -invSucc 1) by decide))) (R.add_le_add (R.le_refl _) (R.neg_le_neg h1))
  generalize R.exp (-(R.ofQ (qn 4) * x)) = E at hE0 hA ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [E] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
      show Q.Eqv (v 0) (v 0 * 1)
      generalize v 0 = a; pring))
    (R.le_trans (R.mul_le_mul_left hE0 hP) (R.le_trans (R.le_of_eqv ?_) (R.le_trans
      (R.mul_le_mul_left h1x hA) (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.add (.const 1) (.neg (.var 0))) (.const 1))
        (e2 := .add (.const 1) (.neg (.var 0))) fun v => by
          show Q.Eqv ((1 + -v 0) * 1) (1 + -v 0)
          generalize v 0 = a; pring)))))
  exact RE.eqv [E, x] (e1 := .mul (.var 0) (.mul (.add (.const 1) (.neg (.var 1))) (.add (.const 1) (.mul (.const (qn 4)) (.var 1)))))
    (e2 := .mul (.add (.const 1) (.neg (.var 1))) (.mul (.var 0) (.add (.const 1) (.mul (.const (qn 4)) (.var 1))))) fun v => by
      show Q.Eqv (v 0 * ((1 + -v 1) * (1 + qn 4 * v 1))) ((1 + -v 1) * (v 0 * (1 + qn 4 * v 1)))
      generalize v 0 = a; generalize v 1 = b; pring

/-- `log Y ≤ |Y − 1|`. -/
theorem R.log_le_abs_sub {Y : R} (hY : R.PosBound Y) : R.Le (R.log Y hY) (R.abs (Y + -R.ofQ 1)) := by
  refine R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_log Y hY)) ?_)
  refine R.le_trans ?_ (R.one_add_le_exp (R.abs_nonneg _))
  exact R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .var 0) (e2 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) fun v => by
      show Q.Eqv (v 0) (1 + (v 0 + -1))
      generalize v 0 = a; pring))
    (R.add_le_add (R.le_refl _) (R.le_abs_self' _))

theorem R.neg4_le_log {Y : R} (hY : R.PosBound Y) (h : R.Le (R.abs (Y + -R.ofQ 1)) (R.ofQ (invSucc 1))) :
    R.Le (-(R.ofQ (qn 4) * R.abs (Y + -R.ofQ 1))) (R.log Y hY) := by
  have hE : R.Le (R.exp (-(R.ofQ (qn 4) * R.abs (Y + -R.ofQ 1)))) (R.exp (R.log Y hY)) := by
    refine R.le_trans (R.exp_neg4_le (R.abs_nonneg _) h) (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.exp_log Y hY))))
    exact R.le_trans (R.add_le_add (R.le_refl _) (l1_negabs _))
      (R.le_of_eqv (RE.eqv [Y] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0) fun v => by
        show Q.Eqv (1 + (v 0 + -1)) (v 0)
        generalize v 0 = a; pring))
  exact R.le_of_exp_le hE

/-- **`|log Y| ≤ 4 |Y − 1|`** for `|Y − 1| ≤ 1/2`. -/
theorem R.abs_log_le4 {Y : R} (hY : R.PosBound Y) (h : R.Le (R.abs (Y + -R.ofQ 1)) (R.ofQ (invSucc 1))) :
    R.Le (R.abs (R.log Y hY)) (R.ofQ (qn 4) * R.abs (Y + -R.ofQ 1)) := by
  have h0 := R.abs_nonneg (Y + -R.ofQ 1)
  refine R.abs_le_of_both' (R.le_trans (R.log_le_abs_sub hY) ?_) ?_
  · refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (Y + -R.ofQ 1)] (e1 := .var 0)
      (e2 := .add (.var 0) (.mul (.const 0) (.var 0))) fun v => by
        show Q.Eqv (v 0) (v 0 + 0 * v 0)
        generalize v 0 = a; pring)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.mul_le_mul_right_r (R.ofQ_le (by decide) : R.Le (R.ofQ 0) (R.ofQ (qn 3))) h0))
        (R.le_of_eqv (RE.eqv [R.abs (Y + -R.ofQ 1)] (e1 := .add (.var 0) (.mul (.const (qn 3)) (.var 0)))
          (e2 := .mul (.const (qn 4)) (.var 0)) fun v => by
            show Q.Eqv (v 0 + qn 3 * v 0) (qn 4 * v 0)
            generalize v 0 = a; pring)))
  · refine R.le_trans (R.neg_le_neg (R.neg4_le_log hY h)) (R.le_of_eqv (RE.eqv [R.abs (Y + -R.ofQ 1)]
      (e1 := .neg (.neg (.mul (.const (qn 4)) (.var 0)))) (e2 := .mul (.const (qn 4)) (.var 0)) fun v => by
        show Q.Eqv (-(-(qn 4 * v 0))) (qn 4 * v 0)
        generalize v 0 = a; pring))

namespace C

def dm_algL : CE := (.mul (.add (.var 0) (.ofQ 1)) (.var 1))
def dm_algR : CE := (.add (.mul (.var 0) (.var 1)) (.mul (.ofQ 1) (.var 1)))

theorem dm_alg (z u : C) : Eqv ((z + (ofR (R.ofQ 1))) * u) ((z * u) + ((ofR (R.ofQ 1)) * u)) := by
  have e : Eqv (dm_algL.toC [z, u]) (dm_algR.toC [z, u]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def er3_lim_algL : CE := (.add (.var 0) (.neg (.var 2)))
def er3_lim_algR : CE := (.add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.var 1) (.neg (.var 2))))

theorem er3_lim_alg (Ew S T : C) : Eqv (Ew + (-T)) ((-((S + (-Ew)))) + (S + (-T))) := by
  have e : Eqv (er3_lim_algL.toC [Ew, S, T]) (er3_lim_algR.toC [Ew, S, T]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def l1p_huL : CE := (.add (.var 1) (.add (.mul (.var 2) (.mul (.mul (.ofQ 1) (.var 1)) (.var 1))) (.add (.add (.ofQ 1) (.var 0)) (.neg (.add (.add (.ofQ 1) (.var 1)) (.mul (.var 2) (.mul (.mul (.ofQ 1) (.var 1)) (.var 1))))))))
def l1p_huR : CE := (.var 0)

theorem l1p_hu (u v c : C) : Eqv (v + ((c * (((ofR (R.ofQ 1)) * v) * v)) + (((ofR (R.ofQ 1)) + u) + (-((((ofR (R.ofQ 1)) + v) + (c * (((ofR (R.ofQ 1)) * v) * v)))))))) u := by
  have e : Eqv (l1p_huL.toC [u, v, c]) (l1p_huR.toC [u, v, c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def l1p_mainL : CE := (.add (.add (.var 0) (.neg (.add (.var 0) (.var 2)))) (.mul (.var 1) (.mul (.mul (.ofQ 1) (.add (.var 0) (.var 2))) (.add (.var 0) (.var 2)))))
def l1p_mainR : CE := (.add (.add (.add (.neg (.var 2)) (.mul (.var 1) (.mul (.mul (.ofQ 1) (.var 0)) (.var 0)))) (.mul (.mul (.add (.var 1) (.var 1)) (.var 0)) (.var 2))) (.mul (.mul (.var 1) (.var 2)) (.var 2)))

theorem l1p_main (v c P : C) : Eqv ((v + (-((v + P)))) + (c * (((ofR (R.ofQ 1)) * (v + P)) * (v + P)))) ((((-P) + (c * (((ofR (R.ofQ 1)) * v) * v))) + (((c + c) * v) * P)) + ((c * P) * P)) := by
  have e : Eqv (l1p_mainL.toC [v, c, P]) (l1p_mainR.toC [v, c, P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def l1p_prL : CE := (.add (.neg (.add (.mul (.var 1) (.mul (.mul (.ofQ 1) (.var 0)) (.var 0))) (.var 2))) (.mul (.var 1) (.mul (.mul (.ofQ 1) (.var 0)) (.var 0))))
def l1p_prR : CE := (.neg (.var 2))

theorem l1p_pr (v c T : C) : Eqv ((-(((c * (((ofR (R.ofQ 1)) * v) * v)) + T))) + (c * (((ofR (R.ofQ 1)) * v) * v))) (-T) := by
  have e : Eqv (l1p_prL.toC [v, c, T]) (l1p_prR.toC [v, c, T]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-- `e^y ≤ e^A` for `y ≤ A`, as a natural bound. -/
theorem rexp_le_eBq {A : Nat} {y : R} (hy : R.Le y (R.ofQ (qn A))) : R.Le (R.exp y) (R.ofQ (qn (eB A))) :=
  R.le_trans (R.exp_mono hy) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))

/-- `1 + w + w²/2`. -/
abbrev q2 (w : C) : C := (ofR (R.ofQ 1) + w) + ecoef 2 * pow w 2

theorem psumN_rem3 (w : C) : ∀ N,
    R.Le (n1 (psumN ecoef w (N + 3) + -q2 w)) (n1 w * n1 w * n1 w * R.esum (n1 w) N)
  | 0 => by
    have hx := n1_nonneg w
    refine R.le_of_eqv_of_le (n1_respects (eqv_trans (psum_step_eqv _ _ _) (add_respects
      (eqv_trans (add_respects (add_respects (psumN_one w) (eqv_refl _)) (eqv_refl _)) (sub_self_zero _)) (eqv_refl _))))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (n1_zero_eqv (eqv_refl _))) (n1_eterm_le w 3)) ?_))
    generalize n1 w = x at hx ⊢
    exact R.le_of_eqv_of_le (RE.eqv [x] (e1 := .add (.const 0) (.mul (.const (tm (qn 1) 3))
      (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0))))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.const (tm (qn 1) 3))) fun v => by
        show Q.Eqv (0 + tm (qn 1) 3 * (1 * v 0 * v 0 * v 0)) (v 0 * v 0 * v 0 * tm (qn 1) 3)
        generalize tm (qn 1) 3 = T; generalize v 0 = u; pring)
      (R.mul_le_mul_left (R.mul_nonneg (R.sq_nonneg x) hx) (R.le_of_le_of_eqv (R.ofQ_le
        (Q.le_trans (tm_succ_le 2) (Q.le_trans (tm_succ_le 1) (tm_succ_le 0))))
        (RE.eqv [] (e1 := .const (tm (qn 1) 0)) (e2 := .mul (.const (tm (qn 1) 0)) (.const 1)) fun _ => by
          show Q.Eqv (tm (qn 1) 0) (tm (qn 1) 0 * 1)
          generalize tm (qn 1) 0 = T; pring)))
  | N + 1 => by
    have hx := n1_nonneg w
    refine R.le_of_eqv_of_le (n1_respects (psum_step_eqv _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (psumN_rem3 w N) (n1_eterm_le w (N + 1 + 3))) ?_))
    have hp := R.pw_nonneg hx (N + 1)
    show R.Le (_ + R.ofQ (tm (qn 1) (N + 1 + 3)) * (R.pw (n1 w) (N + 1) * n1 w * n1 w * n1 w))
      (n1 w * n1 w * n1 w * (R.esum (n1 w) N + R.ofQ (tm (qn 1) (N + 1)) * R.pw (n1 w) (N + 1)))
    generalize R.esum (n1 w) N = Es
    generalize R.pw (n1 w) (N + 1) = P at hp ⊢
    generalize n1 w = x at hx ⊢
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_right_r (R.ofQ_le (Q.le_trans
      (tm_succ_le _) (Q.le_trans (tm_succ_le _) (tm_succ_le (N + 1))))) (R.mul_nonneg (R.mul_nonneg (R.mul_nonneg hp hx) hx) hx)))
      (R.le_of_eqv (RE.eqv [x, Es, P]
        (e1 := .add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 1))
          (.mul (.const (tm (qn 1) (N + 1))) (.mul (.mul (.mul (.var 2) (.var 0)) (.var 0)) (.var 0))))
        (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.var 1) (.mul (.const (tm (qn 1) (N + 1))) (.var 2)))) fun v => by
          show Q.Eqv (v 0 * v 0 * v 0 * v 1 + tm (qn 1) (N + 1) * (v 2 * v 0 * v 0 * v 0))
            (v 0 * v 0 * v 0 * (v 1 + tm (qn 1) (N + 1) * v 2))
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize tm (qn 1) (N + 1) = t; pring))

/-- **`n1 (eʷ − 1 − w − w²/2) ≤ (n1 w)³ e^{n1 w}`.** -/
theorem exp_rem3 (w : C) : R.Le (n1 (cexp w + -q2 w)) (n1 w * n1 w * n1 w * R.exp (n1 w)) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := psum_spec ecoef_exp w k (psumμ 1 (cxM w) k + 3) (Nat.le_add_right _ _)
  have hr := psumN_rem3 w (psumμ 1 (cxM w) k)
  have hle := R.esum_le_exp (n1_nonneg w) (psumμ 1 (cxM w) k)
  have hx3 := R.mul_nonneg (R.sq_nonneg (n1 w)) (n1_nonneg w)
  have hE := exp_eqv_expS w
  unfold expS at hE
  generalize psumN ecoef w (psumμ 1 (cxM w) k + 3) = S at e hr
  generalize psum ecoef 1 ecoef_exp w = E at e hE
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects hE (eqv_refl _)) (er3_lim_alg E S _)))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) e)
      (R.le_trans hr (R.mul_le_mul_left hx3 hle))) ?_))
  exact R.le_of_eqv (RE.eqv [n1 w * n1 w * n1 w * R.exp (n1 w)] (e1 := .add (.const (invSucc k + invSucc k)) (.var 0))
    (e2 := .add (.var 0) (.const (qn 2 * invSucc k))) fun v => by
      show Q.Eqv (invSucc k + invSucc k + v 0) (v 0 + qn 2 * invSucc k)
      generalize v 0 = u; generalize invSucc k = i; pring)

theorem norm_ecoef2 : R.Le (n1 (ecoef 2)) (R.ofQ (qn 1)) :=
  R.le_of_eqv_of_le (n1_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg' (R.ofQ_le (tm_nonneg 1 2)))
    (R.ofQ_le (Q.le_trans (tm_succ_le 1) (Q.le_trans (tm_succ_le 0) (by decide)))))

/-- The constant of the cubic remainder of `log(1 + u)`. -/
abbrev lcK (E : Nat) : R := R.ofQ (qn E) + R.ofQ (qn 2) * R.ofQ (qn (1 + E)) + R.ofQ (qn (1 + E)) * R.ofQ (qn (1 + E))

theorem cubic_combine {b r p : R} {E : Nat} (hb0 : R.Le (R.ofQ 0) b) (hb1 : R.Le b (R.ofQ (qn 1)))
    (hr : R.Le r (R.ofQ (qn E) * (b * b * b))) (hp0 : R.Le (R.ofQ 0) p) (hp : R.Le p (R.ofQ (qn (1 + E)) * (b * b))) :
    R.Le (r + R.ofQ (qn 2) * b * p + p * p) (lcK E * (b * b * b)) := by
  have hX : R.Le (R.ofQ 0) (R.ofQ (qn (1 + E))) := R.ofQ_le (Q.ofNat_nonneg _)
  have hbb := R.sq_nonneg b
  have t1 := R.mul_le_mul_left (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg 2)) hb0) hp
  have t2 : R.Le (p * p) ((R.ofQ (qn (1 + E)) * (b * b)) * (R.ofQ (qn (1 + E)) * (b * b))) :=
    R.le_trans (R.mul_le_mul_left hp0 hp) (R.mul_le_mul_right_r hp (R.mul_nonneg hX hbb))
  have t3a : R.Le ((b * b * b) * b) (b * b * b) :=
    R.le_trans (R.mul_le_mul_left (R.mul_nonneg hbb hb0) hb1) (R.le_of_eqv (RE.eqv [b]
      (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.const (qn 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 0)) fun v => by
        show Q.Eqv (v 0 * v 0 * v 0 * qn 1) (v 0 * v 0 * v 0)
        generalize v 0 = a; pring))
  have t3 : R.Le ((b * b) * (b * b)) (b * b * b) :=
    R.le_trans (R.le_of_eqv (RE.eqv [b] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) fun v => by
        show Q.Eqv (v 0 * v 0 * (v 0 * v 0)) (v 0 * v 0 * v 0 * v 0)
        generalize v 0 = a; pring)) t3a
  have t4 := R.mul_le_mul_left (R.mul_nonneg hX hX) t3
  refine R.le_trans (R.add_le_add (R.add_le_add hr t1) (R.le_trans t2 (R.le_trans (R.le_of_eqv
    (RE.eqv [R.ofQ (qn (1 + E)), b * b] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by
        show Q.Eqv (v 0 * v 1 * (v 0 * v 1)) (v 0 * v 0 * (v 1 * v 1))
        generalize v 0 = a; generalize v 1 = c; pring)) t4))) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (qn E), R.ofQ (qn (1 + E)), b]
    (e1 := .add (.add (.mul (.var 0) (.mul (.mul (.var 2) (.var 2)) (.var 2)))
      (.mul (.mul (.const (qn 2)) (.var 2)) (.mul (.var 1) (.mul (.var 2) (.var 2)))))
      (.mul (.mul (.var 1) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.var 2))))
    (e2 := .mul (.add (.add (.var 0) (.mul (.const (qn 2)) (.var 1))) (.mul (.var 1) (.var 1)))
      (.mul (.mul (.var 2) (.var 2)) (.var 2))) fun v => by
      show Q.Eqv (v 0 * (v 2 * v 2 * v 2) + qn 2 * v 2 * (v 1 * (v 2 * v 2)) + v 1 * v 1 * (v 2 * v 2 * v 2))
        ((v 0 + qn 2 * v 1 + v 1 * v 1) * (v 2 * v 2 * v 2))
      generalize v 0 = a; generalize v 1 = c; generalize v 2 = d; pring

/-- **The cubic remainder of `log(1 + u)`**: `e^v = 1 + u`, `n1 v ≤ 1` give `n1 (v − u + u²/2) ≤ K (n1 v)³`. -/
theorem log_cubic {u v : C} (h : Eqv (cexp v) (ofR (R.ofQ 1) + u)) (hv : R.Le (n1 v) (R.ofQ (qn 1))) :
    R.Le (n1 (v + -u + ecoef 2 * pow u 2)) (lcK (eB 1) * (n1 v * n1 v * n1 v)) := by
  have hb0 := n1_nonneg v
  have hR : R.Le (n1 (cexp v + -q2 v)) (R.ofQ (qn (eB 1)) * (n1 v * n1 v * n1 v)) :=
    R.le_trans (exp_rem3 v) (R.le_trans (R.mul_le_mul_left (R.mul_nonneg (R.sq_nonneg _) hb0)
      (rexp_le_eBq hv)) (R.le_of_eqv (R.mul_comm _ _)))
  have hu : Eqv (v + (ecoef 2 * pow v 2 + (cexp v + -q2 v))) u :=
    eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) (add_respects h (eqv_refl _)))) (l1p_hu u v (ecoef 2))
  have hc := norm_ecoef2
  have hP : R.Le (n1 (ecoef 2 * pow v 2 + (cexp v + -q2 v))) (R.ofQ (qn (1 + eB 1)) * (n1 v * n1 v)) := by
    refine R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_mul_le _ _)
      (R.le_trans (R.mul_le_mul_right_r hc (n1_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv
        [n1 (pow v 2)] (e1 := .mul (.const (qn 1)) (.var 0)) (e2 := .var 0) fun w => by
          show Q.Eqv (qn 1 * w 0) (w 0)
          generalize w 0 = a; pring))
        (n1_pow_le_pw v 2)))) hR) ?_)
    have hb1 : R.Le (n1 v * n1 v * n1 v) (n1 v * n1 v) :=
      R.le_trans (R.mul_le_mul_left (R.sq_nonneg _) hv) (R.le_of_eqv (RE.eqv [n1 v]
        (e1 := .mul (.mul (.var 0) (.var 0)) (.const (qn 1))) (e2 := .mul (.var 0) (.var 0)) fun w => by
          show Q.Eqv (w 0 * w 0 * qn 1) (w 0 * w 0)
          generalize w 0 = a; pring))
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hb1)) (R.le_of_eqv ?_)
    show R.Eqv (R.ofQ 1 * n1 v * n1 v + R.ofQ (qn (eB 1)) * (n1 v * n1 v)) _
    generalize eB 1 = E
    exact RE.eqv [n1 v] (e1 := .add (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.mul (.const (qn E)) (.mul (.var 0) (.var 0))))
      (e2 := .mul (.const (qn (1 + E))) (.mul (.var 0) (.var 0))) fun w => by
        show Q.Eqv (1 * w 0 * w 0 + qn E * (w 0 * w 0)) (qn (1 + E) * (w 0 * w 0))
        generalize w 0 = a; pring
  have hm := l1p_main v (ecoef 2) (ecoef 2 * pow v 2 + (cexp v + -q2 v))
  have hpr := l1p_pr v (ecoef 2) (cexp v + -q2 v)
  have e1 : Eqv (v + -u + ecoef 2 * pow u 2)
      (v + -(v + (ecoef 2 * pow v 2 + (cexp v + -q2 v))) + ecoef 2 * ((ofR (R.ofQ 1) *
        (v + (ecoef 2 * pow v 2 + (cexp v + -q2 v)))) * (v + (ecoef 2 * pow v 2 + (cexp v + -q2 v))))) :=
    add_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm hu))) (mul_respects (eqv_refl _) (pow_respects (eqv_symm hu) 2))
  have hcc : R.Le (n1 (ecoef 2 + ecoef 2)) (R.ofQ (qn 2)) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hc hc) (R.le_of_eqv (mq_add 1 1)))
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans e1 hm)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (n1_add_le _ _) (R.le_refl _)) ?_))
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_of_eqv (R.eqv_trans (n1_respects hpr) (n1_neg _)))
    (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r hcc hb0)) (n1_nonneg _))))
    (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r hc (n1_nonneg _)))
      (n1_nonneg _)))) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (RE.eqv [n1 (ecoef 2 * pow v 2 + (cexp v + -q2 v))]
    (e1 := .mul (.mul (.const (qn 1)) (.var 0)) (.var 0)) (e2 := .mul (.var 0) (.var 0)) fun w => by
      show Q.Eqv (qn 1 * w 0 * w 0) (w 0 * w 0)
      generalize w 0 = a; pring))) ?_
  exact cubic_combine hb0 hv hR (n1_nonneg _) hP

theorem ld1 : LD 1 2 (ofR (R.ofQ 1)) :=
  ⟨R.ofQ_le (by decide), R.le_of_eqv_of_le (n1_ofR _)
    (R.le_of_eqv_of_le (R.abs_of_nonneg' (R.ofQ_le (by decide))) (R.ofQ_le (by decide)))⟩

theorem ld1p {u : C} (hu : R.Le (n1 u) (R.ofQ (invSucc 1))) : LD 1 2 (ofR (R.ofQ 1) + u) := by
  refine ⟨?_, ?_⟩
  · have h1 : R.Le (-u.re) (R.ofQ (invSucc 1)) := R.le_trans (R.le_trans (R.le_abs_self' _)
      (R.le_of_eqv (R.abs_neg_eqv _))) (R.le_trans (abs_re_le u) hu)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1))
      (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) fun _ => show Q.Eqv (invSucc 1) (1 + -invSucc 1) by decide)) (R.le_trans
      (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv [u.re]
        (e1 := .add (.const 1) (.neg (.neg (.var 0)))) (e2 := .add (.const 1) (.var 0)) fun v => by
          show Q.Eqv (1 + -(-v 0)) (1 + v 0)
          generalize v 0 = a; pring)))
  · refine R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (n1_ofR _)
      (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le (by decide))))) (R.le_trans hu
        (R.ofQ_le (by decide)))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1))
          (e2 := .const (qn 2)) fun _ => show Q.Eqv (1 + 1) (qn 2) by decide)))

/-- `1/x ≤ 2` for `x ≥ 1/2`. -/
theorem inv_le_two {x : R} (h : R.Le (R.ofQ (invSucc 1)) x) (hx : R.PosBound x) : R.Le (R.inv x hx) (R.ofQ (qn 2)) := by
  have hi := R.inv_nonneg hx
  have h1 : R.Le (R.ofQ (invSucc 1) * R.inv x hx) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_right_r h hi) (R.le_of_eqv (R.mul_inv x hx))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.inv x hx] (e1 := .var 0)
    (e2 := .mul (.const (qn 2)) (.mul (.const (invSucc 1)) (.var 0))) fun v => by
      show Q.Eqv (v 0) (qn 2 * (invSucc 1 * v 0))
      generalize v 0 = a; pring))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2)) h1) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qn 2)) (.const 1)) (e2 := .const (qn 2)) fun _ => show Q.Eqv (qn 2 * 1) (qn 2) by decide)))

abbrev l1pK : Nat := 5

theorem l1p_h8 {u : C} (hK : R.Le (R.ofQ (qn l1pK) * n1 u) (R.ofQ (invSucc 3))) : R.Le (n1 u) (R.ofQ (invSucc 7)) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [n1 u] (e1 := .var 0)
    (e2 := .add (.mul (.const (invSucc 4)) (.mul (.const (qn 5)) (.var 0))) (.const 0)) fun v => by
      show Q.Eqv (v 0) (invSucc 4 * (qn 5 * v 0) + 0)
      generalize v 0 = a; pring)) ?_
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 4)) hK) (R.le_refl _)) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (invSucc 4)) (.const (invSucc 3))) (.const 0))
    (e2 := .const (invSucc 4 * invSucc 3)) fun _ => show Q.Eqv (invSucc 4 * invSucc 3 + 0) (invSucc 4 * invSucc 3) by decide))
    (R.ofQ_le (by decide))

end C

end TDLean.PureReal
