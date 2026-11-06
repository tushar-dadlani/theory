/-
  TDLean.PureReal.CBeta -- **H49: the Beta integrands and the closed form `N!/(w(w+1)⋯(w+N))`, with no axioms at all**
  (the parts of `TDLean.Constructive.CxBeta` the RH chain uses that do not need the line integrals, with the small
  pieces of `CxFE1`, `CxFE2`, `CxMellin` they rest on).

  * `t⁺ = (t + |t|)/2` (`R.rpos`), `e_c(u) = e^{−cu}` (`C.eL`), `Re c ≥ 1/(d+1)` makes `c` apart from `0`
    (`C.apart_of_re`).
  * The integrand `bI w N t = e^{−wt⁺}(1 − e^{−t⁺})^N` (`C.bI`), bounded by `2` for `Re w ≥ 0` (`C.eTp_bd`, `C.pw_bd`),
    with **`bI w (N+1) = bI w N − bI (w+1) N`** pointwise (`C.bI_rec_pt`).
  * The closed form `IP w N = 1/(w(w+1)⋯(w+N))` (`C.IP`), `IP w (N+1) (w + N + 1) = IP w N` (`C.IP_step`),
    `IP (w+1) N = w · IP w (N+1)` (`C.IP_shift`), and `Pc w N = N! · IP w N` (`C.Pc`).

  Guards: `TDLean/Audit/PureRealWave89.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLogHolo
import TDLean.PureReal.CGamma

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- `t⁺ = (t + |t|)/2`. -/
abbrev R.rpos (u : R) : R := R.ofQ (invSucc 1) * (u + R.abs u)

theorem R.rpos_nonneg (u : R) : R.Le (R.ofQ 0) (R.rpos u) :=
  R.ofQ_mul_nonneg (Q.invSucc_nonneg 1) (R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .const 0)
    (e2 := .add (.var 0) (.neg (.var 0))) fun v => by
      show Q.Eqv 0 (v 0 + -v 0)
      generalize v 0 = a; pring)) (R.add_le_add (R.le_refl u)
      (R.le_of_le_of_eqv (R.le_abs_self' (-u)) (R.abs_neg_eqv u))))

theorem R.rpos_of_nonneg {u : R} (hu : R.Le (R.ofQ 0) u) : R.Eqv (R.rpos u) u :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl u) (R.abs_of_nonneg' hu)))
    (RE.eqv [u] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by
      show Q.Eqv (invSucc 1 * (v 0 + v 0)) (v 0)
      generalize v 0 = x; pring)

namespace C

def ip_id_algL : CE := (.add (.mul (.var 0) (.add (.var 1) (.var 2))) (.neg (.mul (.var 1) (.var 0))))
def ip_id_algR : CE := (.mul (.var 0) (.var 2))

theorem ip_id_alg (I w N : C) : Eqv ((I * (w + N)) + (-((w * I)))) (I * N) := by
  have e : Eqv (ip_id_algL.toC [I, w, N]) (ip_id_algR.toC [I, w, N]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ip_ps_algL : CE := (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
def ip_ps_algR : CE := (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))

theorem ip_ps_alg (F A B : C) : Eqv ((F * A) + (-((F * B)))) (F * (A + (-B))) := by
  have e : Eqv (ip_ps_algL.toC [F, A, B]) (ip_ps_algR.toC [F, A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def bt_ex_algL : CE := (.add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.ofQ 1) (.var 1))))
def bt_ex_algR : CE := (.neg (.mul (.add (.var 0) (.ofQ 1)) (.var 1)))

theorem bt_ex_alg (w U : C) : Eqv ((-((w * U))) + (-(((ofR (R.ofQ 1)) * U)))) (-(((w + (ofR (R.ofQ 1))) * U))) := by
  have e : Eqv (bt_ex_algL.toC [w, U]) (bt_ex_algR.toC [w, U]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def bt_rec_algL : CE := (.mul (.var 0) (.mul (.var 1) (.add (.ofQ 1) (.neg (.var 2)))))
def bt_rec_algR : CE := (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.mul (.var 0) (.var 2)) (.var 1))))

theorem bt_rec_alg (T P E : C) : Eqv (T * (P * ((ofR (R.ofQ 1)) + (-E)))) ((T * P) + (-(((T * E) * P)))) := by
  have e : Eqv (bt_rec_algL.toC [T, P, E]) (bt_rec_algR.toC [T, P, E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def one_mul_eqv'L : CE := (.mul (.ofQ 1) (.var 0))
def one_mul_eqv'R : CE := (.var 0)

theorem one_mul_eqv' (Y : C) : Eqv ((ofR (R.ofQ 1)) * Y) Y := by
  have e : Eqv (one_mul_eqv'L.toC [Y]) (one_mul_eqv'R.toC [Y]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def cz_eqvL : CE := (.var 0)
def cz_eqvR : CE := (.add (.var 0) (.ofQ 0))

theorem cz_eqv (c : C) : Eqv c (c + (ofR (R.ofQ 0))) := by
  have e : Eqv (cz_eqvL.toC [c]) (cz_eqvR.toC [c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def el1_algL : CE := (.neg (.mul (.ofQ 1) (.var 0)))
def el1_algR : CE := (.neg (.var 0))

theorem el1_alg (U : C) : Eqv (-(((ofR (R.ofQ 1)) * U))) (-U) := by
  have e : Eqv (el1_algL.toC [U]) (el1_algR.toC [U]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-- `e_c(u) = e^{−cu}`. -/
abbrev eL (c : C) (u : R) : C := cexp (-(c * ofR u))

/-- `Re c ≥ 1/(d+1)` makes `c` apart from `0`. -/
def apart_of_re {c : C} {d : Nat} (hd : R.Le (R.ofQ (invSucc d)) c.re) : Apart0 c :=
  ⟨d, R.le_trans hd (R.le_trans (R.le_abs_self' _) (abs_re_le c))⟩

/-- `1 − e^{−t⁺}`. -/
abbrev aT (t : R) : C := ofR (R.ofQ 1 + -R.exp (-R.rpos t))

/-- `e^{−wt⁺}`. -/
abbrev eTp (w : C) (t : R) : C := eL w (R.rpos t)

/-- **The Beta integrand** `e^{−wt⁺}(1 − e^{−t⁺})^N`. -/
abbrev bI (w : C) (N : Nat) (t : R) : C := eTp w t * pow (aT t) N

theorem aT_bd (t : R) : R.Le (n1 (aT t)) (R.ofQ (qn 1)) := by
  have e0 := R.exp_nonneg (-R.rpos t)
  have e1 : R.Le (R.exp (-R.rpos t)) (R.ofQ 1) := R.le_of_le_of_eqv (R.exp_mono (R.le_trans
    (R.neg_le_neg (R.rpos_nonneg t)) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun _ => show Q.Eqv (-0) 0 by pring)))) R.exp_zero
  refine R.le_of_eqv_of_le (n1_ofR _) (R.abs_le_of_two ?_ ?_)
  · refine R.le_trans (R.ofQ_le (show Q.Le (-qn 1) 0 by decide)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const 0) (e2 := .add (.const 1) (.neg (.const 1))) fun _ => show Q.Eqv 0 (1 + -1) by pring))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg e1)))
  · exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg e0)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const (qn 1)) fun _ => show Q.Eqv (1 + -0) (qn 1) by decide))

theorem pw_bd (N : Nat) (t : R) : R.Le (n1 (pow (aT t) N)) (R.ofQ (qn 1)) :=
  norm_pow_le_one (R.le_trans (aT_bd t) (R.ofQ_le (by decide))) N

theorem re_shift {w : C} {j : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (c : Nat) :
    R.Le (R.ofQ (invSucc (2 * j + 1))) (w + ofR (R.ofQ (qn c))).re :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * j + 1)))
    (e2 := .add (.const (invSucc (2 * j + 1))) (.const 0)) fun _ =>
      show Q.Eqv (invSucc (2 * j + 1)) (invSucc (2 * j + 1) + 0) by pring)) (R.add_le_add hd (R.ofQ_le (Q.ofNat_nonneg c)))

theorem re_one {w : C} {j : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    R.Le (R.ofQ (invSucc (2 * j + 1))) (w + ofR (R.ofQ 1)).re := re_shift hd 1

theorem re_nonneg_of {w : C} {j : Nat} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) : R.Le (R.ofQ 0) w.re :=
  R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) hd

/-- **`1/(w(w+1)⋯(w+N))`.** -/
def IP {j : Nat} (w : C) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) : Nat → C
  | 0 => invA w (apart_of_re hd)
  | N + 1 => IP w hd N * invA (w + ofR (R.ofQ (qn (N + 1)))) (apart_of_re (re_shift hd (N + 1)))

/-- `N!/(w(w+1)⋯(w+N))`. -/
abbrev Pc {j : Nat} (w : C) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (N : Nat) : C :=
  ofR (R.ofQ (qn (fact N))) * IP w hd N

theorem IP_step {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (N : Nat) :
    Eqv (IP w hd (N + 1) * (w + ofR (R.ofQ (qn (N + 1))))) (IP w hd N) :=
  eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_comm' _ _) (mul_invA _ _)))
    (mul_one_eqv _))

theorem one_eqv_mq1 (w : C) : Eqv (w + ofR (R.ofQ 1)) (w + ofR (R.ofQ (qn (0 + 1)))) :=
  add_respects (eqv_refl _) (ofR_respects' (R.ofQ_eqv (by decide)))

theorem shift1_eqv (w : C) (N : Nat) :
    Eqv ((w + ofR (R.ofQ 1)) + ofR (R.ofQ (qn (N + 1)))) (w + ofR (R.ofQ (qn (N + 1 + 1)))) :=
  ⟨RE.eqv [w.re] (e1 := .add (.add (.var 0) (.const 1)) (.const (qn (N + 1))))
      (e2 := .add (.var 0) (.const (qn (N + 1 + 1)))) fun v => by
        show Q.Eqv (v 0 + 1 + qn (N + 1)) (v 0 + qn (N + 1 + 1))
        generalize v 0 = x; pring,
   RE.eqv [w.im] (e1 := .add (.add (.var 0) (.const 0)) (.const 0)) (e2 := .add (.var 0) (.const 0)) fun v => by
        show Q.Eqv (v 0 + 0 + 0) (v 0 + 0)
        generalize v 0 = x; pring⟩

theorem IP_shift {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    ∀ N, Eqv (IP (w + ofR (R.ofQ 1)) (re_one hd) N) (w * IP w hd (N + 1))
  | 0 => by
    show Eqv (invA (w + ofR (R.ofQ 1)) _) (w * (invA w _ * invA (w + ofR (R.ofQ (qn (0 + 1)))) _))
    exact eqv_trans (inv_resp (one_eqv_mq1 w) _ (apart_of_re (re_shift hd (0 + 1)))) (eqv_symm (eqv_trans
      (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (mul_invA _ _) (eqv_refl _)) (one_mul_eqv' _))))
  | N + 1 => by
    show Eqv (IP (w + ofR (R.ofQ 1)) (re_one hd) N * invA _ _) (w * (IP w hd (N + 1) * invA _ _))
    exact eqv_trans (mul_respects (IP_shift hd N) (inv_resp (shift1_eqv w N) _ _)) (mul_assoc _ _ _)

theorem eL1 (u : R) : Eqv (eL (ofR (R.ofQ 1)) u) (ofR (R.exp (-u))) :=
  eqv_trans (cexp_respects (eqv_trans (el1_alg (ofR u)) ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
    fun _ => show Q.Eqv (-0) 0 by pring⟩)) (cexp_ofR (-u))

theorem eTp_mul (w : C) (t : R) : Eqv (eTp w t * eL (ofR (R.ofQ 1)) (R.rpos t)) (eTp (w + ofR (R.ofQ 1)) t) :=
  eqv_trans (eqv_symm (cexp_add _ _)) (cexp_respects (bt_ex_alg w _))

theorem aT_eqv (t : R) : Eqv (ofR (R.ofQ 1) + -eL (ofR (R.ofQ 1)) (R.rpos t)) (aT t) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (eL1 _)))
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => show Q.Eqv (0 + -0) 0 by pring⟩

/-- **`bI w (N+1) = bI w N − bI (w+1) N`** pointwise. -/
theorem bI_rec_pt (w : C) (N : Nat) (t : R) : Eqv (bI w (N + 1) t) (bI w N t + -bI (w + ofR (R.ofQ 1)) N t) := by
  show Eqv (eTp w t * (pow (aT t) N * aT t)) _
  exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm (aT_eqv t))))
    (eqv_trans (bt_rec_alg _ _ _) (add_respects (eqv_refl _) (neg_respects (mul_respects (eTp_mul w t) (eqv_refl _)))))

theorem eTp_bd {w : C} (hw : R.Le (R.ofQ 0) w.re) (t : R) : R.Le (n1 (eTp w t)) (R.ofQ (qn 2)) := by
  have hre : R.Le ((-(w * ofR (R.rpos t))).re) (R.ofQ 0) := by
    show R.Le (-(w.re * R.rpos t + -(w.im * R.ofQ 0))) _
    exact R.le_trans (R.le_of_eqv (RE.eqv [w.re, w.im, R.rpos t] (e1 := .neg (.add (.mul (.var 0) (.var 2))
      (.neg (.mul (.var 1) (.const 0))))) (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by
        show Q.Eqv (-(v 0 * v 2 + -(v 1 * 0))) (-(v 0 * v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring))
      (R.le_trans (R.neg_le_neg (R.mul_nonneg hw (R.rpos_nonneg t))) (R.le_of_eqv (RE.eqv []
        (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by pring)))
  exact R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2))
    (R.le_of_le_of_eqv (R.exp_mono hre) R.exp_zero))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn 2)) (.const 1)) (e2 := .const (qn 2)) fun _ =>
      show Q.Eqv (qn 2 * 1) (qn 2) by pring)))

end C

end TDLean.PureReal
