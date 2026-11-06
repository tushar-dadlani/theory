/-
  TDLean.PureReal.CGeom -- **H20: the geometric expansion of `1/(w − z)` on the circle, with no axioms at all** (the parts
  of `TDLean.Constructive.CxGeom` the RH chain uses).

  On `γ(t) = z₀ + r e(t)`, `r = 1/(m+1)`, put `b(t) = (m+1) e(−t) = 1/(γ(t) − z₀)` (`C.bt`, `C.ab_one`) and `u = z − z₀`.
  * **`1/(γ − z) = Σ_{n<N} (ub)ⁿ b + (ub)ᴺ/(γ − z)`** (`C.civ_expand`), by `1/(γ − z) = b + ub/(γ − z)` (`C.civ_step`);
  * for `n1 u ≤ r/4`, **`n1 (ub) ≤ 1/2`** (`C.norm_ub`), and `n1 ((ub)ᴺ) ≤ 2^{−N}` (`C.pow_le_qpw`);
  * **`bⁿ⁺¹ γ' = 2πi (m+1)ⁿ e(−nt)`** (`C.bdp`).

  Guards: `TDLean/Audit/PureRealWave58.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFourier
import TDLean.PureReal.CRadius

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def geo1_algL : CE := (.add (.var 0) (.neg (.add (.var 1) (.mul (.mul (.var 2) (.var 1)) (.var 0)))))
def geo1_algR : CE := (.add (.mul (.var 0) (.add (.ofQ 1) (.neg (.mul (.var 3) (.var 1))))) (.mul (.var 1) (.add (.mul (.add (.var 3) (.neg (.var 2))) (.var 0)) (.neg (.ofQ 1)))))

theorem geo1_alg (cv b u a : C) : Eqv (cv + -((b + ((u * b) * cv)))) ((cv * (ofR (R.ofQ 1) + -((a * b)))) + (b * (((a + -u) * cv) + -ofR (R.ofQ 1)))) := by
  have e : Eqv (geo1_algL.toC [cv, b, u, a]) (geo1_algR.toC [cv, b, u, a]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def exp_algL : CE := (.add (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.var 3) (.var 4)))))
def exp_algR : CE := (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul (.mul (.var 1) (.var 3)) (.var 4)))

theorem exp_alg (S P b q cv : C) : Eqv (S + (P * (b + (q * cv)))) ((S + (P * b)) + ((P * q) * cv)) := by
  have e : Eqv (exp_algL.toC [S, P, b, q, cv]) (exp_algR.toC [S, P, b, q, cv]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def r5_algL : CE := (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.var 4))))
def r5_algR : CE := (.mul (.var 3) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 4))))

theorem r5_alg (A E B c F : C) : Eqv ((A * E) * (B * (c * F))) (c * ((A * B) * (E * F))) := by
  have e : Eqv (r5_algL.toC [A, E, B, c, F]) (r5_algR.toC [A, E, B, c, F]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fuxd_algL : CE := (.mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3))
def fuxd_algR : CE := (.mul (.var 1) (.mul (.mul (.var 0) (.var 2)) (.var 3)))

theorem fuxd_alg (F U X D : C) : Eqv ((F * (U * X)) * D) (U * ((F * X) * D)) := by
  have e : Eqv (fuxd_algL.toC [F, U, X, D]) (fuxd_algR.toC [F, U, X, D]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-! ### Powers -/

theorem pow_le_qpw {z : C} {q : Q} (hq : Q.Le 0 q) (hz : R.Le (n1 z) (R.ofQ q)) : ∀ n, R.Le (n1 (pow z n)) (R.ofQ (qpw q n))
  | 0 => R.le_of_eqv n1_ofR_one
  | n + 1 => R.le_trans (n1_mul_le_ofQ (pow_le_qpw hq hz n)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (qpw_nonneg' hq n)) hz)
      (R.le_of_eqv (R.ofQ_mulE _ _)))

theorem pow_ofQ (q : Q) : ∀ n, Eqv (pow (ofR (R.ofQ q)) n) (ofR (R.ofQ (qpw q n)))
  | 0 => eqv_refl _
  | n + 1 => eqv_trans (mul_respects (pow_ofQ q n) (eqv_refl _)) (eqv_trans (ofR_mul _ _) (ofR_respects (R.ofQ_mulE _ _)))

theorem pow_ee (s : R) : ∀ n, Eqv (pow (ee s) n) (ee (R.ofQ (qn n) * s))
  | 0 => eqv_symm (eqv_trans (ee_respects (RE.eqv [s] (e1 := .mul (.const (qn 0)) (.var 0)) (e2 := .const 0) fun v => by
      show Q.Eqv (qn 0 * v 0) 0
      generalize v 0 = a; pring)) ee_zero)
  | n + 1 => eqv_trans (mul_respects (pow_ee s n) (eqv_refl _)) (eqv_trans (ee_add _ _)
      (ee_respects (RE.eqv [s] (e1 := .add (.mul (.const (qn n)) (.var 0)) (.var 0)) (e2 := .mul (.const (qn (n + 1))) (.var 0))
        fun v => by
          show Q.Eqv (qn n * v 0 + v 0) (qn (n + 1) * v 0)
          generalize v 0 = a; pring)))

/-! ### `b = 1/(γ − z₀)` -/

/-- `b(t) = (m+1) e(−t)`. -/
def bt (m : Nat) (t : R) : C := ofR (R.ofQ (qn (m + 1))) * ee (-t)

theorem ab_one (m : Nat) (t : R) : Eqv ((ofR (R.ofQ (rho m)) * ee t) * bt m t) (ofR (R.ofQ 1)) := by
  unfold bt
  refine eqv_trans (pow_step _ _ _ _) (eqv_trans (mul_respects (eqv_trans (ofR_mul _ _)
    (ofR_respects (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (invSucc m * qn (m + 1)) 1 by pring)))))
    (eqv_trans (ee_add _ _) (eqv_trans (ee_respects (RE.eqv [t] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by
      show Q.Eqv (v 0 + -v 0) 0
      generalize v 0 = a; pring)) ee_zero))) (one_mul' _))

theorem n1_bt_le (m : Nat) (t : R) : R.Le (n1 (bt m t)) (R.ofQ (qn (2 * (m + 1)))) :=
  R.le_trans (n1_mul_le_ofQ (n1_ofR_le (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _))))))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (n1_ee_le _)) (R.le_of_eqv (R.eqv_trans (qn_mul_eqv _ _)
      (R.ofQ_eqv (by pring)))))

theorem hz_half {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) :
    R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1))) :=
  R.le_trans hz (R.ofQ_le (Q.invSucc_anti (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right m (by decide : 2 ≤ 4)) 1)
    (Nat.le_add_right _ 2))))

/-- **`n1 (u b) ≤ 1/2`** for `n1 u ≤ r/4`. -/
theorem norm_ub {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) (t : R) :
    R.Le (n1 ((z + -z0) * bt m t)) (R.ofQ (invSucc 1)) :=
  R.le_trans (n1_mul_le_of hz (n1_bt_le m t)) (R.ofQ_le (Q.le_of_eqv (by pring)))

/-! ### The expansion -/

theorem civ_step {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) :
    Eqv (civ z0 m z hz t) (bt m t + ((z + -z0) * bt m t) * civ z0 m z hz t) := by
  have hW : Eqv ((cpath z0 (R.ofQ (rho m)) t + -z) * civ z0 m z hz t) (ofR (R.ofQ 1)) := mul_invA _ _
  have hW' : Eqv ((ofR (R.ofQ (rho m)) * ee t + -(z + -z0)) * civ z0 m z hz t) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_symm (wz_alg' _ _ _)) (eqv_refl _)) hW
  refine eqv_of_n1_sub (R.le_of_eqv (n1_zero_eqv (eqv_trans (geo1_alg _ _ _ (ofR (R.ofQ (rho m)) * ee t)) ?_)))
  exact eqv_trans (add_respects (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects (eqv_refl _)
    (neg_respects (ab_one m t))) (sub_self_zero _))) (mul_zero_c _))
    (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects hW' (eqv_refl _)) (sub_self_zero _))) (mul_zero_c _)))
    (zero_add' _)

/-- **`1/(γ − z) = Σ_{n<N} (ub)ⁿ b + (ub)ᴺ/(γ − z)`.** -/
theorem civ_expand {m : Nat} {z0 z : C} (hz : R.Le (n1 (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) :
    ∀ N, Eqv (civ z0 m z hz t) (esum (fun n => pow ((z + -z0) * bt m t) n * bt m t) N + pow ((z + -z0) * bt m t) N * civ z0 m z hz t)
  | 0 => eqv_symm (eqv_trans (zero_add' _) (one_mul' _))
  | N + 1 => eqv_trans (civ_expand hz t N) (eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (civ_step hz t)))
      (exp_alg _ _ _ _ _))

theorem pow_term (u b : C) (n : Nat) : Eqv (pow (u * b) n * b) (pow u n * (pow b n * b)) :=
  eqv_trans (mul_respects (pow_mul u b n) (eqv_refl _)) (mul_assoc _ _ _)

/-- **`bⁿ⁺¹ γ' = 2πi (m+1)ⁿ e(−nt)`.** -/
theorem bdp (m n : Nat) (t : R) :
    Eqv ((pow (bt m t) n * bt m t) * dpath (R.ofQ (rho m)) t) (c2pi * (ofR (R.ofQ (qpw (qn (m + 1)) n)) * ee (-R.ofQ (qn n) * t))) := by
  have hp : Eqv (pow (bt m t) (n + 1)) (ofR (R.ofQ (qpw (qn (m + 1)) (n + 1))) * ee (R.ofQ (qn (n + 1)) * -t)) :=
    eqv_trans (pow_mul (ofR (R.ofQ (qn (m + 1)))) (ee (-t)) (n + 1)) (mul_respects (pow_ofQ _ _) (pow_ee _ _))
  show Eqv (pow (bt m t) (n + 1) * (ofR (R.ofQ (rho m)) * (c2pi * ee t))) _
  refine eqv_trans (mul_respects hp (eqv_refl _)) (eqv_trans (r5_alg _ _ _ _ _)
    (mul_respects (eqv_refl _) (mul_respects (eqv_trans (ofR_mul _ _) (ofR_respects (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv ?_))))
      (eqv_trans (ee_add _ _) (ee_respects (RE.eqv [t] (e1 := .add (.mul (.const (qn (n + 1))) (.neg (.var 0))) (.var 0))
        (e2 := .mul (.neg (.const (qn n))) (.var 0)) fun v => by
          show Q.Eqv (qn (n + 1) * -v 0 + v 0) (-qn n * v 0)
          generalize v 0 = a; pring))))))
  show Q.Eqv (qpw (qn (m + 1)) n * qn (m + 1) * invSucc m) (qpw (qn (m + 1)) n)
  generalize qpw (qn (m + 1)) n = a; pring

end C

end TDLean.PureReal
