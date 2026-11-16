/-
  TDLean.PureReal.CDerivClose308 -- **H324: close functions have close derivatives, with no axioms at all** (the parts of `TDLean.Constructive.CxDerivClose` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave424.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTuringInst308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-- The constant of the derivative estimate. -/
abbrev dCst (m : Nat) : Nat := 2 * (1 * 2) * (m + 1) * (2 * 1 + 2) * (2 * 1 + 1) + 2

theorem scale_sub_alg (c A B : C) : Eqv (c * A + -(c * B)) (c * (A + -B)) :=
  CE.eqvQ [c, A, B] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (by decide +kernel) (by decide +kernel)

theorem norm_mq_mul (K : Nat) (X : C) : R.Eqv (n1 (ofR (R.ofQ (qn (K + 1))) * X)) (R.ofQ (qn (K + 1)) * n1 X) :=
  R.eqv_trans (norm_ofR_mulE _ _) (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _))) (R.eqv_refl _))

theorem cdc_re1 (v0 : Q) (K : Nat) :
    Q.Eqv (v0) ((invSucc K) * ((qn (K + 1)) * (v0))) := by pring

theorem cdc_re2  (K C : Nat) :
    Q.Eqv ((invSucc K) * (qn C)) (qn C * invSucc K) := by pring

theorem div_mq_le {K C : Nat} {X : R} (h : R.Le (R.ofQ (qn (K + 1)) * X) (R.ofQ (qn C))) :
    R.Le X (R.ofQ (qn C * invSucc K)) := by
  have h2 := R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg K)) h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_))
  · exact RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc K)) (.mul (.const (qn (K + 1))) (.var 0))) fun v => cdc_re1 (v 0) K
  · exact RE.eqv [] (e1 := .mul (.const (invSucc K)) (.const (qn C))) (e2 := .const (qn C * invSucc K)) fun v => cdc_re2 K C

section
variable {rB : Rct} {F F' P P' : C → C} (hF : HoloR rB F F') (hP : HoloR rB P P') {m : Nat} {x : C}
  (hsub : ∀ w, DB x m w → rB.In w)

include hF hP hsub in
/-- **The Cauchy estimate for a difference**: `|F − P| ≤ 1/(K+1)` on `‖w − x‖ ≤ 3/(m+1)` gives
  `|F'(x) − P'(x)| ≤ C_m/(K+1)`. -/
theorem deriv_close {K : Nat} (hcl : ∀ w, DS x m w → R.Le (n1 (F w + -P w)) (R.ofQ (invSucc K))) :
    R.Le (n1 (F' x + -P' x)) (R.ofQ (qn (dCst m) * invSucc K)) := by
  have hc : R.Le (n1 (ofR (R.ofQ (qn (K + 1))))) (R.ofQ (qn (K + 1))) :=
    R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _))))
  -- the local data of `G = (K+1)(F − P)`
  have dF : HasDerivOnD (DB x m) (fun w _ => F w) (fun w _ => F' w) hF.ωd :=
    fun k a b ha hab h => hF.der k a b (hsub a ha) (hsub _ hab) h
  have dP : HasDerivOnD (DB x m) (fun w _ => P w) (fun w _ => P' w) hP.ωd :=
    fun k a b ha hab h => hP.der k a b (hsub a ha) (hsub _ hab) h
  have dG := cmulD (addD dF (negD dP)) (ofR (R.ofQ (qn (K + 1)))) hc
  obtain ⟨ωG, uG⟩ : ∃ ω, UCS rB.In (fun w => ofR (R.ofQ (qn (K + 1))) * (F w + -P w)) ω := ⟨_,
    ucs_mul (ucs_const rB.In (ofR (R.ofQ (qn (K + 1))))) (ucs_add hF.uF (ucs_neg hP.uF)) (fun _ _ => hc)
      (fun z hz => bd_sub (hF.bF z hz) (hP.bF z hz))⟩
  have hBF : ∀ w, DB x m w → R.Le (n1 (ofR (R.ofQ (qn (K + 1))) * (F w + -P w))) (R.ofQ (qn ((K + 1) * (hF.B + hP.B)))) :=
    fun w hw => R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hc (bd_sub (hF.bF w (hsub w hw)) (hP.bF w (hsub w hw)))
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (Q.qn_mul _ _)))))
  have hBF' : ∀ w, DB x m w → R.Le (n1 (ofR (R.ofQ (qn (K + 1))) * (F' w + -P' w))) (R.ofQ (qn ((K + 1) * (hF.B' + hP.B')))) :=
    fun w hw => R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hc (bd_sub (hF.bF' w (hsub w hw)) (hP.bF' w (hsub w hw)))
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (Q.qn_mul _ _)))))
  have hFB : ∀ w, DS x m w → R.Le (n1 (ofR (R.ofQ (qn (K + 1))) * (F w + -P w))) (R.ofQ (qn 1)) := fun w hw =>
    R.le_trans (R.le_of_eqv (norm_mq_mul K _)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (hcl w hw))
      (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (Q.eqv_trans' (me_one K) (by decide))))))
  have hFuc : ∀ k a b, DS x m a → DS x m b → R.Le (n1 (a + -b)) (R.ofQ (invSucc (ωG k))) →
      R.Le (n1 (ofR (R.ofQ (qn (K + 1))) * (F a + -P a) + -(ofR (R.ofQ (qn (K + 1))) * (F b + -P b))))
        (R.ofQ (invSucc k)) :=
    fun k a b ha hb h => uG k a b (hsub a (DS_DB' ha)) (hsub b (DS_DB' hb)) h
  have e := Fd_eq_Sd (F := fun w => ofR (R.ofQ (qn (K + 1))) * (F w + -P w))
    (F' := fun w => ofR (R.ofQ (qn (K + 1))) * (F' w + -P' w)) dG
    (fun e => mul_respects (eqv_refl _) (add_respects (hF.eF e) (neg_respects (hP.eF e))))
    (fun e => mul_respects (eqv_refl _) (add_respects (hF.eF' e) (neg_respects (hP.eF' e))))
    hBF hBF' hFuc hFB (D8_self x m)
  have hb := psumRho_norm_le (rho_d_nonneg (Q.invSucc_nonneg m) 1)
    (dCoeffs_rho (Q.invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho hFuc hFB) 1) (disk_d (hu4 (hz48 (D8_self x m))))
  exact div_mq_le (R.le_trans (R.le_of_eqv (R.eqv_symm (norm_mq_mul K _))) (R.le_trans (R.le_of_eqv (n1_respects e)) hb))

end

end C

end TDLean.PureReal
