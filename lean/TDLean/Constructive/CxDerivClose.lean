/-
  TDLean.Constructive.CxDerivClose -- **close functions have close derivatives** (W643, Turing's bound TB5, part 30: the
  list-free moment sandwich, transfer estimate).

  For `F`, `P` with derivatives on a rectangle `rB` containing the disc `‖w − x‖ ≤ 4/(m+1)`, if `|F − P| ≤ 1/(K+1)` on
  `‖w − x‖ ≤ 3/(m+1)` then **`|F'(x) − P'(x)| ≤ C_m/(K+1)`** (`Cx.deriv_close`), `C_m = 16(m+1)·3 + 2`. The Cauchy estimate
  of `CxHoloDeriv`: `G = (K+1)(F − P)` is bounded by `1` on the small disc, so its Taylor coefficients satisfy
  `‖aₙ‖ρⁿ ≤ 4` and `G'(x) = S'(0)` is bounded by `C_m` (`Cx.Fd_eq_Sd`, `Cx.psumRho_norm_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPolyMoment
import TDLean.Constructive.CxDeriv2
import TDLean.Constructive.CxIntHolo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The constant of the derivative estimate. -/
abbrev dCst (m : Nat) : Nat := 2 * (1 * 2) * (m + 1) * (2 * 1 + 2) * (2 * 1 + 1) + 2

theorem scale_sub_alg (c A B : Cx) : Eqv (c * A + -(c * B)) (c * (A + -B)) :=
  CE.eqv [c, A, B] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem norm_mq_mul (K : Nat) (X : Cx) : R.Eqv (norm (ofR (R.ofQ (mq (K + 1))) * X)) (R.ofQ (mq (K + 1)) * norm X) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))

theorem div_mq_le {K C : Nat} {X : R} (h : R.Le (R.ofQ (mq (K + 1)) * X) (R.ofQ (mq C))) :
    R.Le X (R.ofQ (mq C * invSucc K)) := by
  have h2 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg K)) h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_))
  · exact RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc K)) (.mul (.const (mq (K + 1))) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring_nf
  · exact RE.eqv [] (e1 := .mul (.const (invSucc K)) (.const (mq C))) (e2 := .const (mq C * invSucc K)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den]; iring_nf

section
variable {rB : Rct} {F F' P P' : Cx → Cx} (hF : HoloR rB F F') (hP : HoloR rB P P') {m : Nat} {x : Cx}
  (hsub : ∀ w, DB x m w → rB.In w)

include hF hP hsub in
/-- **The Cauchy estimate for a difference**: `|F − P| ≤ 1/(K+1)` on `‖w − x‖ ≤ 3/(m+1)` gives
  `|F'(x) − P'(x)| ≤ C_m/(K+1)`. -/
theorem deriv_close {K : Nat} (hcl : ∀ w, DS x m w → R.Le (norm (F w + -P w)) (R.ofQ (invSucc K))) :
    R.Le (norm (F' x + -P' x)) (R.ofQ (mq (dCst m) * invSucc K)) := by
  have hc : R.Le (norm (ofR (R.ofQ (mq (K + 1))))) (R.ofQ (mq (K + 1))) :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))
  -- the local data of `G = (K+1)(F − P)`
  have dF : HasDerivOnD (DB x m) (fun w _ => F w) (fun w _ => F' w) hF.ωd :=
    fun k a b ha hab h => hF.der k a b (hsub a ha) (hsub _ hab) h
  have dP : HasDerivOnD (DB x m) (fun w _ => P w) (fun w _ => P' w) hP.ωd :=
    fun k a b ha hab h => hP.der k a b (hsub a ha) (hsub _ hab) h
  have dG := cmulD (addD dF (negD dP)) (ofR (R.ofQ (mq (K + 1)))) hc
  obtain ⟨ωG, uG⟩ : ∃ ω, UCS rB.In (fun w => ofR (R.ofQ (mq (K + 1))) * (F w + -P w)) ω := ⟨_,
    ucs_mul (ucs_const rB.In (ofR (R.ofQ (mq (K + 1))))) (ucs_add hF.uF (ucs_neg hP.uF)) (fun _ _ => hc)
      (fun z hz => bd_sub (hF.bF z hz) (hP.bF z hz))⟩
  have hBF : ∀ w, DB x m w → R.Le (norm (ofR (R.ofQ (mq (K + 1))) * (F w + -P w))) (R.ofQ (mq ((K + 1) * (hF.B + hP.B)))) :=
    fun w hw => R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hc (bd_sub (hF.bF w (hsub w hw)) (hP.bF w (hsub w hw)))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring_nf)))))
  have hBF' : ∀ w, DB x m w → R.Le (norm (ofR (R.ofQ (mq (K + 1))) * (F' w + -P' w))) (R.ofQ (mq ((K + 1) * (hF.B' + hP.B')))) :=
    fun w hw => R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hc (bd_sub (hF.bF' w (hsub w hw)) (hP.bF' w (hsub w hw)))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring_nf)))))
  have hFB : ∀ w, DS x m w → R.Le (norm (ofR (R.ofQ (mq (K + 1))) * (F w + -P w))) (R.ofQ (mq 1)) := fun w hw =>
    R.le_trans (R.le_of_eqv (norm_mq_mul K _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hcl w hw))
      (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (Q.eqv_trans (me_one K) (by unfold Q.Eqv mq ofInt; decide))))))
  have hFuc : ∀ k a b, DS x m a → DS x m b → R.Le (norm (a + -b)) (R.ofQ (invSucc (ωG k))) →
      R.Le (norm (ofR (R.ofQ (mq (K + 1))) * (F a + -P a) + -(ofR (R.ofQ (mq (K + 1))) * (F b + -P b))))
        (R.ofQ (invSucc k)) :=
    fun k a b ha hb h => uG k a b (hsub a (DS_DB' ha)) (hsub b (DS_DB' hb)) h
  have e := Fd_eq_Sd (F := fun w => ofR (R.ofQ (mq (K + 1))) * (F w + -P w))
    (F' := fun w => ofR (R.ofQ (mq (K + 1))) * (F' w + -P' w)) dG
    (fun e => mul_respects (eqv_refl _) (add_respects (hF.eF e) (neg_respects (hP.eF e))))
    (fun e => mul_respects (eqv_refl _) (add_respects (hF.eF' e) (neg_respects (hP.eF' e))))
    hBF hBF' hFuc hFB (D8_self x m)
  have hb := psumRho_norm_le (rho_d_nonneg (invSucc_nonneg m) 1)
    (dCoeffs_rho (invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho hFuc hFB) 1) (disk_d (hu4 (hz48 (D8_self x m))))
  exact div_mq_le (R.le_trans (R.le_of_eqv (R.eqv_symm (norm_mq_mul K _))) (R.le_trans (R.le_of_eqv (norm_respects e)) hb))

end

end Cx

end TDLean.Constructive
