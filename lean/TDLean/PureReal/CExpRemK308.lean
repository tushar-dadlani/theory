/-
  TDLean.PureReal.CExpRemK308 -- **H209: the exponential series remainder of any order, with no axioms at all** (the parts of
  `TDLean.Constructive.CxExpRemK` the height-308 chain uses): `‖S_{N+K+1}(w) − S_K(w)‖ ≤ ‖w‖^{K+1} Σ_{k ≤ N} ‖w‖ᵏ/k!`
  (`C.psumN_remK`) and `‖e^w − Σ_{k ≤ K} wᵏ/k!‖ ≤ ‖w‖^{K+1} e^{‖w‖}` (`C.exp_remK`).

  Guards: `TDLean/Audit/PureRealWave249.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CStirPhase308
import TDLean.PureReal.CZetaDeriv
import TDLean.PureReal.CZetaCont
import TDLean.PureReal.CLog1p
import TDLean.PureReal.CExpSeries
import TDLean.PureReal.CPoly
import TDLean.PureReal.CFdPoint

set_option Elab.async false


namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

theorem tm_antiK {a : Nat} : ∀ {b : Nat}, a ≤ b → Q.Le (tm (qn 1) b) (tm (qn 1) a) := by
  intro b h
  induction h with
  | refl => exact Q.le_refl _
  | step _ ih => exact Q.le_trans (tm_succ_le _) ih

theorem tm_le_oneK (k : Nat) : Q.Le (tm (qn 1) k) 1 := tm_antiK (Nat.zero_le k)

/-- `‖S_{N+K+1}(w) − S_K(w)‖ ≤ ‖w‖^{K+1} Σ_{k ≤ N} ‖w‖ᵏ/k!`. -/
theorem psumN_remK (w : C) (K : Nat) : ∀ N,
    R.Le (n1 (psumN ecoef w (N + (K + 1)) + -psumN ecoef w K)) (R.pw (n1 w) (K + 1) * R.esum (n1 w) N)
  | 0 => by
    have hx := n1_nonneg w
    rw [Nat.zero_add]
    refine R.le_of_eqv_of_le (n1_respects (sub_top_alg _ _)) (R.le_trans (n1_eterm_le w (K + 1)) ?_)
    change R.Le _ (R.pw (n1 w) (K + 1) * (R.ofQ (tm (qn 1) 0) * R.ofQ 1))
    refine R.le_trans (R.mul_le_mul_right_r (R.ofQ_le (tm_le_oneK (K + 1))) (R.pw_nonneg hx _)) (R.le_of_eqv ?_)
    exact RE.eqv [R.pw (n1 w) (K + 1)] (e1 := .mul (.const 1) (.var 0))
      (e2 := .mul (.var 0) (.mul (.const 1) (.const 1))) fun v => show Q.Eqv (1 * v 0) (v 0 * (1 * 1)) by pring
  | N + 1 => by
    have hx := n1_nonneg w
    have ih := psumN_remK w K N
    rw [show N + 1 + (K + 1) = N + (K + 1) + 1 from Nat.succ_add N (K + 1)]
    refine R.le_of_eqv_of_le (n1_respects (psum_step_eqv _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add ih (n1_eterm_le w (N + (K + 1) + 1))) ?_))
    have hpa := R.pw_add (n1 w) (K + 1) (N + 1)
    rw [show K + 1 + (N + 1) = N + (K + 1) + 1 from congrArg Nat.succ (Nat.add_comm (K + 1) N)] at hpa
    change R.Le _ (R.pw (n1 w) (K + 1) * (R.esum (n1 w) N + R.ofQ (tm (qn 1) (N + 1)) * R.pw (n1 w) (N + 1)))
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_right_r (R.ofQ_le (tm_antiK
      (Nat.succ_le_succ (Nat.le_add_right N (K + 1))))) (R.pw_nonneg hx _))
      (R.mul_le_mul_left (R.ofQ_le (tm_nonneg 1 _)) (R.le_of_eqv hpa)))) (R.le_of_eqv ?_)
    exact RE.eqv [R.pw (n1 w) (K + 1), R.esum (n1 w) N, R.pw (n1 w) (N + 1)]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const (tm (qn 1) (N + 1))) (.mul (.var 0) (.var 2))))
      (e2 := .mul (.var 0) (.add (.var 1) (.mul (.const (tm (qn 1) (N + 1))) (.var 2)))) fun v => by
        show Q.Eqv (((v 0) * (v 1)) + ((tm (qn 1) (N + 1)) * ((v 0) * (v 2)))) ((v 0) * ((v 1) + ((tm (qn 1) (N + 1)) * (v 2))))
        generalize v 0 = v0; generalize v 1 = v1; generalize v 2 = v2; generalize tm (qn 1) (N + 1) = T; pring

/-- **`‖e^w − Σ_{k ≤ K} wᵏ/k!‖ ≤ ‖w‖^{K+1} e^{‖w‖}`.** -/
theorem exp_remK (w : C) (K : Nat) :
    R.Le (n1 (cexp w + -psumN ecoef w K)) (R.pw (n1 w) (K + 1) * R.exp (n1 w)) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := psum_spec ecoef_exp w k (psumμ 1 (cxM w) k + (K + 1)) (Nat.le_add_right _ _)
  have hr := psumN_remK w K (psumμ 1 (cxM w) k)
  have hle := R.esum_le_exp (n1_nonneg w) (psumμ 1 (cxM w) k)
  have hp := R.pw_nonneg (n1_nonneg w) (K + 1)
  have hE := exp_eqv_expS w
  unfold expS at hE
  generalize psumN ecoef w (psumμ 1 (cxM w) k + (K + 1)) = S at e hr
  generalize psum ecoef 1 ecoef_exp w = E at e hE
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects hE (eqv_refl _))
    (er3_lim_alg E S _))) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_of_eqv_of_le (n1_neg _) e) (R.le_trans hr (R.mul_le_mul_left hp hle))) ?_))
  exact R.le_of_eqv (RE.eqv [R.pw (n1 w) (K + 1) * R.exp (n1 w)]
    (e1 := .add (.const (invSucc k + invSucc k)) (.var 0))
    (e2 := .add (.var 0) (.const (qn 2 * invSucc k))) fun v => by
      show Q.Eqv ((invSucc k + invSucc k) + (v 0)) ((v 0) + (qn 2 * invSucc k)); generalize v 0 = v0; pring)

end C

end TDLean.PureReal
