/-
  TDLean.Constructive.CxExpRemK -- **the exponential series remainder of any order**, toward continuing `ζ`
  to `Re s > −3` by Euler–Maclaurin.

  `‖e^w − Σ_{k ≤ K} wᵏ/k!‖ ≤ ‖w‖^{K+1} e^{‖w‖}` (`Cx.exp_remK`) and, keeping the factorial,
  `≤ ‖w‖^{K+1}/(K+1)! · e^{‖w‖}` (`Cx.exp_remKs`, via `1/(a+b)! ≤ 1/(a!b!)`, `Cx.tm_add_le`), generalising the orders `1` and `2`
  (`Cx.exp_rem_sharp`, `Cx.exp_rem3`): the partial sums differ from the order-`K` polynomial by
  `‖w‖^{K+1} Σ_{k ≤ N} ‖w‖ᵏ/k!` (`Cx.psumN_remK`), and `Σ ‖w‖ᵏ/k! ≤ e^{‖w‖}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNTLog
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem tm_anti {a : Nat} : ∀ {b : Nat}, a ≤ b → Q.Le (tm (mq 1) b) (tm (mq 1) a)
  | b, h => by
    induction b with
    | zero => have : a = 0 := by omega
              subst this; exact Q.le_refl _
    | succ b ih =>
      rcases Nat.lt_or_ge b a with hb | hb
      · have : a = b + 1 := by omega
        subst this; exact Q.le_refl _
      · exact Q.le_trans (tm_succ_le b) (ih hb)

theorem tm_le_one (k : Nat) : Q.Le (tm (mq 1) k) 1 := tm_anti (Nat.zero_le k)

theorem sub_top_alg (S t : Cx) : Eqv ((S + t) + -S) t :=
  ⟨RE.eqv [S.re, t.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qringc,
   RE.eqv [S.im, t.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qringc⟩

/-- `‖S_{N+K+1}(w) − S_K(w)‖ ≤ ‖w‖^{K+1} Σ_{k ≤ N} ‖w‖ᵏ/k!`. -/
theorem psumN_remK (w : Cx) (K : Nat) : ∀ N,
    R.Le (norm (psumN ecoef w (N + (K + 1)) + -psumN ecoef w K)) (R.pw (norm w) (K + 1) * R.esum (norm w) N)
  | 0 => by
    have hx := norm_nonneg w
    rw [Nat.zero_add]
    refine R.le_of_eqv_of_le (norm_respects (sub_top_alg _ _)) (R.le_trans (norm_eterm_le w (K + 1)) ?_)
    change R.Le _ (R.pw (norm w) (K + 1) * (R.ofQ (tm (mq 1) 0) * R.ofQ 1))
    refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (tm_le_one (K + 1))) (R.pw_nonneg hx _)) (R.le_of_eqv ?_)
    exact RE.eqv [R.pw (norm w) (K + 1)] (e1 := .mul (.const 1) (.var 0))
      (e2 := .mul (.var 0) (.mul (.const (tm (mq 1) 0)) (.const 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv tm; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  | N + 1 => by
    have hx := norm_nonneg w
    have ih := psumN_remK w K N
    rw [show N + 1 + (K + 1) = N + (K + 1) + 1 by omega]
    refine R.le_of_eqv_of_le (norm_respects (psum_step_eqv _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add ih (norm_eterm_le w (N + (K + 1) + 1))) ?_))
    have hpa := R.pw_add (norm w) (K + 1) (N + 1)
    rw [show K + 1 + (N + 1) = N + (K + 1) + 1 by omega] at hpa
    change R.Le _ (R.pw (norm w) (K + 1) * (R.esum (norm w) N + R.ofQ (tm (mq 1) (N + 1)) * R.pw (norm w) (N + 1)))
    have hp1 := R.pw_nonneg hx (K + 1)
    have hp2 := R.pw_nonneg hx (N + 1)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (tm_anti (show N + 1 ≤ N + (K + 1) + 1 by omega)))
      (R.pw_nonneg hx _)) (R.mul_le_mul_left' (R.ofQ_le (tm_nonneg 1 _)) (R.le_of_eqv hpa)))) (R.le_of_eqv ?_)
    exact RE.eqv [R.pw (norm w) (K + 1), R.esum (norm w) N, R.pw (norm w) (N + 1)]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const (tm (mq 1) (N + 1))) (.mul (.var 0) (.var 2))))
      (e2 := .mul (.var 0) (.add (.var 1) (.mul (.const (tm (mq 1) (N + 1))) (.var 2)))) fun v => by qringc

/-- **`‖e^w − Σ_{k ≤ K} wᵏ/k!‖ ≤ ‖w‖^{K+1} e^{‖w‖}`.** -/
theorem exp_remK (w : Cx) (K : Nat) :
    R.Le (norm (exp w + -psumN ecoef w K)) (R.pw (norm w) (K + 1) * R.exp (norm w)) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := psum_spec ecoef_exp w k (psumμ 1 (cxM w) k + (K + 1)) (Nat.le_add_right _ _)
  have hr := psumN_remK w K (psumμ 1 (cxM w) k)
  have hle := R.esum_le_exp (norm_nonneg w) (psumμ 1 (cxM w) k)
  have hp := R.pw_nonneg (norm_nonneg w) (K + 1)
  have hE := exp_eqv_expS w
  unfold expS at hE
  generalize psumN ecoef w (psumμ 1 (cxM w) k + (K + 1)) = S at e hr
  generalize psum ecoef 1 ecoef_exp w = E at e hE
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects hE (eqv_refl _))
    (er3_lim_alg E S _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) e) (R.le_trans hr (R.mul_le_mul_left' hp hle))) ?_))
  exact R.le_of_eqv (RE.eqv [R.pw (norm w) (K + 1) * R.exp (norm w)]
    (e1 := .add (.const (invSucc k + invSucc k)) (.var 0))
    (e2 := .add (.var 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize v 0 = u
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring))

/-- `1/(a+b)! ≤ 1/(a! b!)`. -/
theorem tm_add_le (a : Nat) : ∀ b, Q.Le (tm (mq 1) (a + b)) (tm (mq 1) a * tm (mq 1) b)
  | 0 => Q.le_of_le_of_eqv (Q.le_refl _) (by unfold Q.Eqv tm; simp only [Nat.add_zero, mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
  | b + 1 => by
    have ih := tm_add_le a b
    have h0 := tm_nonneg 1 (a + b)
    have hm : Q.Le 0 (mq 1) := ofInt_nonneg _
    change Q.Le (tm (mq 1) (a + b) * mq 1 * invSucc (a + b)) (tm (mq 1) a * (tm (mq 1) b * mq 1 * invSucc b))
    refine Q.le_trans (Q.mul_le_mul (Q.mul_nonneg h0 hm) (Q.mul_le_mul h0 ih hm (Q.le_refl _)) (invSucc_nonneg _)
      (invSucc_anti (Nat.le_add_left b a))) (Q.le_of_le_of_eqv (Q.le_refl _) ?_)
    unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

/-- `‖S_{N+K+1}(w) − S_K(w)‖ ≤ ‖w‖^{K+1}/(K+1)! · Σ_{k ≤ N} ‖w‖ᵏ/k!`. -/
theorem psumN_remKs (w : Cx) (K : Nat) : ∀ N,
    R.Le (norm (psumN ecoef w (N + (K + 1)) + -psumN ecoef w K))
      (R.ofQ (tm (mq 1) (K + 1)) * (R.pw (norm w) (K + 1) * R.esum (norm w) N))
  | 0 => by
    rw [Nat.zero_add]
    refine R.le_of_eqv_of_le (norm_respects (sub_top_alg _ _)) (R.le_trans (norm_eterm_le w (K + 1)) (R.le_of_eqv ?_))
    change R.Eqv _ (R.ofQ (tm (mq 1) (K + 1)) * (R.pw (norm w) (K + 1) * (R.ofQ (tm (mq 1) 0) * R.ofQ 1)))
    exact RE.eqv [R.pw (norm w) (K + 1)] (e1 := .mul (.const (tm (mq 1) (K + 1))) (.var 0))
      (e2 := .mul (.const (tm (mq 1) (K + 1))) (.mul (.var 0) (.mul (.const (tm (mq 1) 0)) (.const 1)))) fun v => by
        simp only [RE.ev]; generalize tm (mq 1) (K + 1) = T; unfold Q.Eqv tm; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  | N + 1 => by
    have hx := norm_nonneg w
    have ih := psumN_remKs w K N
    rw [show N + 1 + (K + 1) = N + (K + 1) + 1 by omega]
    refine R.le_of_eqv_of_le (norm_respects (psum_step_eqv _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add ih (norm_eterm_le w (N + (K + 1) + 1))) ?_))
    have hpa := R.pw_add (norm w) (K + 1) (N + 1)
    rw [show K + 1 + (N + 1) = N + (K + 1) + 1 by omega] at hpa
    have htm := tm_add_le (K + 1) (N + 1)
    rw [show K + 1 + (N + 1) = N + (K + 1) + 1 by omega] at htm
    change R.Le _ (R.ofQ (tm (mq 1) (K + 1)) * (R.pw (norm w) (K + 1) *
      (R.esum (norm w) N + R.ofQ (tm (mq 1) (N + 1)) * R.pw (norm w) (N + 1))))
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le htm)
      (R.pw_nonneg hx _)) (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (tm_nonneg 1 _) (tm_nonneg 1 _))) (R.le_of_eqv hpa))))
      (R.le_of_eqv ?_)
    exact RE.eqv [R.pw (norm w) (K + 1), R.esum (norm w) N, R.pw (norm w) (N + 1)]
      (e1 := .add (.mul (.const (tm (mq 1) (K + 1))) (.mul (.var 0) (.var 1)))
        (.mul (.const (tm (mq 1) (K + 1) * tm (mq 1) (N + 1))) (.mul (.var 0) (.var 2))))
      (e2 := .mul (.const (tm (mq 1) (K + 1))) (.mul (.var 0) (.add (.var 1) (.mul (.const (tm (mq 1) (N + 1))) (.var 2)))))
      fun v => by qringc

/-- **`‖e^w − Σ_{k ≤ K} wᵏ/k!‖ ≤ ‖w‖^{K+1}/(K+1)! · e^{‖w‖}`.** -/
theorem exp_remKs (w : Cx) (K : Nat) :
    R.Le (norm (exp w + -psumN ecoef w K)) (R.ofQ (tm (mq 1) (K + 1)) * (R.pw (norm w) (K + 1) * R.exp (norm w))) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := psum_spec ecoef_exp w k (psumμ 1 (cxM w) k + (K + 1)) (Nat.le_add_right _ _)
  have hr := psumN_remKs w K (psumμ 1 (cxM w) k)
  have hle := R.esum_le_exp (norm_nonneg w) (psumμ 1 (cxM w) k)
  have hp := R.mul_nonneg (R.ofQ_le (tm_nonneg 1 (K + 1))) (R.pw_nonneg (norm_nonneg w) (K + 1))
  have hE := exp_eqv_expS w
  unfold expS at hE
  generalize psumN ecoef w (psumμ 1 (cxM w) k + (K + 1)) = S at e hr
  generalize psum ecoef 1 ecoef_exp w = E at e hE
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects hE (eqv_refl _))
    (er3_lim_alg E S _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) e) (R.le_trans hr (R.le_of_eqv_of_le (RE.eqv [R.ofQ (tm (mq 1) (K + 1)),
        R.pw (norm w) (K + 1), R.esum (norm w) (psumμ 1 (cxM w) k)] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qringc) (R.le_trans (R.mul_le_mul_left' hp hle)
          (R.le_of_eqv (RE.eqv [R.ofQ (tm (mq 1) (K + 1)), R.pw (norm w) (K + 1), R.exp (norm w)]
            (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qringc)))))) ?_))
  exact R.le_of_eqv (RE.eqv [R.ofQ (tm (mq 1) (K + 1)) * (R.pw (norm w) (K + 1) * R.exp (norm w))]
    (e1 := .add (.const (invSucc k + invSucc k)) (.var 0))
    (e2 := .add (.var 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize v 0 = u
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring))

end Cx

end TDLean.Constructive
