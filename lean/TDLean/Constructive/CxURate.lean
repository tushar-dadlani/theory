/-
  TDLean.Constructive.CxURate -- **W375a: `|ψ₁(X) − X²/2| ≤ X² · E_U(T, j)` on the contour of width `c/log T`**.

  The W303a collapse (`Cx.psi1_param`) redone for `Cx.psi1_boundU`: on the left side `Re s = 1 − δ/2`,
  `δ = Cx.udT P T = δ_U(T+3)`, `X^{1−δ/2} ≤ X/(T+2)³` once `6·den(δ)·log(T+2) ≤ log X` (`Cx.xs_leU`); so
  **`|ψ₁(X) − X²/2| ≤ X² (32 e S(j)(T+2) + 16 e (QB_U+1) + 32 (QB_U + 2E + 2)) / (T+2)²`** (`Cx.psi1_paramU`).
  Since `den δ_U = O(log T)` (against `O(log⁹ T)` for the log⁹ region) the condition is `log T ≪ √log X`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxUPsi1
import TDLean.Constructive.CxPNTRate

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx


/-- **`X^{1−δ/2} ≤ X/(T+2)³`** on the left side, once `6·den(δ)·log(T+2) ≤ log X`. -/
theorem xs_leU {N : Nat} {P : UPar} {T : Nat} (hL : R.Le (R.ofQ (mq (6 * (udT P T).den)) * R.lnat (T + 1)) (R.lnat N)) :
    R.Le (R.exp (R.ofQ (1 + -(invSucc 1 * udT P T)) * R.lnat N))
      (R.ofQ (mq (N + 1) * (invSucc (T + 1) * (invSucc (T + 1) * invSucc (T + 1))))) := by
  have hn := udT_num P T
  generalize udT P T = δ at hL hn ⊢
  have h3 := xs_gen hn (R.lnat_nonneg (T + 1)) hL
  have e : R.Eqv (R.ofQ (1 + -(invSucc 1 * δ)) * R.lnat N) (R.lnat N + -(R.ofQ (invSucc 1 * δ) * R.lnat N)) :=
    RE.eqv [R.lnat N] (e1 := .mul (.const (1 + -(invSucc 1 * δ))) (.var 0))
      (e2 := .add (.var 0) (.neg (.mul (.const (invSucc 1 * δ)) (.var 0)))) fun v => by qrpr
  have e3 : R.Eqv (-(R.ofQ (mq 3) * R.lnat (T + 1))) (-R.lnat (T + 1) + (-R.lnat (T + 1) + -R.lnat (T + 1))) :=
    RE.eqv [R.lnat (T + 1)] (e1 := .neg (.mul (.const (mq 3)) (.var 0)))
      (e2 := .add (.neg (.var 0)) (.add (.neg (.var 0)) (.neg (.var 0)))) fun v => by qrpr
  have u := R.exp_neg_lnat (T + 1)
  refine R.le_of_eqv_of_le (R.exp_respects e) (R.le_trans (R.exp_mono (R.add_le_add (R.le_refl _) (R.neg_le_neg h3)))
    (R.le_of_eqv ?_))
  refine R.eqv_trans (R.exp_respects (R.add_respects (R.eqv_refl _) e3)) (R.eqv_trans (R.exp_add _ _)
    (R.eqv_trans (R.mul_respects (R.exp_lnat N) (R.eqv_trans (R.exp_add _ _) (R.mul_respects u
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects u u))))) ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (N + 1))) (.mul (.const (invSucc (T + 1)))
      (.mul (.const (invSucc (T + 1))) (.const (invSucc (T + 1))))))
    (e2 := .const (mq (N + 1) * (invSucc (T + 1) * (invSucc (T + 1) * invSucc (T + 1))))) fun _ => Q.eqv_refl _

/-! ### The bound collapsed to one rational -/

/-- **The error factor** `E(T, j)`. -/
abbrev EbdU (P : UPar) (T j : Nat) : Q := EbdG eN1 (QBU P T) (pE1U P T j) j T

theorem ehBU_le {N j : Nat} (P : UPar) (T : Nat) (hj : R.Le (R.lnat N) (R.ofQ (mq (j + 1)))) :
    R.Le (ehBU N P T j) (R.ofQ ((mq (QBU P T) + 1) * (mq (N + 1) * (mq 2 * (mq (N + 1) * mq eN1)) *
      ((mq 2 * invSucc (T + 1)) * (mq 2 * invSucc (T + 1)))))) := by
  have hw : R.Eqv (R.ofQ (tw T)) (R.ofQ (mq 2 * invSucc (T + 1))) := R.ofQ_eqv (tw_eqv T)
  have hf : R.Le (R.ofQ (mq (QBU P T)) + R.ofQ (tw T)) (R.ofQ (mq (QBU P T) + 1)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (tw_le_one T))) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq (QBU P T))) (.const 1)) (e2 := .const (mq (QBU P T) + 1)) fun _ => Q.eqv_refl _))
  have hk0 : R.Le (R.ofQ 0) (R.ofQ (tw T) * R.ofQ (tw T)) :=
    R.mul_nonneg (R.ofQ_le (tw_nonneg T)) (R.ofQ_le (tw_nonneg T))
  have hg : R.Le (gzB N (cj j) (R.ofQ (tw T) * R.ofQ (tw T)))
      (R.ofQ (mq (N + 1)) * (R.ofQ (mq 2) * R.ofQ (mq (N + 1) * mq eN1)) *
        (R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq 2 * invSucc (T + 1)))) :=
    R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.mul_le_mul_ofQ (ofInt_nonneg 2) (xc_le hj))) hk0)
      (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects hw hw)))
  refine R.le_trans (rmul_le2 hf hg (R.ofQ_le (Q.add_nonneg (ofInt_nonneg _) (by decide)))
    (gzB_nonneg N _ hk0)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (QBU P T) + 1)) (.mul (.mul (.const (mq (N + 1)))
      (.mul (.const (mq 2)) (.const (mq (N + 1) * mq eN1))))
      (.mul (.const (mq 2 * invSucc (T + 1))) (.const (mq 2 * invSucc (T + 1))))))
    (e2 := .const ((mq (QBU P T) + 1) * (mq (N + 1) * (mq 2 * (mq (N + 1) * mq eN1)) *
      ((mq 2 * invSucc (T + 1)) * (mq 2 * invSucc (T + 1)))))) fun _ => Q.eqv_refl _

theorem evBU_le {N j : Nat} (P : UPar) {T : Nat} (hL : R.Le (R.ofQ (mq (6 * (udT P T).den)) * R.lnat (T + 1)) (R.lnat N)) :
    R.Le (evBU N P T j) (R.ofQ ((mq (QBU P T) + mq (2 * (pE1U P T j + 1))) *
      (mq (N + 1) * (mq 2 * (mq (N + 1) * (invSucc (T + 1) * (invSucc (T + 1) * invSucc (T + 1))))) *
        (mq (2 * (1 + 1)) * mq (2 * (1 + 1)))))) := by
  have hk0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * (1 + 1))) * R.ofQ (mq (2 * (1 + 1)))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))
  have hg := R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (ofInt_nonneg (N + 1)) (R.mul_le_mul_ofQ (ofInt_nonneg 2) (xs_leU hL))) hk0
  have hf : R.Le (R.ofQ (mq (QBU P T)) + R.ofQ (mq (2 * (pE1U P T j + 1)))) (R.ofQ (mq (QBU P T) + mq (2 * (pE1U P T j + 1)))) :=
    R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (QBU P T))) (.const (mq (2 * (pE1U P T j + 1)))))
      (e2 := .const (mq (QBU P T) + mq (2 * (pE1U P T j + 1)))) fun _ => Q.eqv_refl _)
  refine R.le_trans (rmul_le2 hf hg (R.ofQ_le (Q.add_nonneg (ofInt_nonneg _) (ofInt_nonneg _)))
    (gzB_nonneg N _ hk0)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (QBU P T) + mq (2 * (pE1U P T j + 1)))) (.mul (.mul (.const (mq (N + 1)))
      (.mul (.const (mq 2)) (.const (mq (N + 1) * (invSucc (T + 1) * (invSucc (T + 1) * invSucc (T + 1)))))))
      (.mul (.const (mq (2 * (1 + 1)))) (.const (mq (2 * (1 + 1)))))))
    (e2 := .const ((mq (QBU P T) + mq (2 * (pE1U P T j + 1))) *
      (mq (N + 1) * (mq 2 * (mq (N + 1) * (invSucc (T + 1) * (invSucc (T + 1) * invSucc (T + 1))))) *
        (mq (2 * (1 + 1)) * mq (2 * (1 + 1)))))) fun _ => Q.eqv_refl _

/-- **`|ψ₁(X) − X²/2| ≤ X² E(T, j)`** (`X = N + 1`), once `log X ≤ j + 1` and `6·den(δ_T)·log(T+2) ≤ log X`. -/
theorem psi1_paramU {N j : Nat} (P : UPar) {T : Nat} (hj : R.Le (R.lnat N) (R.ofQ (mq (j + 1))))
    (hL : R.Le (R.ofQ (mq (6 * (udT P T).den)) * R.lnat (T + 1)) (R.lnat N)) :
    R.Le (R.abs (psi1 N + -R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)))
      (R.ofQ (mq (N + 1) * mq (N + 1) * EbdU P T j)) := by
  have b := psi1_boundU N j P T
  have t := tot_le (ofInt_nonneg (2 * T + 4)) (pB_le T hj) (ehBU_le P T hj) (evBU_le (j := j) P hL)
  refine quarter_le (R.le_trans (c2pi_norm_ge _) (R.le_of_eqv_of_le (norm_respects (eqv_symm (c2pi_sub _ _)))
    (R.le_trans b (R.le_of_le_of_eqv t (R.ofQ_eqv (prate_q (N + 1) eN1 (QBU P T) (pE1U P T j) j T))))))

end Cx

end TDLean.Constructive
