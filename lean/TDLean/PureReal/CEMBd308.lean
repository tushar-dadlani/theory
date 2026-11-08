/-
  TDLean.PureReal.CEMBd308 -- **H216: a bound on the sharp Euler-Maclaurin zeta, with no axioms at all** (the parts of
  `TDLean.Constructive.CxEMBd` the height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave256.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEMAgree308

set_option Elab.async false


namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-- **`‖(n+1)^{−u}‖ ≤ 2 (n+1)⁴`** for `Re u ≥ −4`. -/
theorem bd_re1  :
    Q.Eqv (-(-(qn 4))) (qn 4) := by pring

theorem npow_poly4 {u : C} (hu : R.Le (-(R.ofQ (qn 4))) u.re) (n : Nat) :
    R.Le (n1 (npowN u n)) (R.ofQ (qn 2) * R.ofQ (qn ((n + 1) ^ 4))) := by
  have hL := R.lnat_nonneg n
  have h1 : R.Le (-u.re) (R.ofQ (qn 4)) :=
    R.le_trans (R.neg_le_neg hu) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.neg (.const (qn 4)))) (e2 := .const (qn 4))
      fun v => bd_re1 ))
  have h2 : R.Le (-(u.re * R.lnat n)) (R.ofQ (qn 4) * R.lnat n) :=
    R.le_trans (R.le_of_eqv (RE.eqvQ [u.re, R.lnat n] (e1 := .neg (.mul (.var 0) (.var 1)))
      (e2 := .mul (.neg (.var 0)) (.var 1)) (by decide +kernel))) (R.mul_le_mul_right_r h1 hL)
  exact R.le_trans (n1_npowN_le u n) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.exp_mono h2) (R.le_of_eqv (R.exp_mul_lnat n 4))))

theorem npow_poly4' {u : C} (hu : R.Le (-(R.ofQ (qn 4))) u.re) {n N : Nat} (hn : n ≤ N) :
    R.Le (n1 (npowN u n)) (R.ofQ (qn 2) * R.ofQ (qn ((N + 1) ^ 4))) :=
  R.le_trans (npow_poly4 hu n) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (mqle (Nat.pow_le_pow_left (Nat.succ_le_succ hn) 4)))

/-- The bound of `ζ_E`. -/
abbrev zEB (S k j N0 : Nat) : Nat :=
  (N0 + 1) * (2 * (N0 + 1) ^ 4) + 2 * (N0 + 2) ^ 4 * (2 * (k + 1)) + 2 * (N0 + 2) ^ 4 + S * (2 * (N0 + 2) ^ 4) +
    (emK S k * (j + 2) + 2)

/-- **`ζ_E` is polynomially bounded.** -/
theorem bd_re2 (v0 : Q) :
    Q.Eqv (((v0) + (qn 4)) + (-(qn 4))) (v0) := by pring

theorem bd_re3  :
    Q.Eqv (-(qn 3)) (((1) + (0)) + (-(qn 4))) := by pring

theorem bd_re4  :
    Q.Eqv (-(qn 4)) ((-(qn 3)) + (-(1))) := by pring

theorem bd_re5 (N0 k S j A B K : Nat) :
    Q.Eqv ((((((qn (N0 + 1)) * ((qn 2) * (qn A))) + (((qn 2) * (qn B)) * (qn (2 * (k + 1))))) + ((qn 1) * ((qn 2) * (qn B)))) + (((qn S) * (qn 1)) * ((qn 2) * (qn B)))) + (qn (K * (j + 2) + 2)))
      (qn ((N0 + 1) * (2 * A) + 2 * B * (2 * (k + 1)) + 2 * B + S * (2 * B) + (K * (j + 2) + 2))) := by pring

theorem zetaE_bd {S k j N0 : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S)))
    (hk : R.Le (R.ofQ (invSucc k)) (n1 (s + -ofR (R.ofQ 1))))
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) (s.re + R.ofQ (qn 4))) (hN0 : S ≤ N0) :
    R.Le (n1 (zetaEK N0 s ⟨k, hk⟩ (emtail_dbound hS hk (Nat.succ_le_succ (Nat.succ_le_succ hN0)) hσ))) (R.ofQ (qn (zEB S k j N0))) := by
  have h3 : R.Le (-(R.ofQ (qn 3))) s.re := by
    refine R.le_trans ?_ (R.le_trans (R.add_le_add hσ (R.le_refl (-(R.ofQ (qn 4))))) (R.le_of_eqv (RE.eqv [s.re]
      (e1 := .add (.add (.var 0) (.const (qn 4))) (.neg (.const (qn 4)))) (e2 := .var 0) fun v => bd_re2 (v 0))))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (qn 3))) (e2 := .add (.add (.const 1) (.const 0)) (.neg (.const (qn 4))))
      fun v => bd_re3 )) (R.add_le_add (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.invSucc_nonneg j))) (R.le_refl _))
  have hs4 : R.Le (-(R.ofQ (qn 4))) s.re :=
    R.le_trans (R.ofQ_le (show Q.Le (-(qn 4)) (-(qn 3)) by decide)) h3
  have hsm : R.Le (-(R.ofQ (qn 4))) (s + -ofR (R.ofQ 1)).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (qn 4))) (e2 := .add (.neg (.const (qn 3))) (.neg (.const 1)))
      fun v => bd_re4 )) (R.add_le_add h3 (R.le_refl _))
  have hsp : R.Le (-(R.ofQ (qn 4))) (s + ofR (R.ofQ 1)).re := R.le_trans hs4 (le_add_nn (R.ofQ_le (by decide)))
  have t1 : R.Le (n1 (zsum s N0)) (R.ofQ (qn (N0 + 1)) * (R.ofQ (qn 2) * R.ofQ (qn ((N0 + 1) ^ 4)))) :=
    R.le_of_eqv_of_le (n1_respects (eqv_symm (dsum_npow s N0))) (dsum_norm_const N0 fun n hn => npow_poly4' hs4 hn)
  have t2 : R.Le (n1 (npowN (s + -ofR (R.ofQ 1)) (N0 + 1) * invA (s + -ofR (R.ofQ 1)) ⟨k, hk⟩))
      ((R.ofQ (qn 2) * R.ofQ (qn ((N0 + 1 + 1) ^ 4))) * R.ofQ (qn (2 * (k + 1)))) :=
    R.le_trans (n1_mul_le _ _) (rmul_le2 (npow_poly4' hsm (Nat.le_refl _)) (inv_bdK ⟨k, hk⟩ rfl)
      (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))) (n1_nonneg _))
  have t3 : R.Le (n1 (ofR (R.ofQ (invSucc 1)) * npowN s (N0 + 1))) (R.ofQ (qn 1) * (R.ofQ (qn 2) * R.ofQ (qn ((N0 + 1 + 1) ^ 4)))) :=
    R.le_trans (n1_mul_le _ _) (rmul_le2 (norm_q_le1 (by decide)) (npow_poly4' hs4 (Nat.le_refl _))
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))
  have t4 : R.Le (n1 ((s * ofR (R.ofQ (invSucc 11))) * npowN (s + ofR (R.ofQ 1)) (N0 + 1)))
      ((R.ofQ (qn S) * R.ofQ (qn 1)) * (R.ofQ (qn 2) * R.ofQ (qn ((N0 + 1 + 1) ^ 4)))) :=
    R.le_trans (n1_mul_le _ _) (rmul_le2 (R.le_trans (n1_mul_le _ _) (rmul_le2 hS
      (norm_q_le1 (by decide)) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)))
      (npow_poly4' hsp (Nat.le_refl _)) (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))) (n1_nonneg _))
  have t5 := dLim_bd (emtail_dbound hS hk (N0 := N0) (Nat.succ_le_succ (Nat.succ_le_succ hN0)) hσ)
  unfold zetaEK
  refine R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add
    (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add t1 t2)) t3)) t4)) t5) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.add (.add (.add (.mul (.const (qn (N0 + 1))) (.mul (.const (qn 2)) (.const (qn ((N0 + 1) ^ 4)))))
      (.mul (.mul (.const (qn 2)) (.const (qn ((N0 + 1 + 1) ^ 4)))) (.const (qn (2 * (k + 1))))))
      (.mul (.const (qn 1)) (.mul (.const (qn 2)) (.const (qn ((N0 + 1 + 1) ^ 4))))))
      (.mul (.mul (.const (qn S)) (.const (qn 1))) (.mul (.const (qn 2)) (.const (qn ((N0 + 1 + 1) ^ 4))))))
      (.const (qn (emK S k * (j + 2) + 2))))
    (e2 := .const (qn (zEB S k j N0))) fun v => bd_re5 N0 k S j ((N0 + 1) ^ 4) ((N0 + 1 + 1) ^ 4) (emK S k)

end C

end TDLean.PureReal
