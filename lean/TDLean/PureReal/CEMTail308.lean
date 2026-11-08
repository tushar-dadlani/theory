/-
  TDLean.PureReal.CEMTail308 -- **H214: the tail of the sharp Euler-Maclaurin series, with no axioms at all** (the parts of
  `TDLean.Constructive.CxEMTail` the height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave254.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEMTerm308

set_option Elab.async false


namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

theorem tl_re1 (v0 v1 : Q) :
    Q.Eqv (-(((v0) + (qn 4)) * (v1))) ((-((v0) * (v1))) + (-((qn 4) * (v1)))) := by pring

theorem rpow_shift4 (σ : R) (n : Nat) :
    R.Eqv (R.rpowNeg σ n * R.pw (R.ofQ (invSucc n)) 4) (R.rpowNeg (σ + R.ofQ (qn 4)) n) := by
  refine R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [σ, R.lnat n]
    (e1 := .neg (.mul (.add (.var 0) (.const (qn 4))) (.var 1)))
    (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.const (qn 4)) (.var 1)))) fun v => tl_re1 (v 0) (v 1)))
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) ?_)))
  exact R.eqv_trans (R.exp_neg_mq_mul _ 4) (R.pw_respects (R.exp_neg_lnat n) 4)

theorem inv_cancel_alg (t i x : C) (h : Eqv (t * i) (ofR (R.ofQ 1))) : Eqv x (i * (t * x)) :=
  eqv_symm (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans (mul_comm' _ _) h) (eqv_refl _))
    (one_mul_eqv' _)))

/-- The constant of the tail bound. -/
abbrev emK (S k : Nat) : Nat := 2 * (k + 1) * 2 * (5 * (emCB S * eB 1)) * (S + 2) ^ 5

theorem mq_inv_le1 {a n : Nat} (h : a ≤ n + 1) : Q.Le (qn a * invSucc n) (qn 1) :=
  Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg a) (mq_le_of h) (Q.invSucc_nonneg n) (Q.le_refl _))
    (Q.le_of_eqv (show Q.Eqv (qn (n + 1) * invSucc n) (qn 1) by pring))

/-- **`‖eₙ(s)‖ ≤ K (n+1)^{−Re s − 4}`** for `‖s‖ ≤ S`, `|s − 1| ≥ 1/(k+1)`, `n + 1 ≥ S + 2`. -/
theorem tl_re2 (v0 : Q) (n : Nat) :
    Q.Eqv (((v0) * (invSucc n)) * (qn (n + 1))) (v0) := by pring

theorem tl_re3 (v0 v1 : Q) (k Cc P n : Nat) :
    Q.Eqv ((qn (2 * (k + 1))) * (((qn 2) * (v0)) * (((qn Cc) * ((qn P) * (v1))) * (qn (n + 1))))) ((qn (2 * (k + 1) * 2 * Cc * P)) * ((v0) * ((v1) * (qn (n + 1))))) := by pring

theorem emterm_le {S k : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S)))
    (hk : R.Le (R.ofQ (invSucc k)) (n1 (s + -ofR (R.ofQ 1)))) {n : Nat} (hn : S + 2 ≤ n + 1) :
    R.Le (n1 (emtermK s n)) (R.ofQ (qn (emK S k)) * R.rpowNeg (s.re + R.ofQ (qn 4)) n) := by
  have hL0 := lgap_nonneg n
  have hLh : R.Le (lgap n) (R.ofQ (invSucc n)) := R.lnat_gap_up n
  have hSh : R.Le (R.ofQ (qn (S + 2)) * R.ofQ (invSucc n)) (R.ofQ (qn 1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn (S + 2))) (.const (invSucc n)))
      (e2 := .const (qn (S + 2) * invSucc n)) fun _ => Q.eqv_refl' _)) (R.ofQ_le (mq_inv_le1 hn))
  have hSL : R.Le (R.ofQ (qn (S + 2)) * lgap n) (R.ofQ (qn 1)) :=
    R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hLh) hSh
  have hF := emF_bd hS hL0 hSL
  have hp : R.Le (R.pw (R.ofQ (qn (S + 2)) * lgap n) 5) (R.ofQ (qn ((S + 2) ^ 5)) * R.pw (R.ofQ (invSucc n)) 5) :=
    R.le_trans (R.pw_mono (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hL0) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hLh) 5)
      (R.le_of_eqv (R.eqv_trans (R.pw_mul _ _ 5) (R.mul_respects (pw_mq _ 5) (R.eqv_refl _))))
  have hinv := inv_bdK (z := s + -ofR (R.ofQ 1)) ⟨k, hk⟩ rfl
  have hnp := n1_npowN_le s n
  have hN := norm_ofQ_le (n + 1)
  have hr0 : R.Le (R.ofQ 0) (R.rpowNeg s.re n) := R.exp_nonneg _
  have hh0 : R.Le (R.ofQ 0) (R.pw (R.ofQ (invSucc n)) 5) := R.pw_nonneg (R.ofQ_le (Q.invSucc_nonneg n)) 5
  have e := inv_cancel_alg (s + -ofR (R.ofQ 1)) (invA _ ⟨k, hk⟩) (emtermK s n) (mul_invA _ _)
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans e (mul_respects (eqv_refl _) (emterm_idK s n))))
    (R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hinv (R.le_trans (n1_mul_le _ _) (rmul_le2 hnp
      (R.le_trans (n1_mul_le _ _) (rmul_le2 (R.le_trans hF (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hp)) hN
        (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hh0)) (n1_nonneg _)))
      (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hr0) (n1_nonneg _)))
      (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) ?_))
  -- the constants
  refine R.le_trans (R.le_of_eqv ?_) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (rpow_shift4 s.re n)))
  have h4 : R.Eqv (R.pw (R.ofQ (invSucc n)) 5 * R.ofQ (qn (n + 1))) (R.pw (R.ofQ (invSucc n)) 4) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) (RE.eqv [R.pw (R.ofQ (invSucc n)) 4]
      (e1 := .mul (.mul (.var 0) (.const (invSucc n))) (.const (qn (n + 1)))) (e2 := .var 0) fun v => tl_re2 (v 0) n)
  refine R.eqv_trans (RE.eqv [R.rpowNeg s.re n, R.pw (R.ofQ (invSucc n)) 5]
    (e1 := .mul (.const (qn (2 * (k + 1)))) (.mul (.mul (.const (qn 2)) (.var 0))
      (.mul (.mul (.const (qn (5 * (emCB S * eB 1)))) (.mul (.const (qn ((S + 2) ^ 5))) (.var 1))) (.const (qn (n + 1))))))
    (e2 := .mul (.const (qn (emK S k))) (.mul (.var 0) (.mul (.var 1) (.const (qn (n + 1)))))) fun v => tl_re3 (v 0) (v 1) k (5 * (emCB S * eB 1)) ((S + 2) ^ 5) n) ?_
  exact R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) h4)

/-- **The tail is dominated** on `Re s + 4 ≥ 1 + 1/(j+1)`. -/
theorem emtail_dbound {S k j N0 : Nat} {s : C} (hS : R.Le (n1 s) (R.ofQ (qn S)))
    (hk : R.Le (R.ofQ (invSucc k)) (n1 (s + -ofR (R.ofQ 1)))) (hN0 : S + 2 ≤ N0 + 2)
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) (s.re + R.ofQ (qn 4))) :
    DBound (fun m => emtermK s (N0 + 1 + m)) (emK S k) j := fun m => by
  have h0 : R.Le (R.ofQ 0) (s.re + R.ofQ (qn 4)) :=
    R.le_trans (R.add_nn (R.ofQ_le (by decide)) (R.ofQ_le (Q.invSucc_nonneg j))) hσ
  exact R.le_trans (emterm_le hS hk (n := N0 + 1 + m) (Nat.le_trans hN0 (Nat.succ_le_succ (Nat.le_add_right (N0 + 1) m)))) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.rpow_mono_n h0 (Nat.le_add_left m (N0 + 1))) (R.rpow_anti hσ m)))

/-- **`ζ` continued to `Re s > −3`** by second-order Euler–Maclaurin from `N₀ + 1` on. -/
def zetaEK (N0 : Nat) {K j : Nat} (s : C) (a : Apart0 (s + -ofR (R.ofQ 1)))
    (hD : DBound (fun m => emtermK s (N0 + 1 + m)) K j) : C :=
  zsum s N0 + npowN (s + -ofR (R.ofQ 1)) (N0 + 1) * invA (s + -ofR (R.ofQ 1)) a +
    ofR (R.ofQ (invSucc 1)) * npowN s (N0 + 1) + (s * ofR (R.ofQ (invSucc 11))) * npowN (s + ofR (R.ofQ 1)) (N0 + 1) +
    dLim (fun m => emtermK s (N0 + 1 + m)) hD

end C

end TDLean.PureReal
