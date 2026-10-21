/-
  TDLean.Constructive.CxEMTail -- **the Euler–Maclaurin tail and `ζ` continued to `Re s > −3`**.

  From `(s − 1) eₙ = (n+1)^{−s} F(s, Lₙ)(n+1)` (`Cx.emterm_id`), `‖F‖ ≤ C((S+2)Lₙ)⁵` (`Cx.emF_bd`),
  `Lₙ ≤ 1/(n+1)` and `|1/(s−1)| ≤ 2(k+1)`: **`‖eₙ(s)‖ ≤ K (n+1)^{−Re s − 4}`** once `n + 1 ≥ S + 2`
  (`Cx.emterm_le`), so the tail `m ↦ e_{N₀+1+m}` is dominated on `Re s + 4 ≥ 1 + 1/(j+1)` (`Cx.emtail_dbound`), and
  **`ζ_E(s) = Σ_{n ≤ N₀} (n+1)^{−s} + (N₀+2)^{1−s}/(s−1) + ½(N₀+2)^{−s} + (s/12)(N₀+2)^{−s−1} + Σ_m e_{N₀+1+m}(s)`**
  is defined on `Re s > −3` (`Cx.zetaE`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMTerm

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem rpow_shift4 (σ : R) (n : Nat) :
    R.Eqv (R.rpowNeg σ n * R.pw (R.ofQ (invSucc n)) 4) (R.rpowNeg (σ + R.ofQ (mq 4)) n) := by
  refine R.eqv_symm (R.eqv_trans (R.exp_respects (RE.eqv [σ, R.lnat n]
    (e1 := .neg (.mul (.add (.var 0) (.const (mq 4))) (.var 1)))
    (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.const (mq 4)) (.var 1)))) fun v => by qringc))
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) ?_)))
  exact R.eqv_trans (R.exp_neg_mq_mul _ 4) (R.pw_respects (R.exp_neg_lnat n) 4)

theorem inv_cancel_alg (t i x : Cx) (h : Eqv (t * i) (ofR (R.ofQ 1))) : Eqv x (i * (t * x)) :=
  eqv_symm (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans (mul_comm' _ _) h) (eqv_refl _))
    (one_mul_eqv' _)))

/-- The constant of the tail bound. -/
abbrev emK (S k : Nat) : Nat := 2 * (k + 1) * 2 * (5 * (emCB S * eB 1)) * (S + 2) ^ 5

theorem mq_inv_le1 {a n : Nat} (h : a ≤ n + 1) : Q.Le (mq a * invSucc n) (mq 1) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- **`‖eₙ(s)‖ ≤ K (n+1)^{−Re s − 4}`** for `‖s‖ ≤ S`, `|s − 1| ≥ 1/(k+1)`, `n + 1 ≥ S + 2`. -/
theorem emterm_le {S k : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1)))) {n : Nat} (hn : S + 2 ≤ n + 1) :
    R.Le (norm (emterm s n)) (R.ofQ (mq (emK S k)) * R.rpowNeg (s.re + R.ofQ (mq 4)) n) := by
  have hL0 := lgap_nonneg n
  have hLh : R.Le (lgap n) (R.ofQ (invSucc n)) := R.lnat_gap_up n
  have hSh : R.Le (R.ofQ (mq (S + 2)) * R.ofQ (invSucc n)) (R.ofQ (mq 1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (S + 2))) (.const (invSucc n)))
      (e2 := .const (mq (S + 2) * invSucc n)) fun _ => Q.eqv_refl _)) (R.ofQ_le (mq_inv_le1 hn))
  have hSL : R.Le (R.ofQ (mq (S + 2)) * lgap n) (R.ofQ (mq 1)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hLh) hSh
  have hF := emF_bd hS hL0 hSL
  have hp : R.Le (R.pw (R.ofQ (mq (S + 2)) * lgap n) 5) (R.ofQ (mq ((S + 2) ^ 5)) * R.pw (R.ofQ (invSucc n)) 5) :=
    R.le_trans (R.pw_mono (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hL0) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hLh) 5)
      (R.le_of_eqv (R.eqv_trans (R.pw_mul _ _ 5) (R.mul_respects (pw_mq _ 5) (R.eqv_refl _))))
  have hinv := inv_bdK (z := s + -ofR (R.ofQ 1)) ⟨k, hk⟩ rfl
  have hnp := norm_npow_le s n
  have hN := norm_ofQ_le (n + 1)
  have hr0 : R.Le (R.ofQ 0) (R.rpowNeg s.re n) := R.exp_nonneg _
  have hh0 : R.Le (R.ofQ 0) (R.pw (R.ofQ (invSucc n)) 5) := R.pw_nonneg (R.ofQ_le (invSucc_nonneg n)) 5
  have e := inv_cancel_alg (s + -ofR (R.ofQ 1)) (inv _ ⟨k, hk⟩) (emterm s n) (mul_inv _ _)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans e (mul_respects (eqv_refl _) (emterm_id s n))))
    (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hinv (R.le_trans (norm_mul_le _ _) (rmul_le2 hnp
      (R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans hF (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hp)) hN
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hh0)) (norm_nonneg _)))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hr0) (norm_nonneg _)))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) ?_))
  -- the constants
  refine R.le_trans (R.le_of_eqv ?_) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (rpow_shift4 s.re n)))
  have h4 : R.Eqv (R.pw (R.ofQ (invSucc n)) 5 * R.ofQ (mq (n + 1))) (R.pw (R.ofQ (invSucc n)) 4) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_refl _)) (RE.eqv [R.pw (R.ofQ (invSucc n)) 4]
      (e1 := .mul (.mul (.var 0) (.const (invSucc n))) (.const (mq (n + 1)))) (e2 := .var 0) fun v => by qrh2)
  refine R.eqv_trans (RE.eqv [R.rpowNeg s.re n, R.pw (R.ofQ (invSucc n)) 5]
    (e1 := .mul (.const (mq (2 * (k + 1)))) (.mul (.mul (.const (mq 2)) (.var 0))
      (.mul (.mul (.const (mq (5 * (emCB S * eB 1)))) (.mul (.const (mq ((S + 2) ^ 5))) (.var 1))) (.const (mq (n + 1))))))
    (e2 := .mul (.const (mq (emK S k))) (.mul (.var 0) (.mul (.var 1) (.const (mq (n + 1)))))) fun v => by
      unfold emK; generalize 5 * (emCB S * eB 1) = C; generalize (S + 2) ^ 5 = P; generalize n + 1 = N1; qringc) ?_
  exact R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) h4)

/-- **The tail is dominated** on `Re s + 4 ≥ 1 + 1/(j+1)`. -/
theorem emtail_dbound {S k j N0 : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1)))) (hN0 : S + 2 ≤ N0 + 2)
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) (s.re + R.ofQ (mq 4))) :
    DBound (fun m => emterm s (N0 + 1 + m)) (emK S k) j := fun m => by
  have h0 : R.Le (R.ofQ 0) (s.re + R.ofQ (mq 4)) :=
    R.le_trans (R.add_nn (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le (invSucc_nonneg j))) hσ
  exact R.le_trans (emterm_le hS hk (n := N0 + 1 + m) (by omega)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.rpow_mono_n h0 (Nat.le_add_left m (N0 + 1))) (R.rpow_anti hσ m)))

/-- **`ζ` continued to `Re s > −3`** by second-order Euler–Maclaurin from `N₀ + 1` on. -/
def zetaE (N0 : Nat) {K j : Nat} (s : Cx) (a : Apart0 (s + -ofR (R.ofQ 1)))
    (hD : DBound (fun m => emterm s (N0 + 1 + m)) K j) : Cx :=
  zsum s N0 + npow (s + -ofR (R.ofQ 1)) (N0 + 1) * inv (s + -ofR (R.ofQ 1)) a +
    ofR (R.ofQ (invSucc 1)) * npow s (N0 + 1) + (s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (N0 + 1) +
    dLim (fun m => emterm s (N0 + 1 + m)) hD

end Cx

end TDLean.Constructive
