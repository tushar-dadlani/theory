/-
  TDLean.Constructive.CxPsiSwap -- **W892: the sum/integral swap for the Weierstrass series at the right edge**.

  With `wsF k t = tfW(rE t)·(1/(k+1) − 1/(rE t + k))`:
  * `Cx.ws_bd4` (`‖wsT t k‖ ≤ 4`), `Cx.ws_loc` (`t ↦ wsT t k` is 64-Lipschitz, via `inv_lipW`), `Cx.wsF_loc`;
  * **`Cx.ws_tpb`**: `‖wsF k t‖ ≤ 12·CW/((k+1)²(n+1)²)` for `|t| ≥ n` (from `tfW_rE_bd3`, `‖w − 1‖ ≤ 1 + |t|`,
    `‖(w+k)⁻¹‖ ≤ 8/(3(k+1))`), the product bound of `LInt_tsum`;
  * `Cx.ws_sum`: `Σ_k wsF k t = tfW(rE t)·Σ_k wsT t k` pointwise;
  * **`Cx.psi_swap`**: `∫ tfW(rE t)·Σ_k wsT t k dt = Σ_k ∫ wsF k t dt`.
  With `Cx.psi_weier` (CxPsiSeries) the inner sum is `ψ(rE t) + γ`; the two modules cannot yet be imported
  together (`Cx.pF` is defined both in CxPsiODE and in CxWeilPrimeSum).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiTerm
import TDLean.Constructive.CxWeilPsi
import TDLean.Constructive.CxPoisson
import TDLean.Constructive.CxLineSeries
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

theorem ws_bd4 (t : R) (k : Nat) : R.Le (norm (wsT t k)) (R.ofQ (mq 4)) := by
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_ofQ_inv k)
    (R.le_of_eqv_of_le (norm_neg _) (inv_bd_re (wsA t k) k (rE_shift_re t k)))) (R.le_trans (R.le_of_eqv R.ofQ_add)
    (R.ofQ_le ?_)))
  unfold Q.Le; simp only [add_num, add_den, invSucc, mq, ofInt]
  apply le_of_sub_eq_nat (12 * k * k + 13 * k + 1); push_cast; iring

theorem ws_loc (k : Nat) : LocUC (fun t => wsT t k) (fun _ m => 64 * (m + 1)) := fun A m x y _ _ hxy => by
  have e : Eqv (wsT x k + -wsT y k) (inv _ (wsA y k) + -inv _ (wsA x k)) := by
    unfold wsT
    exact CE.eqv [inv _ (wsA x k), inv _ (wsA y k)]
      (e1 := .add (.add (.const (invSucc k)) (.neg (.var 0))) (.neg (.add (.const (invSucc k)) (.neg (.var 1)))))
      (e2 := .add (.var 1) (.neg (.var 0))) (fun v => by cering) (fun v => by cering)
  have h1 := inv_lipW (wsA y k) (wsA x k) rfl rfl
  have e2 : Eqv ((rE x + ofR (R.ofQ (mq k))) + -(rE y + ofR (R.ofQ (mq k)))) (rE x + -rE y) :=
    CE.eqv [rE x, rE y] (e1 := .add (.add (.var 0) (.const (mq k))) (.neg (.add (.var 1) (.const (mq k)))))
      (e2 := .add (.var 0) (.neg (.var 1))) (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans h1 ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le (norm_respects e2)
    (R.le_trans (rE_sub_norm x y) hxy))) (R.le_trans (R.le_of_eqv (ofQ_mul_eqv _ _)) (R.ofQ_le ?_))
  unfold Q.Le; simp only [mul_num, mul_den, invSucc, mq, ofInt]; push_cast; omega

/-- The term `tfW(rE t)·(1/(k+1) − 1/(rE t + k))`. -/
abbrev wsF (k : Nat) (t : R) : Cx := tfW (rE t) * wsT t k

def wsF_loc (k : Nat) : (ω : Nat → Nat → Nat) ×' LocUC (wsF k) ω :=
  ⟨_, locuc_mul (locuc_rE_ent tfWEnt) (ws_loc k) tfW_rE_bd0 (fun t => ws_bd4 t k)⟩

theorem rE_sub1_le (t : R) : R.Le (norm (rE t + -ofR (R.ofQ 1))) (R.ofQ 1 + R.abs t) := by
  show R.Le (R.abs (R.ofQ (invSucc 3 + invSucc 1) + -R.ofQ 1) + R.abs (t + -R.ofQ 0)) _
  refine R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3 + invSucc 1))
    (.neg (.const 1))) (e2 := .const (invSucc 3 + invSucc 1 + -1)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
    (R.abs_ofQ_le (by decide))) (R.le_of_eqv (R.abs_respects (RE.eqv [t] (e1 := .add (.var 0) (.neg (.const 0)))
    (e2 := .var 0) fun v => by simp only [RE.ev]; glq)))

/-- **The product bound** for `LInt_tsum`. -/
theorem ws_tpb : TPB wsF (12 * CW) 0 := by
  intro m n t hn
  have a := tfW_rE_bd3 hn
  have b := inv_bd_re (wsA t m) m (rE_shift_re t m)
  have c := norm_ofQ_inv m
  have d := rE_sub1_le t
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _)
    (R.le_trans (R.le_of_eqv (norm_respects (ws_eq t m))) (R.le_trans (norm_mul_le _ _)
      (R.mul_le_mul_nonneg (norm_mul_le _ _) (norm_nonneg _))))) ?_)
  have h1 : R.Eqv (norm (tfW (rE t)) * ((norm (rE t + -ofR (R.ofQ 1)) * norm (inv _ (wsA t m))) *
      norm (ofR (R.ofQ (invSucc m)))))
      ((norm (tfW (rE t)) * norm (rE t + -ofR (R.ofQ 1))) * (norm (inv _ (wsA t m)) * norm (ofR (R.ofQ (invSucc m))))) :=
    RE.eqv [norm (tfW (rE t)), norm (rE t + -ofR (R.ofQ 1)), norm (inv _ (wsA t m)), norm (ofR (R.ofQ (invSucc m)))]
      (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) fun v => by simp only [RE.ev]; glq
  have h2 := R.le_trans (R.mul_le_mul_left' (norm_nonneg _) d) a
  have h3 := rmul_le2 b c (R.ofQ_le (tq_nonneg_of (by show (0 : Int) ≤ 8; decide))) (norm_nonneg _)
  refine R.le_trans (R.le_of_eqv h1) (R.le_trans (rmul_le2 h2 h3 (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
    (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))) (R.mul_nonneg (norm_nonneg _) (norm_nonneg _))) ?_)
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.mul_respects (R.eqv_refl _) (inv_sq_rpow m)) (inv_sq_rpow n)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const _) (.mul (.const _) (.const _))) (e2 := .const _)
    fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (RE.eqv []
    (e1 := .const _) (e2 := .mul (.mul (.const _) (.const _)) (.const _)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _)))
  generalize CW = c
  unfold Q.Le; simp only [mul_num, mul_den, invSucc, mq, ofInt]
  apply le_of_sub_eq_nat (4 * c * (m + 1) * (m + 1) * (n + 1) * (n + 1)); push_cast; iring

/-- `Σ_k wsF k t = tfW(rE t)·Σ_k wsT t k`. -/
theorem ws_sum (t : R) : Eqv (tsumF wsF ws_tpb t) (tfW (rE t) * dLim (wsT t) (ws_db t)) :=
  dLim_cmul (tfW (rE t)) (ws_db t) (tpb_dbound ws_tpb t)

/-- **The swap**: `∫ tfW(rE t)·Σ_k wsT t k dt = Σ_k ∫ wsF k t dt`. -/
theorem psi_swap {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun t => tfW (rE t) * dLim (wsT t) (ws_db t)) ω)
    (hD : TDecay (fun t => tfW (rE t) * dLim (wsT t) (ws_db t)) K) :
    Eqv (LInt _ hU hD) (dLim (fun k => LInt (wsF k) (wsF_loc k).2 (tdecay_m ws_tpb k))
      (lint_dbound (fun k => (wsF_loc k).2) ws_tpb)) := by
  have hUm : ∀ k, LocUC (wsF k) (wsF_loc k).1 := fun k => (wsF_loc k).2
  exact eqv_trans (LInt_congr hU hD (locuc_tsum hUm ws_tpb) (tdecay_tsum ws_tpb) (fun t => eqv_symm (ws_sum t)))
    (LInt_tsum hUm ws_tpb)

end Cx

end TDLean.Constructive
