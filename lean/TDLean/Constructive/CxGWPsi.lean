/-
  TDLean.Constructive.CxGWPsi -- **W915: the digamma term of an admissible weight as a series of line integrals**
  (move 10, family certificates).

  For an admissible weight `A` (`Cx.AdmW`), with the Weierstrass terms `wsT t k = 1/(k+1) − 1/(rE t + k)` (W891):
  * `Cx.gwsF A k t = adW A (rE t)·wsT t k`, line data `Cx.gwsF_loc`, **`Cx.gws_tpb`** (the product bound with `12·C_H`),
    `Cx.gws_sum`, **`Cx.gpsi_swap`** (`∫ adW A·Σ_k wsT = Σ_k ∫ gwsF A k`);
  * `Cx.gpsiD_loc`, `Cx.gpsiD_dec`, `Cx.gpsi_pt` (`adW A·ψ = adW A·Σ_k wsT − γ·adW A` on the right edge);
  * **`Cx.gwPsi_split`**: `gwPsi A = Σ_k ∫ gwsF A k − γ·gwInt0 A`.

  The W892/W894 statements for `tfW`, made generic. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecClosed1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- The term `(adW A)(rE t)·(1/(k+1) − 1/(rE t + k))`. -/
abbrev gwsF (A : AdmW) (k : Nat) (t : R) : Cx := (adW A) (rE t) * wsT t k

def gwsF_loc (A : AdmW) (k : Nat) : (ω : Nat → Nat → Nat) ×' LocUC ((gwsF A) k) ω :=
  ⟨_, locuc_mul (locuc_rE_ent (adWEnt A)) (ws_loc k) (adW_rE_bd0 A) (fun t => ws_bd4 t k)⟩

/-- **The product bound** for `LInt_tsum`. -/
theorem gws_tpb (A : AdmW) : TPB (gwsF A) (12 * A.CH) 0 := by
  intro m n t hn
  have a := (gW_rE_bd3 A) hn
  have b := inv_bd_re (wsA t m) m (rE_shift_re t m)
  have c := norm_ofQ_inv m
  have d := rE_sub1_le t
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _)
    (R.le_trans (R.le_of_eqv (norm_respects (ws_eq t m))) (R.le_trans (norm_mul_le _ _)
      (R.mul_le_mul_nonneg (norm_mul_le _ _) (norm_nonneg _))))) ?_)
  have h1 : R.Eqv (norm ((adW A) (rE t)) * ((norm (rE t + -ofR (R.ofQ 1)) * norm (inv _ (wsA t m))) *
      norm (ofR (R.ofQ (invSucc m)))))
      ((norm ((adW A) (rE t)) * norm (rE t + -ofR (R.ofQ 1))) * (norm (inv _ (wsA t m)) * norm (ofR (R.ofQ (invSucc m))))) :=
    RE.eqv [norm ((adW A) (rE t)), norm (rE t + -ofR (R.ofQ 1)), norm (inv _ (wsA t m)), norm (ofR (R.ofQ (invSucc m)))]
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
  generalize A.CH = c
  unfold Q.Le; simp only [mul_num, mul_den, invSucc, mq, ofInt]
  apply le_of_sub_eq_nat (4 * c * (m + 1) * (m + 1) * (n + 1) * (n + 1)); push_cast; iring

/-- `Σ_k (gwsF A) k t = (adW A)(rE t)·Σ_k wsT t k`. -/
theorem gws_sum (A : AdmW) (t : R) : Eqv (tsumF (gwsF A) (gws_tpb A) t) ((adW A) (rE t) * dLim (wsT t) (ws_db t)) :=
  dLim_cmul ((adW A) (rE t)) (ws_db t) (tpb_dbound (gws_tpb A) t)

/-- **The swap**: `∫ (adW A)(rE t)·Σ_k wsT t k dt = Σ_k ∫ (gwsF A) k t dt`. -/
theorem gpsi_swap (A : AdmW) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun t => (adW A) (rE t) * dLim (wsT t) (ws_db t)) ω)
    (hD : TDecay (fun t => (adW A) (rE t) * dLim (wsT t) (ws_db t)) K) :
    Eqv (LInt _ hU hD) (dLim (fun k => LInt ((gwsF A) k) ((gwsF_loc A) k).2 (tdecay_m (gws_tpb A) k))
      (lint_dbound (fun k => ((gwsF_loc A) k).2) (gws_tpb A))) := by
  have hUm : ∀ k, LocUC ((gwsF A) k) ((gwsF_loc A) k).1 := fun k => ((gwsF_loc A) k).2
  exact eqv_trans (LInt_congr hU hD (locuc_tsum hUm (gws_tpb A)) (tdecay_tsum (gws_tpb A)) (fun t => eqv_symm ((gws_sum A) t)))
    (LInt_tsum hUm (gws_tpb A))

/-- Line data of `(adW A)(rE t)·Σ_k wsT t k`. -/
def gpsiD_loc (A : AdmW) : (ω : Nat → Nat → Nat) ×' LocUC (fun t => (adW A) (rE t) * dLim (wsT t) (ws_db t)) ω :=
  ⟨_, locuc_congr (gws_sum A) (locuc_tsum (fun k => ((gwsF_loc A) k).2) (gws_tpb A))⟩

theorem gpsiD_dec (A : AdmW) : TDecay (fun t => (adW A) (rE t) * dLim (wsT t) (ws_db t)) (12 * A.CH * (0 + 2)) :=
  fun n u hu => R.le_of_eqv_of_le (norm_respects (eqv_symm ((gws_sum A) u))) (tdecay_tsum (gws_tpb A) n u hu)

/-- **`(adW A)·ψ = (adW A)·Σ_k wsT − γ·(adW A)`** on the right edge. -/
theorem gpsi_pt (A : AdmW) (t : R) : Eqv ((adW A) (rE t) * psiRE t)
    ((adW A) (rE t) * dLim (wsT t) (ws_db t) + -ofR eulerGamma.re * (adW A) (rE t)) := by
  have h := psi_weier t (rE_fd t).1 (rE_fd t).2.1 (gaA (rE_fd t).1 (rE_fd t).2.1)
  have hp : Eqv (psiRE t) (GamD 3 (SE t) (rE t) (rE_fd t).1 (rE_fd t).2.1 * inv _ (gaA (rE_fd t).1 (rE_fd t).2.1)) :=
    eqv_refl _
  generalize GamD 3 (SE t) (rE t) (rE_fd t).1 (rE_fd t).2.1 * inv _ (gaA (rE_fd t).1 (rE_fd t).2.1) = P at h hp
  generalize dLim (wsT t) (ws_db t) = D at h ⊢
  generalize ofR eulerGamma.re = G at h ⊢
  generalize psiRE t = p at hp ⊢
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans hp (CE.eqv [P, G] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (fun v => by cering) (fun v => by cering)))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_symm h) (eqv_refl _))) ?_
  exact CE.eqv [(adW A) (rE t), D, G] (e1 := .mul (.var 0) (.add (.var 1) (.neg (.var 2))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.neg (.var 2)) (.var 0))) (fun v => by cering) (fun v => by cering)

/-- **`(gwPsi A) = Σ_k ∫ (gwsF A) k − γ·∫ (adW A)(rE t)`**. -/
theorem gwPsi_split (A : AdmW) : Eqv (gwPsi A) (dLim (fun k => LInt ((gwsF A) k) ((gwsF_loc A) k).2 (tdecay_m (gws_tpb A) k))
    (lint_dbound (fun k => ((gwsF_loc A) k).2) (gws_tpb A)) + -ofR eulerGamma.re * (gwInt0 A)) := by
  have hUg := locuc_cmul (-ofR eulerGamma.re) (gw0_loc A).2
  have hDg := tdecay_cmul' (-ofR eulerGamma.re) (gw0_dec A)
  have c1 := LInt_congr (gpsiW_loc A).2 (gpsiW_dec A).2 (locuc_add (gpsiD_loc A).2 hUg) (tdecay_add' (gpsiD_dec A) hDg) (gpsi_pt A)
  have c2 := LInt_add' (gpsiD_loc A).2 (gpsiD_dec A) hUg hDg (locuc_add (gpsiD_loc A).2 hUg) (tdecay_add' (gpsiD_dec A) hDg)
  have c3 := (gpsi_swap A) (gpsiD_loc A).2 (gpsiD_dec A)
  have c4 := LInt_cmul (-ofR eulerGamma.re) (gw0_loc A).2 (gw0_dec A) hUg hDg
  exact eqv_trans c1 (eqv_trans c2 (add_respects c3 c4))

end Cx

end TDLean.Constructive
