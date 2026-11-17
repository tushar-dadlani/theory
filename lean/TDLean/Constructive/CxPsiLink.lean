/-
  TDLean.Constructive.CxPsiLink -- **W894: `wPsi = Σ_k ∫ wsF k − γ·∫ tfW(rE t)`**.

  Pointwise `tfW(w)·ψ(w) = tfW(w)·Σ_k (1/(k+1) − 1/(w+k)) − γ·tfW(w)` on `w = rE t` (`Cx.psi_pt`, from
  `Cx.psi_weier` and `psiRE_eqv`), then linearity of `LInt` (`LInt_add'`, `LInt_cmul`) and the swap
  `Cx.psi_swap`: **`Cx.wPsi_split`**: `wPsi ≈ Σ_k ∫ wsF k + (−Re γ)·wInt0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiSeries
import TDLean.Constructive.CxPsiSwap
import TDLean.Constructive.CxWeilTerms
import TDLean.Constructive.CxSplineFT
import TDLean.Constructive.CxGammaScale
import TDLean.Constructive.CxMellin

namespace TDLean.Constructive

open Q

namespace Cx

theorem tdecay_cmul' (c : Cx) {f : R → Cx} {K : Nat} (hD : TDecay f K) : TDecay (fun u => c * f u) (cxM c * K) :=
  fun n u hu => R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (hD n u hu)) (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .mul (.const (mq (cxM c))) (.mul (.const (mq K)) (.var 0)))
      (e2 := .mul (.const (mq (cxM c * K))) (.var 0)) fun v => by simp only [RE.ev]; glq)))

/-- Line data of `tfW(rE t)·Σ_k wsT t k`. -/
def psiD_loc : (ω : Nat → Nat → Nat) ×' LocUC (fun t => tfW (rE t) * dLim (wsT t) (ws_db t)) ω :=
  ⟨_, locuc_congr ws_sum (locuc_tsum (fun k => (wsF_loc k).2) ws_tpb)⟩

theorem psiD_dec : TDecay (fun t => tfW (rE t) * dLim (wsT t) (ws_db t)) (12 * CW * (0 + 2)) :=
  fun n u hu => R.le_of_eqv_of_le (norm_respects (eqv_symm (ws_sum u))) (tdecay_tsum ws_tpb n u hu)

/-- **`tfW·ψ = tfW·Σ_k wsT − γ·tfW`** on the right edge. -/
theorem psi_pt (t : R) : Eqv (tfW (rE t) * psiRE t)
    (tfW (rE t) * dLim (wsT t) (ws_db t) + -ofR eulerGamma.re * tfW (rE t)) := by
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
  exact CE.eqv [tfW (rE t), D, G] (e1 := .mul (.var 0) (.add (.var 1) (.neg (.var 2))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.neg (.var 2)) (.var 0))) (fun v => by cering) (fun v => by cering)

/-- **`wPsi = Σ_k ∫ wsF k − γ·∫ tfW(rE t)`**. -/
theorem wPsi_split : Eqv wPsi (dLim (fun k => LInt (wsF k) (wsF_loc k).2 (tdecay_m ws_tpb k))
    (lint_dbound (fun k => (wsF_loc k).2) ws_tpb) + -ofR eulerGamma.re * wInt0) := by
  have hUg := locuc_cmul (-ofR eulerGamma.re) w0_loc.2
  have hDg := tdecay_cmul' (-ofR eulerGamma.re) w0_dec
  have c1 := LInt_congr psiW_loc.2 psiW_dec.2 (locuc_add psiD_loc.2 hUg) (tdecay_add' psiD_dec hDg) psi_pt
  have c2 := LInt_add' psiD_loc.2 psiD_dec hUg hDg (locuc_add psiD_loc.2 hUg) (tdecay_add' psiD_dec hDg)
  have c3 := psi_swap psiD_loc.2 psiD_dec
  have c4 := LInt_cmul (-ofR eulerGamma.re) w0_loc.2 w0_dec hUg hDg
  exact eqv_trans c1 (eqv_trans c2 (add_respects c3 c4))

end Cx

end TDLean.Constructive
