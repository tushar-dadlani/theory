/-
  TDLean.Constructive.CxXi22Zero -- **W565: a certified zero of `ζ` on the critical line in
  `[21, 21.1]`**.

  The polynomial model at the centre `1/4 + 75i/8` gives the sign of `Ξ` at rational heights: for a
  rational `u₀` of the region, `Q̂(u₀)` is the constant term of the Taylor shift (`Cx.qhat_at`), and
  `|Re ξ(2(w₀ + u₀)) − Re Q̂(u₀)| ≤ tileErr(u₀, 0)` (`Cx.re_xi_le`, `Cx.re_xi_ge`), both sides kernel-
  decidable. So `Ξ(21) ≤ 0 ≤ Ξ(21.1)`, Hardy's `Z` changes sign on `[21, 21.1]`, and the exact
  intermediate value theorem with the local non-vanishing of `Ξ` (`Cx.zeta_line_zero`) gives a real
  `t₂ ∈ [21, 21.1]`, as a Cauchy sequence of rationals, with `ζ(1/2 + it₂) = 0` (`Cx.zeta22`,
  `Cx.zeta_zero_22`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiBox2
import TDLean.Constructive.CxXi15Zero

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem evalP_at_zero : ∀ p : List CQ, Eqv (evalP p (ofR (R.ofQ 0))) (cqc (p.headD qc0))
  | [] => eqv_refl _
  | _ :: _ => eqv_trans (add_respects (eqv_refl _) (mul_zero_r _)) (addz2_alg _)

/-- **`Q̂(u₀)` is the constant term of the Taylor shift at `u₀`.** -/
theorem qhat_at (b : Q) (tab : List CQ) (u0 : CQ) :
    Eqv (evalP (Qhat b tab) (cqc u0)) (cqc ((shiftP u0 (Qhat b tab)).headD qc0)) :=
  eqv_trans (evalP_respects _ (eqv_symm (addz2_alg _)))
    (eqv_trans (eqv_symm (evalP_shift u0 _ _)) (evalP_at_zero _))

/-- The model at a rational point `u₀` of the region, with error radius `0`. -/
theorem xi_pt {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m ps + tol) Eb)
    (hc : ctrOK b = true) {u0 : CQ} (hρ : Q.Le (qcNrm u0) rhoM) (hre : Q.Le (Q.abs u0.1) (invSucc 3)) :
    R.Le (norm (Xi (vB b + cqc u0) + -cqc ((shiftP u0 (Qhat b tab)).headD qc0))) (R.ofQ (tileErr b u0 0 Eb)) := by
  have he := xi_err hr hl ht heR hEb hc (u := cqc u0) (u0 := u0) (r := 0)
    (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.le_trans (norm_cq _ _) (R.ofQ_le hρ)) (R.abs_ofQ_le hre)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (qhat_at b tab u0))))) he

/-- **The sign of `Ξ` from the model, upper bound**: `Re ξ(2(w₀ + u₀)) ≤ Re Q̂(u₀) + tileErr(u₀, 0)`. -/
theorem re_xi_le {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m ps + tol) Eb)
    (hc : ctrOK b = true) {u0 : CQ} (hρ : Q.Le (qcNrm u0) rhoM) (hre : Q.Le (Q.abs u0.1) (invSucc 3)) :
    R.Le (Xi (vB b + cqc u0)).re (R.ofQ (((shiftP u0 (Qhat b tab)).headD qc0).1 + tileErr b u0 0 Eb)) := by
  have h := xi_pt hr hl ht heR hEb hc hρ hre
  have h1 := R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) h)
  refine R.le_trans (R.le_of_eqv (RE.eqv [(Xi (vB b + cqc u0)).re] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.const ((shiftP u0 (Qhat b tab)).headD qc0).1)))
      (.const ((shiftP u0 (Qhat b tab)).headD qc0).1)) fun v => by qrc)) ?_
  exact R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (tileErr b u0 0 Eb)) (.const ((shiftP u0 (Qhat b tab)).headD qc0).1))
    (e2 := .const (((shiftP u0 (Qhat b tab)).headD qc0).1 + tileErr b u0 0 Eb)) fun v => by qrc))

/-- **Lower bound**: `Re ξ(2(w₀ + u₀)) ≥ Re Q̂(u₀) − tileErr(u₀, 0)`. -/
theorem re_xi_ge {b : Q} {ps : List PD} (hr : runP b ps 0 = true) (hl : ps.length = 2000) {tab : List CQ} {tol Eb : Q}
    (ht : tabOK ps tab tol = true) (heR : expOK (rhoM * 3) 30 = true) (hEb : Q.Le (E1m ps + tol) Eb)
    (hc : ctrOK b = true) {u0 : CQ} (hρ : Q.Le (qcNrm u0) rhoM) (hre : Q.Le (Q.abs u0.1) (invSucc 3)) :
    R.Le (R.ofQ (((shiftP u0 (Qhat b tab)).headD qc0).1 + -tileErr b u0 0 Eb)) (Xi (vB b + cqc u0)).re := by
  have h := xi_pt hr hl ht heR hEb hc hρ hre
  have h1 := R.le_trans (R.neg_le_abs _) (R.le_trans (abs_re_le _) h)
  refine R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (((shiftP u0 (Qhat b tab)).headD qc0).1 + -tileErr b u0 0 Eb))
    (e2 := .add (.const ((shiftP u0 (Qhat b tab)).headD qc0).1) (.neg (.const (tileErr b u0 0 Eb)))) fun v => by qrc)) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv ?_)
  exact RE.eqv [(Xi (vB b + cqc u0)).re]
    (e1 := .add (.const ((shiftP u0 (Qhat b tab)).headD qc0).1)
      (.neg (.neg (.add (.var 0) (.neg (.const ((shiftP u0 (Qhat b tab)).headD qc0).1))))))
    (e2 := .var 0) fun v => by qrc

/-! ## The sign change at the second zero -/

/-- `u₀ = 9i/8` (`t = 21`) and `u₀ = 47i/40` (`t = 21.1`) in the region of the centre `1/4 + 75i/8`. -/
abbrev uApt : CQ := (0, ⟨9, 8, by decide⟩)
abbrev uBpt : CQ := (0, ⟨47, 40, by decide⟩)

set_option maxRecDepth 100000 in
theorem xiA_nonpos : Q.Le (((shiftP uApt (Qhat bC2 tabC2)).headD qc0).1 + tileErr bC2 uApt 0 EbC2) 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem xiB_nonneg : Q.Le 0 (((shiftP uBpt (Qhat bC2 tabC2)).headD qc0).1 + -tileErr bC2 uBpt 0 EbC2) := by decide +kernel

theorem wLine21 : Eqv (wLine (R.ofQ (mq 21))) (vB bC2 + cqc uApt) :=
  ⟨RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 3)) (.const 0))
     fun _ => show Q.Eqv (invSucc 3) (invSucc 3 + 0) by decide,
   RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (mq 21))) (e2 := .add (.const bC2) (.const uApt.2))
     fun _ => show Q.Eqv (invSucc 1 * mq 21) (bC2 + uApt.2) by unfold bC2; decide⟩

theorem wLine211 : Eqv (wLine (R.ofQ (mq 211 * invSucc 9))) (vB bC2 + cqc uBpt) :=
  ⟨RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 3)) (.const 0))
     fun _ => show Q.Eqv (invSucc 3) (invSucc 3 + 0) by decide,
   RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (mq 211 * invSucc 9))) (e2 := .add (.const bC2) (.const uBpt.2))
     fun _ => show Q.Eqv (invSucc 1 * (mq 211 * invSucc 9)) (bC2 + uBpt.2) by unfold bC2; decide⟩

/-- **`Ξ(21) ≤ 0`.** -/
theorem RXi21_nonpos : R.Le (RXi (R.ofQ (mq 21))) (R.ofQ 0) := by
  have h := re_xi_le datP2_ok datP2_len tabC2_ok eRm_ok EbC2_ok ctrC2_ok (u0 := uApt) (by decide) (by decide)
  exact R.le_trans (R.le_of_eqv (Xi_respects wLine21).1) (R.le_trans h (R.ofQ_le xiA_nonpos))

/-- **`Ξ(21.1) ≥ 0`.** -/
theorem RXi211_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ (mq 211 * invSucc 9))) := by
  have h := re_xi_ge datP2_ok datP2_len tabC2_ok eRm_ok EbC2_ok ctrC2_ok (u0 := uBpt) (by decide) (by decide)
  exact R.le_trans (R.ofQ_le xiB_nonneg) (R.le_trans h (R.le_of_eqv (R.eqv_symm (Xi_respects wLine211).1)))

theorem z22hab : Q.Lt 0 (mq 211 * invSucc 9 + -mq 21) := by decide
theorem z22hTa : Q.Le (-(mq 22)) (mq 21) := by decide
theorem z22hTb : Q.Le (mq 211 * invSucc 9) (mq 22) := by decide
theorem z22hL : Q.Le (mq 211 * invSucc 9 + -mq 21) (mq (0 + 1)) := by decide
theorem z22hZa : R.Le (R.ofQ 0) (HZ (R.ofQ (mq 21))) := HZ_nonneg_of RXi21_nonpos
theorem z22hZb : R.Le (HZ (R.ofQ (mq 211 * invSucc 9))) (R.ofQ 0) := HZ_nonpos_of RXi211_nonneg

/-- **The certified second zero**: a real `t₂ ∈ [21, 21.1]` (a Cauchy sequence of rationals). -/
def zeta22 : R := zZero z22hab z22hZa z22hZb (xiLocNZ z22hTa z22hTb) z22hL

/-- **`ζ(1/2 + i·zeta22) = 0` with `21 ≤ zeta22 ≤ 21.1`**, checked by machine. -/
theorem zeta_zero_22 : Eqv (zLine zeta22) (ofR (R.ofQ 0)) ∧ R.Eqv (RXi zeta22) (R.ofQ 0) ∧
    R.Le (R.ofQ (mq 21)) zeta22 ∧ R.Le zeta22 (R.ofQ (mq 211 * invSucc 9)) :=
  have r := zeta_line_zero z22hab z22hTa z22hTb z22hL z22hZa z22hZb (xiLocNZ z22hTa z22hTb)
  ⟨r.2.1, r.1, r.2.2.1, r.2.2.2⟩

end Cx

end TDLean.Constructive
