/-
  TDLean.Constructive.CxHardyFam -- **G7h (Hardy): clamped families**.

  `Δ′ⁿ⁺¹Φ(0)` only sees `Φ` on `[−(n+1), n+1]` (`Cx.dltN_congr_on`), so the families `βⱼ = α + jh` can be clamped to that
  range (`Cx.bJc`): every member then has `2βⱼ` in the strip, which the uniform-continuity witnesses need for *all* `j`,
  while the identities of `dltL`/`dltR`/`dlt_lam` survive unchanged.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyW

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`Δ′ⁿΦ(j₀)` depends only on `Φ` on `[j₀ − n, j₀ + n]`**. -/
theorem dltN_congr_on {c : Cx} (hc : R.Le (norm c) (R.ofQ 1)) (n : Nat) (Φ Ψ : Int → Cx) (j0 : Int)
    (h : ∀ j : Int, -(n : Int) ≤ j - j0 → j - j0 ≤ n → Eqv (Φ j) (Ψ j)) : Eqv (dltN c n Φ j0) (dltN c n Ψ j0) := by
  have z : ∀ j : Int, -(n : Int) ≤ j - j0 → j - j0 ≤ n → R.Le (norm (Φ j + -Ψ j)) (R.ofQ 0) := fun j a b =>
    R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (h j a b) (eqv_refl _)) (sub_self_zero _)))) (R.le_refl _)
  have cl := dltN_close hc n Φ Ψ (R.ofQ 0) j0 z
  exact eqv_of_norm_sub (R.le_trans cl (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 ^ n))) (.const 0)) (e2 := .const 0)
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl]; simp)))

/-- The family clamped to `[−(n+1), n+1]`. -/
def bJc (α h : Q) (n : Nat) (j : Int) : Q :=
  if j < -((n + 1 : Nat) : Int) then bJ α h (-((n + 1 : Nat) : Int))
  else if ((n + 1 : Nat) : Int) < j then bJ α h ((n + 1 : Nat) : Int) else bJ α h j

theorem bJc_eq (α h : Q) (n : Nat) {j : Int} (h1 : -((n + 1 : Nat) : Int) ≤ j - 0) (h2 : j - 0 ≤ ((n + 1 : Nat) : Int)) :
    bJc α h n j = bJ α h j := by
  unfold bJc
  rw [if_neg (by omega), if_neg (by omega)]

theorem bJc_in (α h : Q) (n : Nat) (j : Int) :
    ∃ j' : Int, -((n + 1 : Nat) : Int) ≤ j' - 0 ∧ j' - 0 ≤ ((n + 1 : Nat) : Int) ∧ bJc α h n j = bJ α h j' :=
  if a : j < -((n + 1 : Nat) : Int) then
    ⟨-((n + 1 : Nat) : Int), by omega, by omega, by unfold bJc; rw [if_pos a]⟩
  else if b : ((n + 1 : Nat) : Int) < j then
    ⟨((n + 1 : Nat) : Int), by omega, by omega, by unfold bJc; rw [if_neg a, if_pos b]⟩
  else ⟨j, by omega, by omega, by unfold bJc; rw [if_neg a, if_neg b]⟩

section FamC
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2)

include hy in
/-- **The left side under `Δ′ⁿ⁺¹`, pointwise**, for the clamped family. -/
theorem dltL_pt_c {E : Nat} {α h : Q} {n U T0 M : Nat} (hU : U + 1 ≤ A) (hTM : T0 + (U + 1) ≤ M) {ωL : Nat → Nat}
    (hFL : ∀ j : Int, UC2 (FLs A hy0 hcos E (bJc α h n j) U T0) M ωL)
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ω0 : Nat → Nat} (hK0 : UC2 (Kf A hy0 hcos U 0) M ω0) (t : R) :
    Eqv (dltN (cHf h) (n + 1) (fun j => PhiF (hFL j) hc hd t) 0) (WtF A hy0 hcos E U T0 M hTM hc hd hK0 h α (n + 1) t) := by
  refine eqv_trans (dltN_resp _ (n + 1) (fun j => PhiL_pt A hy0 hcos hy hU hTM (hFL j) hc hd hK0 t) 0) ?_
  refine eqv_trans (dltN_congr_on (cHf_norm h) (n + 1) _ (fun j => _ * wJ α h (clM T0 (clM M t)) j) 0 (fun j a b => by
    show Eqv (_ * eBt (bJc α h n j) _) (_ * eBt (bJ α h j) _)
    rw [bJc_eq α h n a b]; exact eqv_refl _)) ?_
  exact eqv_trans (dltN_cmul _ _ (n + 1) (wJ α h (clM T0 (clM M t))) 0) (mul_respects (eqv_refl _) (dltN_wJ α h _ (n + 1) 0))

include hy in
theorem dltL_c {E : Nat} {α h : Q} {n U T0 M : Nat} (hU : U + 1 ≤ A) (hTM : T0 + (U + 1) ≤ M) {ωL : Nat → Nat}
    (hFL : ∀ j : Int, UC2 (FLs A hy0 hcos E (bJc α h n j) U T0) M ωL)
    (ha : Q.Le (Q.abs (-(mq T0))) (mq M)) (hb : Q.Le (Q.abs (mq T0)) (mq M))
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ω0 : Nat → Nat} (hK0 : UC2 (Kf A hy0 hcos U 0) M ω0) {ωW : Nat → Nat}
    (hW : UCI (WtF A hy0 hcos E U T0 M hTM hc hd hK0 h α (n + 1)) M ωW) :
    Eqv (dltN (cHf h) (n + 1) (fun j => intI (PhiF (hFL j) hc hd) (PhiF_uci (hFL j) hc hd) ha hb) 0) (intI _ hW ha hb) := by
  have hF : ∀ j : Int, UCI (PhiF (hFL j) hc hd) M (fun k => ωL (4 * (M + 1) * (k + 1))) := fun j => PhiF_uci (hFL j) hc hd
  have e := intI_dltN (cHf h) hF ha hb (n + 1) 0 (uci_dltN (cHf h) hF (n + 1) 0)
  exact eqv_trans (eqv_symm e) (intI_congr _ hW ha hb ha hb (dltL_pt_c A hy0 hcos hy hU hTM hFL hc hd hK0))

include hy in
theorem WtF_uci {E : Nat} {α h : Q} {n U T0 M : Nat} (hU : U + 1 ≤ A) (hTM : T0 + (U + 1) ≤ M) {ωL : Nat → Nat}
    (hFL : ∀ j : Int, UC2 (FLs A hy0 hcos E (bJc α h n j) U T0) M ωL)
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ω0 : Nat → Nat} (hK0 : UC2 (Kf A hy0 hcos U 0) M ω0) :
    ∃ ω, UCI (WtF A hy0 hcos E U T0 M hTM hc hd hK0 h α (n + 1)) M ω :=
  ⟨_, uci_congr (uci_dltN (cHf h) (fun j => PhiF_uci (hFL j) hc hd) (n + 1) 0) (dltL_pt_c A hy0 hcos hy hU hTM hFL hc hd hK0)⟩

/-- **The right side under `Δ′ⁿ⁺¹`, pointwise**, for the clamped family. -/
theorem dltR_pt_c {E : Nat} {α h : Q} {n U T0 M : Nat} {ωR : Nat → Nat}
    (hFR : ∀ j : Int, UC2 (FRs A hy0 hcos E (bJc α h n j) U T0) M ωR)
    (ha : Q.Le (Q.abs (-(mq T0))) (mq M)) (hb : Q.Le (Q.abs (mq T0)) (mq M))
    {ωG : Nat → Nat} (hGP : UC2 (GPk E U T0) M ωG) (s : R) :
    Eqv (dltN (cHf h) (n + 1) (fun j => PsiF (hFR j) ha hb s) 0)
      (GsF E U T0 M hGP ha hb s * (ofR (R.ofQ (-(invSucc 1))) *
        dltN (cHf h) (n + 1) (EJ A hy0 hcos α h (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (clM M s))) 0)) := by
  refine eqv_trans (dltN_resp _ (n + 1) (fun j => eqv_trans (PsiR_pt A hy0 hcos (hFR j) ha hb hGP s) (mul_comm _ _)) 0) ?_
  refine eqv_trans (dltN_congr_on (cHf_norm h) (n + 1) _
    (fun j => GsF E U T0 M hGP ha hb s * HJ A hy0 hcos α h (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (clM M s)) j) 0
    (fun j a b => by
      show Eqv (_ * HT A hy0 hcos (hp (bJc α h n j + bJc α h n j) _ _ _)) (_ * HT A hy0 hcos ⟨_, R.ofQ (bJ α h j + bJ α h j)⟩)
      rw [bJc_eq α h n a b]; exact eqv_refl _)) ?_
  exact eqv_trans (dltN_cmul _ _ (n + 1) (HJ A hy0 hcos α h _) 0) (mul_respects (eqv_refl _) (dltN_HJ A hy0 hcos α h _ n 0))

theorem dltR_c {E : Nat} {α h : Q} {n U T0 M : Nat} {ωR : Nat → Nat}
    (hFR : ∀ j : Int, UC2 (FRs A hy0 hcos E (bJc α h n j) U T0) M ωR)
    (ha : Q.Le (Q.abs (-(mq T0))) (mq M)) (hb : Q.Le (Q.abs (mq T0)) (mq M))
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ωG : Nat → Nat} (hGP : UC2 (GPk E U T0) M ωG) {ωW : Nat → Nat}
    (hW : UCI (fun s => GsF E U T0 M hGP ha hb s * (ofR (R.ofQ (-(invSucc 1))) *
        dltN (cHf h) (n + 1) (EJ A hy0 hcos α h (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (clM M s))) 0)) M ωW) :
    Eqv (dltN (cHf h) (n + 1) (fun j => intI (PsiF (hFR j) ha hb) (PsiF_uci (hFR j) ha hb) hc hd) 0) (intI _ hW hc hd) := by
  have hF : ∀ j : Int, UCI (PsiF (hFR j) ha hb) M (fun k => ωR (4 * (M + 1) * (k + 1))) := fun j => PsiF_uci (hFR j) ha hb
  have e := intI_dltN (cHf h) hF hc hd (n + 1) 0 (uci_dltN (cHf h) hF (n + 1) 0)
  exact eqv_trans (eqv_symm e) (intI_congr _ hW hc hd hc hd (dltR_pt_c A hy0 hcos hFR ha hb hGP))

theorem RtF_uci {E : Nat} {α h : Q} {n U T0 M : Nat} {ωR : Nat → Nat}
    (hFR : ∀ j : Int, UC2 (FRs A hy0 hcos E (bJc α h n j) U T0) M ωR)
    (ha : Q.Le (Q.abs (-(mq T0))) (mq M)) (hb : Q.Le (Q.abs (mq T0)) (mq M))
    {ωG : Nat → Nat} (hGP : UC2 (GPk E U T0) M ωG) :
    ∃ ω, UCI (fun s => GsF E U T0 M hGP ha hb s * (ofR (R.ofQ (-(invSucc 1))) *
        dltN (cHf h) (n + 1) (EJ A hy0 hcos α h (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (clM M s))) 0)) M ω :=
  ⟨_, uci_congr (uci_dltN (cHf h) (fun j => PsiF_uci (hFR j) ha hb) (n + 1) 0) (dltR_pt_c A hy0 hcos hFR ha hb hGP)⟩

include hy in
/-- **The family combination** for the clamped family. -/
theorem dlt_lam_c {E : Nat} {α h : Q} {Bβ U A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hUA : U + 1 ≤ A')
    (hU' : U + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0) {Yb : Nat} {T0 M : Nat} (hTM : T0 + (U + 1) ≤ M) (n : Nat)
    (hfam : ∀ j : Int, -((n + 1 : Nat) : Int) ≤ j - 0 → j - 0 ≤ ((n + 1 : Nat) : Int) →
      Q.Le (Q.abs (bJ α h j)) (mq Bβ) ∧ Q.Lt 0 (bJ α h j + bJ α h j) ∧ Q.Le (bJ α h j + bJ α h j) y1 ∧
        Q.Le (bJ α h j + bJ α h j) (mq Yb))
    (ha : Q.Le (Q.abs (-(mq T0))) (mq M)) (hb : Q.Le (Q.abs (mq T0)) (mq M))
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ωL ωR : Nat → Nat} (hFL : ∀ j : Int, UC2 (FLs A hy0 hcos E (bJc α h n j) U T0) M ωL)
    (hFR : ∀ j : Int, UC2 (FRs A hy0 hcos E (bJc α h n j) U T0) M ωR) :
    R.Le (norm (dltN (cHf h) (n + 1) (fun j => intI (PhiF (hFL j) hc hd) (PhiF_uci (hFL j) hc hd) ha hb) 0 +
      -dltN (cHf h) (n + 1) (fun j => intI (PsiF (hFR j) ha hb) (PsiF_uci (hFR j) ha hb) hc hd) 0))
      (R.ofQ (mq (2 ^ (n + 1))) * errL A C0 Bβ T0 U y1) := by
  refine dltN_close (cHf_norm h) (n + 1) _ _ _ 0 fun j h1 h2 => ?_
  obtain ⟨hβ, hyp, hyy, hyB⟩ := hfam j h1 h2
  have e := bJc_eq α h n h1 h2
  have hβ' : Q.Le (Q.abs (bJc α h n j)) (mq Bβ) := by rw [e]; exact hβ
  have hyp' : Q.Lt 0 (bJc α h n j + bJc α h n j) := by rw [e]; exact hyp
  have hyy' : Q.Le (bJc α h n j + bJc α h n j) y1 := by rw [e]; exact hyy
  have hyB' : Q.Le (bJc α h n j + bJc α h n j) (mq Yb) := by rw [e]; exact hyB
  have l := lam_shift A hy0 hcos hy hβ' hm hA hUA hU' hy1 hyp' hyy' hyB' hTM ha hb hc hd (hFL j) (hFR j)
  have mono := lamCt_mono A C0 Bβ T0 U (Q.le_of_lt hyp') hyy'
  have q0 := R.ofQ_le (abs_nonneg (mq T0 - -(mq T0)))
  exact R.le_trans l (R.add_le_add (R.mul_le_mul_nonneg mono q0) (R.mul_le_mul_nonneg mono q0))

end FamC

end Cx

end TDLean.Constructive
