/-
  TDLean.Constructive.CxHardyTrans -- **G6g (Hardy): `Δ′` commutes with integrals**.

  For a family of uniformly continuous `F_j`, `∫ Δ′ⁿ(F_·)(t) dt = Δ′ⁿ(∫F_·)` (`Cx.intI_dltN`): `Δ′` is a finite
  linear combination.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGaussTail

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem add4_alg' (A B C D : Cx) : Eqv ((A + B) + -(C + D)) ((A + -C) + (B + -D)) :=
  ⟨RE.eqv [A.re, B.re, C.re, D.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qring,
    RE.eqv [A.im, B.im, C.im, D.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qring⟩

/-- The modulus of `Δ′F`. -/
def dltω (c : Cx) (ω : Int → Nat → Nat) (j0 : Int) (k : Nat) : Nat :=
  (ω (j0 + 1) (cxM (ofR (R.ofQ (invSucc 1))) * (2 * (2 * k + 1) + 1 + 1)) +
    ω (j0 - 1) (cxM (ofR (R.ofQ (invSucc 1))) * (2 * (2 * k + 1) + 1 + 1))) + ω j0 (cxM c * (2 * k + 1 + 1))

/-- `Δ′` of a family of uniformly continuous functions is uniformly continuous. -/
theorem uci_dlt (c : Cx) {F : Int → R → Cx} {M : Nat} {ω : Int → Nat → Nat} (hF : ∀ j, UCI (F j) M (ω j)) (j0 : Int) :
    UCI (fun t => dlt c (fun j => F j t) j0) M (dltω c ω j0) := by
  have h := uci_add (uci_add (uci_cmul (ofR (R.ofQ (invSucc 1))) (hF (j0 + 1))) (uci_cmul (ofR (R.ofQ (invSucc 1))) (hF (j0 - 1))))
    (uci_neg (uci_cmul c (hF j0)))
  unfold dltω; unfold dlt; exact h

/-- **`∫ Δ′F = Δ′∫F`.** -/
theorem intI_dlt (c : Cx) {F : Int → R → Cx} {M : Nat} {ω : Int → Nat → Nat} (hF : ∀ j, UCI (F j) M (ω j)) (j0 : Int)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) {ω' : Nat → Nat}
    (h : UCI (fun t => dlt c (fun j => F j t) j0) M ω') :
    Eqv (intI _ h ha hb) (dlt c (fun j => intI (F j) (hF j) ha hb) j0) := by
  have u1 := uci_cmul (ofR (R.ofQ (invSucc 1))) (hF (j0 + 1))
  have u2 := uci_cmul (ofR (R.ofQ (invSucc 1))) (hF (j0 - 1))
  have u3 := uci_cmul c (hF j0)
  have u12 := uci_add u1 u2
  have u3n := uci_neg u3
  have uall := uci_add u12 u3n
  refine eqv_trans (intI_congr h uall ha hb ha hb (fun _ => eqv_refl _)) ?_
  refine eqv_trans (intI_add u12 u3n uall ha hb) ?_
  refine add_respects (eqv_trans (intI_add u1 u2 u12 ha hb) (add_respects (intI_cmul _ (hF _) u1 ha hb)
    (intI_cmul _ (hF _) u2 ha hb))) (eqv_trans (intI_neg u3 u3n ha hb) (neg_respects (intI_cmul _ (hF _) u3 ha hb)))

/-- The moduli of `Δ′ⁿF`. -/
def dltNω (c : Cx) (ω : Int → Nat → Nat) : Nat → Int → Nat → Nat
  | 0 => ω
  | n + 1 => dltω c (dltNω c ω n)

theorem uci_dltN (c : Cx) {F : Int → R → Cx} {M : Nat} {ω : Int → Nat → Nat} (hF : ∀ j, UCI (F j) M (ω j)) :
    ∀ n j0, UCI (fun t => dltN c n (fun j => F j t) j0) M (dltNω c ω n j0)
  | 0, j0 => hF j0
  | n + 1, j0 => uci_dlt c (F := fun j t => dltN c n (fun j => F j t) j) (uci_dltN c hF n) j0

/-- **`∫ Δ′ⁿF = Δ′ⁿ∫F`.** -/
theorem intI_dltN (c : Cx) {F : Int → R → Cx} {M : Nat} {ω : Int → Nat → Nat} (hF : ∀ j, UCI (F j) M (ω j))
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    ∀ (n : Nat) (j0 : Int) {ω' : Nat → Nat} (h : UCI (fun t => dltN c n (fun j => F j t) j0) M ω'),
      Eqv (intI _ h ha hb) (dltN c n (fun j => intI (F j) (hF j) ha hb) j0)
  | 0, j0, _, h => intI_congr h (hF j0) ha hb ha hb (fun _ => eqv_refl _)
  | n + 1, j0, _, h => by
    refine eqv_trans (intI_dlt c (F := fun j t => dltN c n (fun j => F j t) j) (uci_dltN c hF n) j0 ha hb h) ?_
    exact dlt_resp c (fun j => intI_dltN c hF ha hb n j (uci_dltN c hF n j)) j0

/-! ### Moduli uniform in `β` -/

section Unif
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2)

include hy in
theorem uc2_Kf_u {U M : Nat} (hU : U + 1 ≤ A) (hUM : U + 1 ≤ M) :
    ∃ ω, ∀ y : Q, Q.Le 0 y → Q.Le y y0 → UC2 (Kf A hy0 hcos U y) M ω := by
  obtain ⟨ωH, hH⟩ := HT_ucs A hy0 hcos hy
  refine ⟨_, fun y hy1 hyy => uc2_mul (uc2_of_s (fun k s s' _ _ h =>
    hH k _ _ (hp_box A hy0 hU hy1 hyy s) (hp_box A hy0 hU hy1 hyy s') (R.le_trans (norm_hp_sub _ _ _ s s') h)))
    (uc2_phU U M hUM) (fun _ s _ _ => HT_bd A hy0 hcos hy (hp_box A hy0 hU hy1 hyy s)) (fun t s _ _ => phH_norm t (clU U s))⟩

include hy in
theorem uc2_FR_u (E : Nat) {U T0 M : Nat} (hU : U + 1 ≤ A) (hTM : T0 + (U + 1) ≤ M) :
    ∃ ω, ∀ β : Q, Q.Le 0 (β + β) → Q.Le (β + β) y0 → UC2 (FRs A hy0 hcos E β U T0) M ω := by
  obtain ⟨ωK, hK⟩ := uc2_Kf_u A hy0 hcos hy hU (show U + 1 ≤ M by omega)
  have hz0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 0)) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg 0))
  have hg := gHr_locuc (invE_norm E) hz0 M
  refine ⟨_, fun β h1 h2 => uc2_clampT (uc2_mul (uc2_of_t hg) (hK _ h1 h2) (fun t _ _ _ => gEa_norm (R.ofQ_le (invSucc_nonneg _)) t)
    (fun t s _ _ => Kf_bd A hy0 hcos hy hU h1 h2 t s)) (show T0 ≤ M by omega)⟩

include hy in
theorem uc2_FL_u (E : Nat) {Bβ U T0 M : Nat} (hU : U + 1 ≤ A) (hTM : T0 + (U + 1) ≤ M) :
    ∃ ω, ∀ β : Q, Q.Le (Q.abs β) (mq Bβ) → UC2 (FLs A hy0 hcos E β U T0) M ω := by
  obtain ⟨ωK, hK⟩ := uc2_Kf_u A hy0 hcos hy hU (show U + 1 ≤ M by omega)
  have hz0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 0)) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg 0))
  have hg := gHr_locuc (invE_norm E) hz0 M
  refine ⟨_, fun β hβ => uc2_clampT (uc2_mul (uc2_mul (uc2_of_t hg) (uc2_of_t (uci_eBt hβ M))
    (fun t _ _ _ => gEa_norm (R.ofQ_le (invSucc_nonneg _)) t) (fun t _ ht _ => eBt_norm hβ ht))
    (hK 0 (Q.le_refl 0) hy0) (fun t _ ht _ => bd_mul (gEa_norm (R.ofQ_le (invSucc_nonneg _)) t) (eBt_norm hβ ht))
    (fun t s _ _ => Kf_bd A hy0 hcos hy hU (Q.le_refl 0) hy0 t s)) (show T0 ≤ M by omega)⟩

end Unif

/-! ### The two sides as families -/

section Fam
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2)

theorem fam_alg (g e B : Cx) : Eqv ((g * e) * B) ((g * B) * e) := swap_mul3 _ _ _

include hy in
/-- **The left side at one `t`**: `∫_s F_L(t, s) ds = e^{−εt²}e^{βt}·Bot(t)`. -/
theorem PhiL_pt {E : Nat} {β : Q} {U T0 M : Nat} (hU : U + 1 ≤ A) (hTM : T0 + (U + 1) ≤ M)
    {ωL : Nat → Nat} (hFL : UC2 (FLs A hy0 hcos E β U T0) M ωL)
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ω0 : Nat → Nat} (hK0 : UC2 (Kf A hy0 hcos U 0) M ω0) (t : R) :
    Eqv (PhiF hFL hc hd t)
      ((gEa (R.ofQ (invSucc E)) (clM T0 (clM M t)) * intI (Kf A hy0 hcos U 0 (clM T0 (clM M t)))
        (uci_slice hK0 (R.le_trans (clM_abs T0 _) (R.ofQ_le (rHk_q2' (show T0 ≤ M by omega))))) hc hd) *
        eBt β (clM T0 (clM M t))) :=
  eqv_trans (intI_cmul _ (uci_slice hK0 (R.le_trans (clM_abs T0 _) (R.ofQ_le (rHk_q2' (show T0 ≤ M by omega))))) (uc2_v hFL t) hc hd)
    (fam_alg _ _ _)

include hy in
/-- **The left side under `Δ′ⁿ`**: `Δ′ⁿ∫_t∫_s F_L = ∫_t e^{−εt²}Bot(t)(cosh ht − cos(h/2))ⁿe^{αt}`. -/
theorem dltL {E : Nat} {α h : Q} {U T0 M : Nat} (hU : U + 1 ≤ A) (hTM : T0 + (U + 1) ≤ M) {ωL : Nat → Nat}
    (hFL : ∀ j : Int, UC2 (FLs A hy0 hcos E (bJ α h j) U T0) M ωL)
    (ha : Q.Le (Q.abs (-(mq T0))) (mq M)) (hb : Q.Le (Q.abs (mq T0)) (mq M))
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ω0 : Nat → Nat} (hK0 : UC2 (Kf A hy0 hcos U 0) M ω0) (n : Nat) {ωW : Nat → Nat}
    (hW : UCI (fun t => (gEa (R.ofQ (invSucc E)) (clM T0 (clM M t)) * intI (Kf A hy0 hcos U 0 (clM T0 (clM M t)))
        (uci_slice hK0 (R.le_trans (clM_abs T0 _) (R.ofQ_le (rHk_q2' (show T0 ≤ M by omega))))) hc hd) *
        (pow (lamTh h (clM T0 (clM M t))) n * wJ α h (clM T0 (clM M t)) 0)) M ωW) :
    Eqv (dltN (cHf h) n (fun j => intI (PhiF (hFL j) hc hd) (PhiF_uci (hFL j) hc hd) ha hb) 0) (intI _ hW ha hb) := by
  have hF : ∀ j : Int, UCI (PhiF (hFL j) hc hd) M (fun k => ωL (4 * (M + 1) * (k + 1))) := fun j => PhiF_uci (hFL j) hc hd
  have e := intI_dltN (cHf h) hF ha hb n 0 (uci_dltN (cHf h) hF n 0)
  refine eqv_trans (eqv_symm e) (intI_congr _ hW ha hb ha hb fun t => ?_)
  refine eqv_trans (dltN_resp _ n (fun j => PhiL_pt A hy0 hcos hy hU hTM (hFL j) hc hd hK0 t) 0) ?_
  exact eqv_trans (dltN_cmul _ _ n (wJ α h (clM T0 (clM M t))) 0) (mul_respects (eqv_refl _) (dltN_wJ α h _ n 0))

/-- The Gaussian-phase kernel `e^{−εt²}e^{its/2}`, `t` clamped. -/
abbrev GPk (E U T0 : Nat) (t s : R) : Cx := gEa (R.ofQ (invSucc E)) (clM T0 t) * phH (clM T0 t) (clU U s)

theorem uc2_GP (E : Nat) {U T0 M : Nat} (hTM : T0 + (U + 1) ≤ M) : ∃ ω, UC2 (GPk E U T0) M ω := by
  have hz0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 0)) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg 0))
  have hg := gHr_locuc (invE_norm E) hz0 M
  exact ⟨_, uc2_clampT (uc2_mul (uc2_of_t hg) (uc2_phU U M (show U + 1 ≤ M by omega))
    (fun t _ _ _ => gEa_norm (R.ofQ_le (invSucc_nonneg _)) t) (fun t s _ _ => phH_norm t (clU U s))) (show T0 ≤ M by omega)⟩

/-- **The right side at one `s`**: `∫_t F_R(t, s) dt = H(s + 2iβ)·G(s)`. -/
theorem PsiR_pt {E : Nat} {β : Q} {U T0 M : Nat} {ωR : Nat → Nat} (hFR : UC2 (FRs A hy0 hcos E β U T0) M ωR)
    (ha : Q.Le (Q.abs (-(mq T0))) (mq M)) (hb : Q.Le (Q.abs (mq T0)) (mq M))
    {ωG : Nat → Nat} (hGP : UC2 (GPk E U T0) M ωG) (s : R) :
    Eqv (PsiF hFR ha hb s)
      (HT A hy0 hcos (hp (β + β) (-(mq (U + 1))) (mq (U + 1)) (clM M s)) *
        intI (fun t => GPk E U T0 t (clM M s)) (uc2_t hGP s) ha hb) := by
  have hc := uci_cmul (HT A hy0 hcos (hp (β + β) (-(mq (U + 1))) (mq (U + 1)) (clM M s))) (uc2_t hGP s)
  exact eqv_trans (intI_congr (uc2_t hFR s) hc ha hb ha hb (fun t => mul_lcomm _ _ _)) (intI_cmul _ (uc2_t hGP s) hc ha hb)

/-- **The right side under `Δ′ⁿ⁺¹`**: only `−½Δ′ⁿ⁺¹E(s + 2iβ)·G(s)` survives. -/
theorem dltR {E : Nat} {α h : Q} {U T0 M : Nat} {ωR : Nat → Nat}
    (hFR : ∀ j : Int, UC2 (FRs A hy0 hcos E (bJ α h j) U T0) M ωR)
    (ha : Q.Le (Q.abs (-(mq T0))) (mq M)) (hb : Q.Le (Q.abs (mq T0)) (mq M))
    (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ωG : Nat → Nat} (hGP : UC2 (GPk E U T0) M ωG) (n : Nat) {ωW : Nat → Nat}
    (hW : UCI (fun s => intI (fun t => GPk E U T0 t (clM M s)) (uc2_t hGP s) ha hb *
        (ofR (R.ofQ (-(invSucc 1))) * dltN (cHf h) (n + 1) (EJ A hy0 hcos α h (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (clM M s))) 0)) M ωW) :
    Eqv (dltN (cHf h) (n + 1) (fun j => intI (PsiF (hFR j) ha hb) (PsiF_uci (hFR j) ha hb) hc hd) 0) (intI _ hW hc hd) := by
  have hF : ∀ j : Int, UCI (PsiF (hFR j) ha hb) M (fun k => ωR (4 * (M + 1) * (k + 1))) := fun j => PsiF_uci (hFR j) ha hb
  have e := intI_dltN (cHf h) hF hc hd (n + 1) 0 (uci_dltN (cHf h) hF (n + 1) 0)
  refine eqv_trans (eqv_symm e) (intI_congr _ hW hc hd hc hd fun s => ?_)
  refine eqv_trans (dltN_resp _ (n + 1) (fun j => eqv_trans (PsiR_pt A hy0 hcos (hFR j) ha hb hGP s) (mul_comm _ _)) 0) ?_
  exact eqv_trans (dltN_cmul _ _ (n + 1) (HJ A hy0 hcos α h (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (clM M s))) 0)
    (mul_respects (eqv_refl _) (dltN_HJ A hy0 hcos α h _ n 0))

end Fam

end Cx

end TDLean.Constructive
