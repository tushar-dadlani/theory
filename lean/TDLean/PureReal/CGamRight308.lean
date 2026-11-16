/-
  TDLean.PureReal.CGamRight308 -- **H314: the right side of the contour for the `Γ`-factor, and `ξ − G` there is `Δ log ζ`, with no axioms at all** (the parts of `TDLean.Constructive.CxGamRight` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave414.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiSplit308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-- **The strip and disk parameters do not change `ζ`** (from `TDLean.Constructive.CxZetaNear`). -/
theorem zetaC_strip {j j' S S' : Nat} {s s' : C} (hs : ZStrip j s)
    (hS : R.Le (n1 s) (R.ofQ (qn S))) (hs' : ZStrip j' s') (hS' : R.Le (n1 s') (R.ofQ (qn S')))
    (a : Apart s (ofR (R.ofQ 1))) (a' : Apart s' (ofR (R.ofQ 1))) (h : Eqv s s') :
    Eqv (zetaC j S s hs hS a) (zetaC j' S' s' hs' hS' a') :=
  add_respects (inv_resp (add_respects h (eqv_refl _)) _ _) (eta_eqv hs hS hs' hS' h)

theorem sub_back_alg (D Z : C) : Eqv ((D + Z) + -D) Z :=
  ⟨RE.eqvQ [D.re, Z.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) (by decide +kernel),
   RE.eqvQ [D.im, Z.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) (by decide +kernel)⟩

section
variable {j S kj : Nat} {rC r : Rct} (hC : ∀ w, rC.In w → GD j S w) {m : Nat}
  (hsub : ∀ z, r.In z → ∀ w, DB z m w → rC.In w) (hFDj : ∀ w, r.In w → FD j S kj w)

include hsub hFDj in
/-- **`G = ξ/ζ(2w) = K e^{L}`** on the far right edge. -/
theorem gm_xi_ratio {M : Nat} (hM : r.Bd M) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2)
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZ : Q.Le (qn Z0) r.x2)
    (hσ : Q.Le (qn sig0) (r.x2 + r.x2)) (s : Q) (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) :
    Eqv (GmT hC (vp r.x2 r.y1 r.y2 (R.ofQ s)))
      ((ofR (R.ofQ 2) * ofR (R.ofQ 1) * (Gam (2 * 0 + 1) Z0 (ofR (R.ofQ (qn Z0))) w0_re w0_norm *
        cexp (-Sx (ofR (R.ofQ (qn Z0))) w0_re w0_Z))) *
        cexp (Lxi (ofR (R.ofQ 1)) (vp r.x2 r.y1 r.y2 (R.ofQ s))
          ⟨(vp_FD hM hM.x2 h14 hk h1 h2).1, (vp_FD hM hM.x2 h14 hk h1 h2).2.1⟩ (vp_LD1 hM hM.x2 he h1 h2) (vp_Z hZ))) := by
  have hx1 := Q.le_of_lt' r.hx
  have hin := vp_in r hx1 (Q.le_refl r.x2) (R.ofQ s)
  have hw := hFDj _ hin
  have C := FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2)
  have hLD := vp_zLD hM h14 hk hσ h1 h2
  have hx := xi_ratio one11_alg (vp_FD hM hM.x2 h14 hk h1 h2) (vp_LD1 hM hM.x2 he h1 h2) (vp_Z hZ) w0_re w0_norm w0_Z
    (apart_of_re hLD.1)
  have hsp := xi_split_pt hC hw (rB_sub_rC hsub hin)
  have hZZ : Eqv (Zw hw) (zetaC (2 * 1 + 1) ((M + M) + (M + M)) (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s))
      C.1.1 C.1.2 ⟨k, C.2⟩) :=
    zetaC_strip (FD_cdom hw).1.1 (FD_cdom hw).1.2 C.1.1 C.1.2 _ _ (eqv_refl _)
  have eG : Eqv (Xi (vp r.x2 r.y1 r.y2 (R.ofQ s)) * invA _ (apart_of_re hLD.1)) (GmT hC (vp r.x2 r.y1 r.y2 (R.ofQ s))) :=
    eqv_trans (mul_respects hsp (eqv_refl _)) (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _)
      (eqv_trans (mul_respects hZZ (eqv_refl _)) (mul_invA _ _))) (mul_one_eqv _)))
  exact eqv_trans (eqv_symm eG) hx

include hsub hFDj in
/-- **The right side for `G`: `∫ G'/G = L(top) − L(bottom)`**, the main term of `C.xi_rgt_far`. -/
theorem gf_rgt {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (GmT hC (vp r.x2 r.y1 r.y2 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZ : Q.Le (qn Z0) r.x2) (hσ : Q.Le (qn sig0) (r.x2 + r.x2)) :
    Eqv (rRgt ((gfHolo hC hsub).ucs (E' + 1)).2 hM) (dLR hM h14 hk he hZ) := by
  have hx1 := Q.le_of_lt' r.hx
  have hk' : ∀ t, Eqv (wF (GmT hC) (GmTD hC) (E' + 1) (vp r.x2 r.y1 r.y2 t) * I)
      ((GmTD hC (vp r.x2 r.y1 r.y2 t) * I) * invA (GmT hC (vp r.x2 r.y1 r.y2 t)) ⟨c, hlow t⟩) :=
    fun t => eqv_trans (mul_respects (mul_respects (eqv_refl _) (kern0_inv hE (hlow t))) (eqv_refl _)) (ci_alg _ _)
  have hgu1 := uci_congr (vp_uci ((gfHolo hC hsub).ucs (E' + 1)).2 hx1 (Q.le_refl _) M) hk'
  have FDs := fun (s : Q) (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) => vp_FD hM hM.x2 h14 hk h1 h2
  have P := log_ratio_K (γ1 := fun t => GmT hC (vp r.x2 r.y1 r.y2 t))
    (γ1' := fun t => GmTD hC (vp r.x2 r.y1 r.y2 t) * I)
    (B1 := (gfHolo hC hsub).B) (B1' := (gfHolo hC hsub).B') (B2 := 1) (B2' := 0)
    ((vp_derivI (gfHolo hC hsub).der (gfHolo hC hsub).eF hx1 (Q.le_refl _)).sub (Q.le_refl _) (Q.le_refl _))
    (fun _ _ e => (gfHolo hC hsub).eF (vp_resp _ _ _ e)) hlow
    (fun t => (gfHolo hC hsub).bF _ (vp_in r hx1 (Q.le_refl _) t))
    (fun t => R.le_trans (n1_mul_I _) ((gfHolo hC hsub).bF' _ (vp_in r hx1 (Q.le_refl _) t))) hgu1
    (fun _ _ e => mul_respects (mul_respects ((gfHolo hC hsub).eF' (vp_resp _ _ _ e)) (eqv_refl I))
      (inv_resp ((gfHolo hC hsub).eF (vp_resp _ _ _ e)) _ _))
    (one_derivI r.y1 r.y2) (fun _ _ _ => eqv_refl _) one_low (fun _ => one_le_mq1) (fun _ => norm_zero_le0)
    (zero_uci M) (fun _ _ _ => eqv_refl _) r.hy hM.y1 hM.y2 hM1
    (fun s h1 h2 => Lxi (ofR (R.ofQ 1)) (vp r.x2 r.y1 r.y2 (R.ofQ s)) ⟨(FDs s h1 h2).1, (FDs s h1 h2).2.1⟩
      (vp_LD1 hM hM.x2 he h1 h2) (vp_Z hZ))
    (fun s t h1 h2 h3 h4 hst => Lxi_respects (vp_resp _ _ _ (R.ofQ_eqv hst)) _ _ _ _ _ _)
    (W0 := LW3 1 (M + M) 1 (M + M + 1)) ?_ (BL := BLx 1 (M + M) 1 (M + M + 1))
    (fun s h1 h2 => Lxi_bd (Nat.le_trans hM1 (Nat.le_add_right M M)) (Nat.le_add_left 1 _) _ _ _)
    ((ofR (R.ofQ 2) * ofR (R.ofQ 1) * (Gam (2 * 0 + 1) Z0 (ofR (R.ofQ (qn Z0))) w0_re w0_norm *
      cexp (-Sx (ofR (R.ofQ (qn Z0))) w0_re w0_Z)))) ?_
  · have h0 : Eqv (intI _ (zero_uci M) hM.y1 hM.y2) (ofR (R.ofQ 0)) :=
      eqv_trans (intI_congr _ (uciC (ofR (R.ofQ 0)) M) _ _ hM.y1 hM.y2 fun t => zmul_alg _)
        (eqv_trans (intI_const (ofR (R.ofQ 0)) hM1 hM.y1 hM.y2) (zmul_alg _))
    refine eqv_trans (intI_congr _ hgu1 _ _ hM.y1 hM.y2 hk') (eqv_trans (of_sub_eqv P) ?_)
    exact eqv_trans (add_respects h0 (eqv_refl _)) (zero_add' _)
  · intro s t h1 h2 h3 h4 hst
    have hd : R.Le (n1 (vp r.x2 r.y1 r.y2 (R.ofQ t) + -vp r.x2 r.y1 r.y2 (R.ofQ s)))
        (R.ofQ (invSucc (LW3 1 (M + M) 1 (M + M + 1)))) :=
      R.le_trans (n1_vp_sub _ _ _ _ _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
        (R.eqv_symm (ofQ_sub _ _))) (R.abs_ofQ_eqv _))) (R.ofQ_le hst))
    exact R.le_trans (Lxi_close3 one_le_mq1 ⟨(FDs t h3 h4).1, (FDs t h3 h4).2.1⟩ ⟨(FDs s h1 h2).1, (FDs s h1 h2).2.1⟩
      (vp_LD1 hM hM.x2 he h3 h4) (vp_LD1 hM hM.x2 he h1 h2) (vp_Z hZ) (vp_Z hZ) hd)
      (R.ofQ_le (Q.invSucc_anti (by decide)))
  · intro s h1 h2
    exact eqv_trans (mul_respects (eqv_refl _) (inv_one_eqv _)) (eqv_trans (mul_one_eqv _)
      (gm_xi_ratio hC hsub hFDj hM h14 hk he hZ hσ s h1 h2))

include hsub hFDj in
/-- **`∫_{right} ξ'/ξ − ∫_{right} G'/G = Δ log ζ(2w)`.** -/
theorem rgt_xi_sub_g {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlowX : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (Xi (vp r.x2 r.y1 r.y2 t))))
    (hlowG : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (GmT hC (vp r.x2 r.y1 r.y2 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZ : Q.Le (qn Z0) r.x2) (hσ : Q.Le (qn sig0) (r.x2 + r.x2)) :
    Eqv (rRgt ((xiHolo hM).ucs (E' + 1)).2 hM + -rRgt ((gfHolo hC hsub).ucs (E' + 1)).2 hM)
      (zlogR hM h14 hk hσ r.y2 (Q.le_of_lt' r.hy) (Q.le_refl _) +
        -zlogR hM h14 hk hσ r.y1 (Q.le_refl _) (Q.le_of_lt' r.hy)) := by
  have hX := xi_rgt_far hM hM1 hE hlowX h14 hk he hZ hσ
  have hG := gf_rgt hC hsub hFDj hM hM1 hE hlowG h14 hk he hZ hσ
  generalize rRgt ((xiHolo hM).ucs (E' + 1)).2 hM = X at hX ⊢
  generalize rRgt ((gfHolo hC hsub).ucs (E' + 1)).2 hM = Y at hG ⊢
  generalize dLR hM h14 hk he hZ = D at hX hG
  generalize zlogR hM h14 hk hσ r.y2 (Q.le_of_lt' r.hy) (Q.le_refl _) +
    -zlogR hM h14 hk hσ r.y1 (Q.le_refl _) (Q.le_of_lt' r.hy) = Z at hX ⊢
  exact eqv_trans (add_respects hX (neg_respects hG)) (sub_back_alg D Z)

include hsub hFDj in
/-- **`|∫_{y₁}^{y₂} Re(ξ'/ξ − G'/G)(x₂ + it) dt| ≤ 8/2^n`** when `2x₂ ≥ n + 2`, `n ≥ 2`: the imaginary part of
  `C.rgt_xi_sub_g` is `Δ arg ζ`. -/
theorem rgt_im_small {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlowX : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (Xi (vp r.x2 r.y1 r.y2 t))))
    (hlowG : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (GmT hC (vp r.x2 r.y1 r.y2 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZ : Q.Le (qn Z0) r.x2) (hσ : Q.Le (qn sig0) (r.x2 + r.x2))
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (qn (2 + n)) (r.x2 + r.x2)) :
    R.Le (R.abs (rRgt ((xiHolo hM).ucs (E' + 1)).2 hM + -rRgt ((gfHolo hC hsub).ucs (E' + 1)).2 hM).im)
      (R.ofQ (qn 2) * R.ofQ (qn 2 * invSucc (2 ^ n - 1)) + R.ofQ (qn 2) * R.ofQ (qn 2 * invSucc (2 ^ n - 1))) :=
  R.le_of_eqv_of_le (R.abs_respects (rgt_xi_sub_g hC hsub hFDj hM hM1 hE hlowX hlowG h14 hk he hZ hσ).2)
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add (zlogR_im_small hM h14 hk hσ hn hσn _ _ _)
      (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (zlogR_im_small hM h14 hk hσ hn hσn _ _ _))))

end

end C

end TDLean.PureReal
