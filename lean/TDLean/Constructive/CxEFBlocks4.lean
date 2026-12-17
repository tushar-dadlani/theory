/-
  TDLean.Constructive.CxEFBlocks4 -- **W328: EF9d, the boundary of the left rectangle, side by side**.

  * `Cx.join_gen2`: `Cx.join_gen` with each of the five boundary pieces of the left rectangle carrying its own
    bound (instead of one supremum over the whole rectangle);
  * `Cx.left_side_bd`: the left side `Re s = x₁`, `|t| ≤ Y`, of a rectangle made of a stack of boxes above `y₀`, a
    low box `|t| ≤ y₀` and the mirror image of the stack: `‖∫‖ ≤ S + (low piece) + S`, `S = Σ_k sup_k·length_k`
    over the stack's boxes (`Cx.vstack_bd`), the mirror half by reflection (`Cx.vint_conj`);
  * `Cx.right_hi_bd`, `Cx.right_lo_bd`: the two ends `y₂ ≤ |t| ≤ Y` of the right side `Re s = 9/8`, both bounded by the top box's
    side (the lower one by reflection).

  All statements are generic in the heights (no concrete line constants), so they instantiate syntactically.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFBlocks3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable {Hl Fr : Cx → Cx} (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (Hl a) (Hl b))
  {X M : Nat} {Y c y2 : Q} {hY : Q.Lt (-Y) Y} {hc : Q.Lt σc c} {hy : Q.Lt (-y2) y2}
  (h1 : Q.Lt (-Y) (-y2)) (h2 : Q.Lt y2 Y)
  {ω1 ω2 : Nat → Nat} (hl : UCS (boxT X (-Y) Y hY).In Hl ω1) (hr : UCS (rrT c y2 hc hy).In Fr ω2)
  (hMl : (boxT X (-Y) Y hY).Bd M) (hMr : (rrT c y2 hc hy).Bd M)
  (hag : ∀ z, (rrT c y2 hc hy).In z → (boxT X (-Y) Y hY).In z → R.Le (R.ofQ σc) z.re → Eqv (Fr z) (Hl z))
  (hzero : Eqv (rint Fr (rrT c y2 hc hy) hr hMr) (ofR (R.ofQ 0)))
  {CR : R} (hCR : R.Le (R.ofQ 0) CR)
  (hbr : ∀ t, R.Le (norm (Fr (hp (-y2) σc c t))) CR ∧ R.Le (norm (Fr (hp y2 σc c t))) CR)
  {A1 A2 A3 A4 A5 : R}
  (hBl : R.Le (norm (intI (fun t => Hl (hp (-Y) (invSucc X) σc t)) (hp_uci hl (Q.le_refl _) (Q.le_of_lt hY) M)
    hMl.x1 hMl.x2)) A1)
  (hRlo : R.Le (norm (intI (fun t => Hl (vp σc (-Y) Y t) * cI) (vp_uci hl (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) M)
    hMl.y1 hMr.y1)) A2)
  (hRhi : R.Le (norm (intI (fun t => Hl (vp σc (-Y) Y t) * cI) (vp_uci hl (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) M)
    hMr.y2 hMl.y2)) A3)
  (hTl : R.Le (norm (intI (fun t => Hl (hp Y (invSucc X) σc t)) (hp_uci hl (Q.le_of_lt hY) (Q.le_refl _) M)
    hMl.x1 hMl.x2)) A4)
  (hLl : R.Le (norm (intI (fun t => Hl (vp (invSucc X) (-Y) Y t) * cI) (vp_uci hl (Q.le_refl _) (Q.le_of_lt (qlt_X X)) M)
    hMl.y1 hMl.y2)) A5)
include hHe h1 h2 hag hzero hCR hbr hBl hRlo hRhi hTl hLl

/-- **Joining the two contours**, each boundary piece of the left rectangle with its own bound. -/
theorem join_gen2 :
    R.Le (norm (intI (fun t => Fr (vp c (-y2) y2 t) * cI) (vp_uci hr (Q.le_of_lt hc) (Q.le_refl _) M)
        hMr.y1 hMr.y2 + -rint Hl (boxT X (-Y) Y hY) hl hMl))
      (A1 + A2 + A3 + A4 + A5 + pieceB CR σc c + pieceB CR σc c) := by
  have hge : ∀ s t : R, R.Eqv s t → Eqv (Hl (vp σc (-Y) Y s) * cI) (Hl (vp σc (-Y) Y t) * cI) :=
    fun s t h => mul_respects (hHe (vp_resp _ _ _ h)) (eqv_refl _)
  have uR := vp_uci hl (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) M
  have hy2Y : Q.Lt (-y2) Y := Q.lt_trans hy h2
  have sp1 := intI_split uR hge hMl.y1 hMr.y1 hMl.y2 h1 hy2Y
  have sp2 := intI_split uR hge hMr.y1 hMr.y2 hMl.y2 hy h2
  have uL := vp_uci hr (Q.le_refl σc) (Q.le_of_lt hc) M
  have mid := intI_congr_on uR uL hMr.y1 hMr.y2 hMr.y1 hMr.y2 (Q.le_of_lt hy) fun q hq1 hq2 => by
    have e := vp_clampq (x := σc) (Q.le_trans (Q.le_of_lt h1) hq1) (Q.le_trans hq2 (Q.le_of_lt h2)) hq1 hq2
    have hzr : (rrT c y2 hc hy).In (vp σc (-y2) y2 (R.ofQ q)) :=
      vp_in (rrT c y2 hc hy) (Q.le_refl σc) (Q.le_of_lt hc) (R.ofQ q)
    have hzl : (boxT X (-Y) Y hY).In (vp σc (-y2) y2 (R.ofQ q)) :=
      Rct.In_respects e (vp_in (boxT X (-Y) Y hY) (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) (R.ofQ q))
    exact mul_respects (eqv_trans (hHe e) (eqv_symm (hag _ hzr hzl (R.le_refl _)))) (eqv_refl _)
  have eI : Eqv (rint Hl (boxT X (-Y) Y hY) hl hMl)
      (intI (fun t => Hl (hp (-Y) (invSucc X) σc t)) (hp_uci hl (Q.le_refl _) (Q.le_of_lt hY) M) hMl.x1 hMl.x2 +
        (intI (fun t => Hl (vp σc (-Y) Y t) * cI) uR hMl.y1 hMr.y1 +
          (intI (fun t => Fr (vp σc (-y2) y2 t) * cI) uL hMr.y1 hMr.y2 +
            intI (fun t => Hl (vp σc (-Y) Y t) * cI) uR hMr.y2 hMl.y2)) +
        -intI (fun t => Hl (hp Y (invSucc X) σc t)) (hp_uci hl (Q.le_of_lt hY) (Q.le_refl _) M) hMl.x1 hMl.x2 +
        -intI (fun t => Hl (vp (invSucc X) (-Y) Y t) * cI) (vp_uci hl (Q.le_refl _) (Q.le_of_lt (qlt_X X)) M)
          hMl.y1 hMl.y2) :=
    add_respects (add_respects (add_respects (eqv_refl _) (eqv_trans sp1 (add_respects (eqv_refl _)
      (eqv_trans sp2 (add_respects mid (eqv_refl _)))))) (eqv_refl _)) (eqv_refl _)
  have eJ := eqv_trans (add_respects (eqv_refl _) (neg_respects eI)) (join_alg _ _ _ _ _
    (intI (fun t => Fr (hp (-y2) σc c t)) (hp_uci hr (Q.le_refl _) (Q.le_of_lt hy) M) hMr.x1 hMr.x2)
    (intI (fun t => Fr (vp c (-y2) y2 t) * cI) (vp_uci hr (Q.le_of_lt hc) (Q.le_refl _) M) hMr.y1 hMr.y2)
    (intI (fun t => Fr (hp y2 σc c t)) (hp_uci hr (Q.le_of_lt hy) (Q.le_refl _) M) hMr.x1 hMr.x2) _)
  have eZ := eqv_trans eJ (eqv_trans (add_respects (eqv_refl _) hzero) (eqv_symm (add_zero' _)))
  refine R.le_of_eqv_of_le (norm_respects eZ) (norm7 hBl hRlo hRhi hTl hLl ?_ ?_)
  · exact intI_bound_R _ _ _ hCR fun t _ => (hbr t).1
  · exact intI_bound_R _ _ _ hCR fun t _ => (hbr t).2

end

theorem qneg_neg2 (a : Q) : Q.Eqv (-(-a)) a := by unfold Q.Eqv; simp only [neg_num, neg_den]; iring

section
variable {Hl : Cx → Cx} (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (Hl a) (Hl b)) {X M N : Nat} {y : Nat → Q}
  (hy : ∀ k, Q.Lt (y k) (y (k + 1))) (h0 : Q.Lt (-y 0) (y 0)) {hY : Q.Lt (-y (N + 1)) (y (N + 1))}
  {ω : Nat → Nat} (hl : UCS (boxT X (-y (N + 1)) (y (N + 1)) hY).In Hl ω)
  (hMl : (boxT X (-y (N + 1)) (y (N + 1)) hY).Bd M) (hyM : ∀ k, k ≤ N + 1 → Q.Le (Q.abs (y k)) (mq M))
  (hFc : ∀ s, (rtall (qlt_X X) hy N).In s → Eqv (Hl (conj s)) (conj (Hl s)))
  (C : Nat → R) (hC : ∀ k, R.Le (R.ofQ 0) (C k))
  (hb : ∀ k, k ≤ N → ∀ t, R.Le (norm (Hl (vp (invSucc X) (y k) (y (k + 1)) t))) (C k))
  {CL : R} (hCL : R.Le (R.ofQ 0) CL) (hlow : ∀ t, R.Le (norm (Hl (vp (invSucc X) (-y 0) (y 0) t))) CL)
include hHe h0 hyM hFc hC hb hCL hlow

/-- **The left side** of a rectangle made of a stack, a low box and the mirror image of the stack. -/
theorem left_side_bd :
    R.Le (norm (intI (fun t => Hl (vp (invSucc X) (-y (N + 1)) (y (N + 1)) t) * cI)
        (vp_uci hl (Q.le_refl _) (Q.le_of_lt (qlt_X X)) M) hMl.y1 hMl.y2))
      (rsumK (fun k => pieceB (C k) (y k) (y (k + 1))) (N + 1) + pieceB CL (-y 0) (y 0) +
        rsumK (fun k => pieceB (C k) (y k) (y (k + 1))) (N + 1)) := by
  have hYt : Q.Lt (y 0) (y (N + 1)) := rtall_lt hy N
  have hny : Q.Le (-y (N + 1)) (y 0) := Q.le_of_lt (Q.lt_trans (q_neg_lt hYt) h0)
  have hny' : Q.Le (-y 0) (y (N + 1)) := Q.le_of_lt (Q.lt_trans h0 hYt)
  have inT : ∀ z, (rtall (qlt_X X) hy N).In z → (boxT X (-y (N + 1)) (y (N + 1)) hY).In z := fun z hz =>
    ⟨hz.1, R.le_trans (R.ofQ_le hny) hz.2.1, hz.2.2⟩
  have inC : ∀ z, (rconj (rtall (qlt_X X) hy N)).In z → (boxT X (-y (N + 1)) (y (N + 1)) hY).In z := fun z hz =>
    ⟨hz.1, hz.2.1, R.le_trans hz.2.2 (R.ofQ_le hny')⟩
  have inL : ∀ z, (boxT X (-y 0) (y 0) h0).In z → (boxT X (-y (N + 1)) (y (N + 1)) hY).In z := fun z hz =>
    ⟨hz.1, R.le_trans (R.ofQ_le (Q.le_of_lt (q_neg_lt hYt))) hz.2.1, R.le_trans hz.2.2 (R.ofQ_le (Q.le_of_lt hYt))⟩
  have hT : UCS (rtall (qlt_X X) hy N).In Hl ω := UCS.mono inT hl
  have hCc : UCS (rconj (rtall (qlt_X X) hy N)).In Hl ω := UCS.mono inC hl
  have hLo : UCS (boxT X (-y 0) (y 0) h0).In Hl ω := UCS.mono inL hl
  have hge : ∀ s t : R, R.Eqv s t →
      Eqv (Hl (vp (invSucc X) (-y (N + 1)) (y (N + 1)) s) * cI) (Hl (vp (invSucc X) (-y (N + 1)) (y (N + 1)) t) * cI) :=
    fun s t h => mul_respects (hHe (vp_resp _ _ _ h)) (eqv_refl _)
  have ug := vp_uci hl (Q.le_refl _) (Q.le_of_lt (qlt_X X)) M
  have a0 := hMl.y1
  have aY := hMl.y2
  have ap := hyM 0 (Nat.zero_le _)
  have am := qabs_neg_le ap
  have aN := hyM (N + 1) (Nat.le_refl _)
  have sp1 := intI_split ug hge a0 am aY (q_neg_lt hYt) (Q.lt_trans h0 hYt)
  have sp2 := intI_split ug hge am ap aY h0 hYt
  -- the mirror half
  have hMT : (rtall (qlt_X X) hy N).Bd M := ⟨hMl.x1, hMl.x2, ap, aN⟩
  have hMC : (rconj (rtall (qlt_X X) hy N)).Bd M := ⟨hMl.x1, hMl.x2, qabs_neg_le aN, am⟩
  have uC := vp_uci hCc (r := rconj (rtall (qlt_X X) hy N)) (Q.le_refl (invSucc X)) (Q.le_of_lt (qlt_X X)) M
  have c1 := intI_congr_on ug uC a0 am hMC.y1 hMC.y2 (Q.le_of_lt (q_neg_lt hYt)) fun q hq1 hq2 =>
    mul_respects (hHe (vp_clampq hq1 (Q.le_trans hq2 hny') hq1 hq2)) (eqv_refl _)
  have vc := vint_conj hHe (rtall (qlt_X X) hy N) hFc hT hCc hMT hMC (invSucc X) (Q.le_refl _) (Q.le_of_lt (qlt_X X))
  have up := vstack_bd (qlt_X X) hy hHe hT (x := invSucc X) (Q.le_refl _) (Q.le_of_lt (qlt_X X)) hyM C hC hb N
    (Nat.le_refl N)
  have lowr : R.Le (norm (intI (fun t => Hl (vp (invSucc X) (-y (N + 1)) (y (N + 1)) t) * cI) ug a0 am))
      (rsumK (fun k => pieceB (C k) (y k) (y (k + 1))) (N + 1)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eqv_trans c1 vc)) (norm_negconj _)) up
  -- the low box
  have uL := vp_uci hLo (r := boxT X (-y 0) (y 0) h0) (Q.le_refl (invSucc X)) (Q.le_of_lt (qlt_X X)) M
  have c2 := intI_congr_on ug uL am ap am ap (Q.le_of_lt h0) fun q hq1 hq2 =>
    mul_respects (hHe (vp_clampq (Q.le_trans (Q.le_of_lt (q_neg_lt hYt)) hq1) (Q.le_trans hq2 (Q.le_of_lt hYt))
      hq1 hq2)) (eqv_refl _)
  have lowb := R.le_of_eqv_of_le (norm_respects c2)
    (intI_bound_R uL am ap hCL fun t _ => R.le_trans (norm_mul_cI _) (hlow t))
  -- the stack
  have uU := vp_uci hT (r := rtall (qlt_X X) hy N) (Q.le_refl (invSucc X)) (Q.le_of_lt (qlt_X X)) M
  have c3 := intI_congr_on ug uU ap aY ap aN (Q.le_of_lt hYt) fun q hq1 hq2 =>
    mul_respects (hHe (vp_clampq (Q.le_trans hny hq1) hq2 hq1 hq2)) (eqv_refl _)
  have upb := R.le_of_eqv_of_le (norm_respects c3) up
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans sp1 (add_respects (eqv_refl _) sp2)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add lowr (R.le_trans (norm_add_le _ _)
      (R.add_le_add lowb upb))) (R.le_of_eqv ?_)))
  exact RE.eqv [rsumK (fun k => pieceB (C k) (y k) (y (k + 1))) (N + 1), pieceB CL (-y 0) (y 0)]
    (e1 := .add (.var 0) (.add (.var 1) (.var 0))) (e2 := .add (.add (.var 0) (.var 1)) (.var 0)) fun v => by qrpr

end

section
variable {Hl : Cx → Cx} (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (Hl a) (Hl b)) {X M : Nat} {Y a y2 : Q}
  {hY : Q.Lt (-Y) Y} (hay : Q.Le a y2) (hy2 : Q.Lt y2 Y) (haY : Q.Lt a Y) (hYa : Q.Le (-Y) a)
  {ω : Nat → Nat} (hl : UCS (boxT X (-Y) Y hY).In Hl ω) (hMl : (boxT X (-Y) Y hY).Bd M)
  (hy2M : Q.Le (Q.abs y2) (mq M))
  (hFc : ∀ s, (boxT X y2 Y hy2).In s → Eqv (Hl (conj s)) (conj (Hl s)))
  {CK : R} (hCK : R.Le (R.ofQ 0) CK) (hbR : ∀ t, R.Le (norm (Hl (vp σc a Y t))) CK)
include hHe hay haY hYa hFc hCK hbR

theorem right_hi_bd :
    R.Le (norm (intI (fun t => Hl (vp σc (-Y) Y t) * cI) (vp_uci hl (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) M)
      hy2M hMl.y2)) (pieceB CK y2 Y) := by
  have inA : ∀ z, (boxT X a Y haY).In z → (boxT X (-Y) Y hY).In z := fun z hz =>
    ⟨hz.1, R.le_trans (R.ofQ_le hYa) hz.2.1, hz.2.2⟩
  have uA := vp_uci (UCS.mono inA hl) (r := boxT X a Y haY) (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) M
  have c := intI_congr_on (vp_uci hl (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) M) uA hy2M hMl.y2 hy2M hMl.y2
    (Q.le_of_lt hy2) fun q hq1 hq2 =>
      mul_respects (hHe (vp_clampq (Q.le_trans hYa (Q.le_trans hay hq1)) hq2 (Q.le_trans hay hq1) hq2)) (eqv_refl _)
  exact R.le_of_eqv_of_le (norm_respects c)
    (intI_bound_R uA hy2M hMl.y2 hCK fun t _ => R.le_trans (norm_mul_cI _) (hbR t))

theorem right_lo_bd :
    R.Le (norm (intI (fun t => Hl (vp σc (-Y) Y t) * cI) (vp_uci hl (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) M)
      hMl.y1 (qabs_neg_le hy2M))) (pieceB CK y2 Y) := by
  have hay2 : Q.Le (-Y) y2 := Q.le_trans hYa hay
  have hny2 : Q.Le (-y2) Y := Q.le_trans (Q.neg_le_neg' hay2) (Q.le_of_eqv (qneg_neg2 Y))
  have inB : ∀ z, (boxT X y2 Y hy2).In z → (boxT X (-Y) Y hY).In z := fun z hz =>
    ⟨hz.1, R.le_trans (R.ofQ_le hay2) hz.2.1, hz.2.2⟩
  have inC : ∀ z, (rconj (boxT X y2 Y hy2)).In z → (boxT X (-Y) Y hY).In z := fun z hz =>
    ⟨hz.1, hz.2.1, R.le_trans hz.2.2 (R.ofQ_le hny2)⟩
  have inA : ∀ z, (boxT X a Y haY).In z → (boxT X (-Y) Y hY).In z := fun z hz =>
    ⟨hz.1, R.le_trans (R.ofQ_le hYa) hz.2.1, hz.2.2⟩
  have hB : UCS (boxT X y2 Y hy2).In Hl ω := UCS.mono inB hl
  have hCc : UCS (rconj (boxT X y2 Y hy2)).In Hl ω := UCS.mono inC hl
  have hMB : (boxT X y2 Y hy2).Bd M := ⟨hMl.x1, hMl.x2, hy2M, hMl.y2⟩
  have hMC : (rconj (boxT X y2 Y hy2)).Bd M := ⟨hMl.x1, hMl.x2, hMl.y1, qabs_neg_le hy2M⟩
  have uC := vp_uci hCc (r := rconj (boxT X y2 Y hy2)) (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) M
  have c1 := intI_congr_on (vp_uci hl (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) M) uC hMl.y1 (qabs_neg_le hy2M)
    hMC.y1 hMC.y2 (Q.le_of_lt (q_neg_lt hy2)) fun q hq1 hq2 =>
      mul_respects (hHe (vp_clampq hq1 (Q.le_trans hq2 hny2) hq1 hq2)) (eqv_refl _)
  have vc := vint_conj hHe (boxT X y2 Y hy2) hFc hB hCc hMB hMC σc (Q.le_of_lt (qlt_X X)) (Q.le_refl _)
  have uA := vp_uci (UCS.mono inA hl) (r := boxT X a Y haY) (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) M
  have c2 := intI_congr_on (vp_uci hB (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) M) uA hMB.y1 hMB.y2 hy2M hMl.y2
    (Q.le_of_lt hy2) fun q hq1 hq2 =>
      mul_respects (hHe (vp_clampq hq1 hq2 (Q.le_trans hay hq1) hq2)) (eqv_refl _)
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eqv_trans c1 vc)) (R.eqv_trans (norm_negconj _)
    (norm_respects c2))) (intI_bound_R uA hy2M hMl.y2 hCK fun t _ => R.le_trans (norm_mul_cI _) (hbR t))

end

end Cx

end TDLean.Constructive
