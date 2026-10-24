/-
  TDLean.Constructive.CxEFJoin3 -- **W322: explicit formula EF7d-g, joining two contours along a vertical line**.

  A generic statement, with all rectangles and heights as variables: a left rectangle `[1/(X+1), 9/8] × [−Y, Y]`
  carrying `H` and a right rectangle `[9/8, c] × [−y₂, y₂]` (`y₂ < Y`) carrying `F`, with `∮ F = 0`, `F = H` on the
  common segment of `Re s = 9/8`. Cutting the left rectangle's right side at `±y₂`, the common segment cancels, and
  * `Cx.join_gen`: `‖(right side of the right rectangle) − ∮ H‖ ≤` the sum of seven boundary pieces
    (the horizontal sides of both rectangles, the left side, and the two ends `y₂ ≤ |t| ≤ Y` of `Re s = 9/8`),
    each bounded by `sup|·| × length`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFJoin2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The right rectangle `[9/8, c] × [−y₂, y₂]`. -/
def rrT (c y2 : Q) (hc : Q.Lt σc c) (hy : Q.Lt (-y2) y2) : Rct := ⟨σc, c, -y2, y2, hc, hy⟩

theorem join_alg (Bl Tl Ll Rlo Rhi Br P Tr Lr : Cx) :
    Eqv (P + -(Bl + (Rlo + (Lr + Rhi)) + -Tl + -Ll))
      ((-Bl + -Rlo + -Rhi + Tl + Ll + -Br + Tr) + (Br + P + -Tr + -Lr)) :=
  ⟨RE.eqv [Bl.re, Tl.re, Ll.re, Rlo.re, Rhi.re, Br.re, P.re, Tr.re, Lr.re]
      (e1 := .add (.var 6) (.neg (.add (.add (.add (.var 0) (.add (.var 3) (.add (.var 8) (.var 4))))
        (.neg (.var 1))) (.neg (.var 2)))))
      (e2 := .add (.add (.add (.add (.add (.add (.add (.neg (.var 0)) (.neg (.var 3))) (.neg (.var 4))) (.var 1))
        (.var 2)) (.neg (.var 5))) (.var 7))
        (.add (.add (.add (.var 5) (.var 6)) (.neg (.var 7))) (.neg (.var 8)))) fun v => by qrpr,
    RE.eqv [Bl.im, Tl.im, Ll.im, Rlo.im, Rhi.im, Br.im, P.im, Tr.im, Lr.im]
      (e1 := .add (.var 6) (.neg (.add (.add (.add (.var 0) (.add (.var 3) (.add (.var 8) (.var 4))))
        (.neg (.var 1))) (.neg (.var 2)))))
      (e2 := .add (.add (.add (.add (.add (.add (.add (.neg (.var 0)) (.neg (.var 3))) (.neg (.var 4))) (.var 1))
        (.var 2)) (.neg (.var 5))) (.var 7))
        (.add (.add (.add (.var 5) (.var 6)) (.neg (.var 7))) (.neg (.var 8)))) fun v => by qrpr⟩

theorem norm7 {a b c d e f g : Cx} {A B C D E F G : R} (ha : R.Le (norm a) A) (hb : R.Le (norm b) B)
    (hc : R.Le (norm c) C) (hd : R.Le (norm d) D) (he : R.Le (norm e) E) (hf : R.Le (norm f) F)
    (hg : R.Le (norm g) G) : R.Le (norm (-a + -b + -c + d + e + -f + g)) (A + B + C + D + E + F + G) := by
  have n : ∀ {x : Cx} {X : R}, R.Le (norm x) X → R.Le (norm (-x)) X := fun h => R.le_of_eqv_of_le (norm_neg _) h
  refine R.le_trans (norm_add_le _ _) (R.add_le_add ?_ hg)
  refine R.le_trans (norm_add_le _ _) (R.add_le_add ?_ (n hf))
  refine R.le_trans (norm_add_le _ _) (R.add_le_add ?_ he)
  refine R.le_trans (norm_add_le _ _) (R.add_le_add ?_ hd)
  refine R.le_trans (norm_add_le _ _) (R.add_le_add ?_ (n hc))
  exact R.le_trans (norm_add_le _ _) (R.add_le_add (n ha) (n hb))

/-- The bound of a boundary piece: `sup × length`, twice (real and imaginary parts). -/
abbrev pieceB (C : R) (a b : Q) : R := C * R.ofQ (Q.abs (b - a)) + C * R.ofQ (Q.abs (b - a))

section
variable {Hl Fr : Cx → Cx} (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (Hl a) (Hl b))
  {X M : Nat} {Y c y2 : Q} {hY : Q.Lt (-Y) Y} {hc : Q.Lt σc c} {hy : Q.Lt (-y2) y2}
  (h1 : Q.Lt (-Y) (-y2)) (h2 : Q.Lt y2 Y)
  {ω1 ω2 : Nat → Nat} (hl : UCS (boxT X (-Y) Y hY).In Hl ω1) (hr : UCS (rrT c y2 hc hy).In Fr ω2)
  (hMl : (boxT X (-Y) Y hY).Bd M) (hMr : (rrT c y2 hc hy).Bd M)
  (hag : ∀ z, (rrT c y2 hc hy).In z → (boxT X (-Y) Y hY).In z → R.Le (R.ofQ σc) z.re → Eqv (Fr z) (Hl z))
  (hzero : Eqv (rint Fr (rrT c y2 hc hy) hr hMr) (ofR (R.ofQ 0)))
  {CL CR : R} (hCL : R.Le (R.ofQ 0) CL) (hCR : R.Le (R.ofQ 0) CR)
  (hbl : ∀ z, (boxT X (-Y) Y hY).In z → R.Le (norm (Hl z)) CL)
  (hbr : ∀ t, R.Le (norm (Fr (hp (-y2) σc c t))) CR ∧ R.Le (norm (Fr (hp y2 σc c t))) CR)
include hHe h1 h2 hag hzero hCL hCR hbl hbr

/-- **Joining the two contours.** -/
theorem join_gen :
    R.Le (norm (intI (fun t => Fr (vp c (-y2) y2 t) * cI) (vp_uci hr (Q.le_of_lt hc) (Q.le_refl _) M)
        hMr.y1 hMr.y2 + -rint Hl (boxT X (-Y) Y hY) hl hMl))
      (pieceB CL (invSucc X) σc + pieceB CL (-Y) (-y2) + pieceB CL y2 Y + pieceB CL (invSucc X) σc + pieceB CL (-Y) Y +
        pieceB CR σc c + pieceB CR σc c) := by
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
  refine R.le_of_eqv_of_le (norm_respects eZ) (norm7 ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact intI_bound_R _ _ _ hCL fun t _ => hbl _ (hp_in _ (Q.le_refl _) (Q.le_of_lt hY) t)
  · exact intI_bound_R _ _ _ hCL fun t _ => R.le_trans (norm_mul_cI _)
      (hbl _ (vp_in _ (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) t))
  · exact intI_bound_R _ _ _ hCL fun t _ => R.le_trans (norm_mul_cI _)
      (hbl _ (vp_in _ (Q.le_of_lt (qlt_X X)) (Q.le_refl σc) t))
  · exact intI_bound_R _ _ _ hCL fun t _ => hbl _ (hp_in _ (Q.le_of_lt hY) (Q.le_refl _) t)
  · exact intI_bound_R _ _ _ hCL fun t _ => R.le_trans (norm_mul_cI _)
      (hbl _ (vp_in _ (Q.le_refl _) (Q.le_of_lt (qlt_X X)) t))
  · exact intI_bound_R _ _ _ hCR fun t _ => (hbr t).1
  · exact intI_bound_R _ _ _ hCR fun t _ => (hbr t).2

end

/-! ## The explicit formula for `ψ₁` -/

/-- The Perron height. -/
abbrev TK (K : Nat) : Nat := 2 * K + 4
/-- The clamp square's half-width. -/
abbrev WK (K : Nat) : Nat := 2 * K + 8
/-- The clamp index of `1/G`. -/
abbrev mEF (K : Nat) : Nat := 2 * (kgS 5 K + KLow (TK K) + zrK (TK K + 3)) + 2

/-- The bound of the integrand on the left rectangle. -/
abbrev CLB (N K : Nat) (f : Nat → Nat) : Nat :=
  (gmH K f N).B * (2 * (MK K + 1) * ((8 + 1) * (8 + 1))) +
    (gmH K f N).B * ((etaB (2 * XS 5 K + 1) (2 * WK K + 1 + (0 + WK K)) +
        (2 * MK K + 1) * etaDB (2 * XS 5 K + 1) (2 * WK K + 1 + (0 + WK K))) *
      (2 * (1 + (2 * MK K + 1) * etaB (2 * XS 5 K + 1) (2 * WK K + 1 + (0 + WK K))) * (mEF K * mEF K)))

theorem efin_alg (P Pr Il V : Cx) : Eqv (P + -V) (-(Pr + -P) + (Il + -V) + (Pr + -Il)) :=
  ⟨RE.eqv [P.re, Pr.re, Il.re, V.re] (e1 := .add (.var 0) (.neg (.var 3)))
      (e2 := .add (.add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 3))))
        (.add (.var 1) (.neg (.var 2)))) fun v => by qrpr,
    RE.eqv [P.im, Pr.im, Il.im, V.im] (e1 := .add (.var 0) (.neg (.var 3)))
      (e2 := .add (.add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 3))))
        (.add (.var 1) (.neg (.var 2)))) fun v => by qrpr⟩

theorem fin3 {P I Pr Il V : Cx} {a b c : R} (h1 : R.Le (norm (I + -P)) a) (h2 : Eqv Pr I)
    (h3 : R.Le (norm (Pr + -Il)) c) (h4 : R.Le (norm (Il + -V)) b) : R.Le (norm (P + -V)) (a + b + c) := by
  have h1' : R.Le (norm (-(Pr + -P))) a :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (norm_respects (add_respects h2 (eqv_refl _)))) h1
  exact R.le_of_eqv_of_le (norm_respects (efin_alg P Pr Il V)) (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add h1' h4)) h3))

theorem tk_lt (K : Nat) : Q.Lt (mq (2 * K + 4 + 2)) (mq (5 + 2 * (K + 1)) + -invSucc 3) := by qfx

theorem tk_le (K : Nat) : 2 * K + 4 + 2 ≤ MK K := by simp only [MK]; omega

theorem two_le_MK (K : Nat) : Q.Le 2 (mq (MK K)) := by
  unfold Q.Le mq ofInt MK; simp only [show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; omega

theorem cj_abs (j K : Nat) : Q.Le (Q.abs (cj j)) (mq (MK K)) :=
  pabsQ_le (Q.le_trans (by decide) (Q.le_of_lt (cj_gt j))) (Q.le_trans (cj_le2 j) (two_le_MK K))

theorem m_ge1 (a b c : Nat) : 2 * a + 2 ≤ 2 * (a + b + c) + 2 := by omega
theorem m_ge2 (a b c : Nat) : 2 * b + 2 ≤ 2 * (a + b + c) + 2 := by omega
theorem m_ge3 (a b c : Nat) : 2 * c + 2 ≤ 2 * (a + b + c) + 2 := by omega
theorem wk_ge (K : Nat) : 5 + 2 * K + 3 ≤ 2 * K + 8 := by omega
theorem tk_ge (K : Nat) : 4 ≤ 2 * K + 4 := by omega

set_option maxHeartbeats 4000000 in
/-- **The explicit formula for `ψ₁`**: with the model roots `ρ̃` of `ζ` above the lowest chosen line `y₀ ≈ 5` and
below the top line `Y ≈ 2K+7` (and their conjugates),
`‖2πi ψ₁(X) − (2πi·X²/2 − 2πi Σ_ρ̃ X^{ρ̃+1}/(ρ̃(ρ̃+1)) + conj)‖ ≤ (Perron error at height 2K+6, W299)
  + (residue-reading error) + (seven boundary pieces, each sup × length)`. -/
theorem psi1_explicit (N K j : Nat) (hj : j ≤ 6) : ∃ f : Nat → Nat,
    (∀ k, k ≤ K + 1 → HLine (yS 5 f k) (clT (5 + 2 * k))) ∧ ∀ E : Nat,
    R.Le (norm (c2pi * ofR (psi1 N) + -(c2pi * ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)) +
        -(csumK (SZ 5 K f (gm N (gmI (XS 5 K))) E (MK K)) (K + 1) +
          -conj (csumK (SZ 5 K f (gm N (gmI (XS 5 K))) E (MK K)) (K + 1))))))
      (pB N (cj j) (TK K) * R.ofQ (SB j) +
        (rsumK (fun k => epsZk (gmH K f N).B E (XS 5 K) (yS 5 f k) (yS 5 f (k + 1))) (K + 1) +
          rsumK (fun k => epsZk (gmH K f N).B E (XS 5 K) (yS 5 f k) (yS 5 f (k + 1))) (K + 1)) +
        (pieceB (R.ofQ (mq (CLB N K f))) (invSucc (XS 5 K)) σc +
          pieceB (R.ofQ (mq (CLB N K f))) (-yS 5 f (K + 1)) (-mq (TK K + 2)) +
          pieceB (R.ofQ (mq (CLB N K f))) (mq (TK K + 2)) (yS 5 f (K + 1)) +
          pieceB (R.ofQ (mq (CLB N K f))) (invSucc (XS 5 K)) σc +
          pieceB (R.ofQ (mq (CLB N K f))) (-yS 5 f (K + 1)) (yS 5 f (K + 1)) +
          pieceB (ehB N (TK K) j) σc (cj j) + pieceB (ehB N (TK K) j) σc (cj j))) := by
  obtain ⟨f, hL, hR⟩ := left_res N K
  refine ⟨f, hL, fun E => ?_⟩
  have hW := wk_ge K
  have hm := m_ge1 (kgS 5 K) (KLow (TK K)) (zrK (TK K + 3))
  have hmL := m_ge2 (kgS 5 K) (KLow (TK K)) (zrK (TK K + 3))
  have hmZ := m_ge3 (kgS 5 K) (KLow (TK K)) (zrK (TK K + 3))
  obtain ⟨ωl, hl⟩ := left_ucs (K := K) (f := f) (m := mEF K) hW N
  have lr := hR hW hm (tk_ge K) hmL E hl
  -- the right rectangle
  have hc := sc_lt_cj hj
  have hy := neg_lt_mq (TK K + 1)
  have subR : ∀ z, (rrT (cj j) (mq (TK K + 2)) hc hy).In z → (zcR (TK K) j).In z := fun z hz =>
    ⟨⟨R.le_trans (R.ofQ_le (Q.le_of_lt (x1_lt_sc (TK K) j))) hz.1.1, hz.1.2⟩, hz.2⟩
  obtain ⟨ω0, h0⟩ := Fz_ucs N (TK K) j
  have hr : UCS (rrT (cj j) (mq (TK K + 2)) hc hy).In (Fz N (TK K) j) ω0 := UCS.mono subR h0
  have hMr : (rrT (cj j) (mq (TK K + 2)) hc hy).Bd (MK K) :=
    ⟨mk_x2 K, cj_abs j K, absnegmq _ _ (tk_le K), absmq _ _ (tk_le K)⟩
  have hzero : Eqv (rint (Fz N (TK K) j) (rrT (cj j) (mq (TK K + 2)) hc hy) hr hMr) (ofR (R.ofQ 0)) :=
    eqv_trans (rint_congr hr hr hMr ⟨sc_abs (TK K), (zcR_bd (TK K) j).x2, (zcR_bd (TK K) j).y1,
      (zcR_bd (TK K) j).y2⟩ (fun _ _ => eqv_refl _)) (rright_zero N (TK K) j hj hr)
  -- the bounds
  have hS1 : ∀ z, (rleft K f).In z → R.Le (norm (z + -ofR (R.ofQ 1))) (R.ofQ (mq (2 * MK K + 1))) :=
    fun z hz => bd_add (in_ballR (rleft_bd K f) hz) norm_mone_le
  have hbl : ∀ z, (rleft K f).In z → R.Le (norm (HLf N (XS 5 K) (WK K) (mEF K) z)) (R.ofQ (mq (CLB N K f))) :=
    fun z hz => bd_add (bd_mul ((gmH K f N).bF z (sub_big z hz))
      (kern_bd_box (in_pboxP (rleft_bd K f) hz q_abs1 q_abs0)))
      (bd_neg (bd_mul ((gmH K f N).bF z (sub_big z hz))
        (bd_mul (bd_add (eT_bd (ofInt_nonneg (WK K)) (boxG_edom (XS 5 K) (WK K) 0) z)
            (bd_mul (hS1 z hz) (eTD_bd (ofInt_nonneg (WK K)) (boxG_edom (XS 5 K) (WK K) 0) z)))
          (kern_bd_box (pbox_of_norm (bd_add one_le_mq1
            (bd_mul (hS1 z hz) (eT_bd (ofInt_nonneg (WK K)) (boxG_edom (XS 5 K) (WK K) 0) z))))))))
  have hbr : ∀ t, R.Le (norm (Fz N (TK K) j (hp (-mq (TK K + 2)) σc (cj j) t))) (ehB N (TK K) j) ∧
      R.Le (norm (Fz N (TK K) j (hp (mq (TK K + 2)) σc (cj j) t))) (ehB N (TK K) j) := fun t =>
    ⟨horiz_bd N (TK K) j (subR _ (hp_in (rrT (cj j) (mq (TK K + 2)) hc hy) (Q.le_refl _) (Q.le_of_lt hy) t))
        (farHi (show Q.Le (-mq (TK K + 2)) (0 + -mq (TK K + 2)) by
          unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)),
      horiz_bd N (TK K) j (subR _ (hp_in (rrT (cj j) (mq (TK K + 2)) hc hy) (Q.le_of_lt hy) (Q.le_refl _) t))
        (farLo (show Q.Le (0 + mq (TK K + 2)) (mq (TK K + 2)) by
          unfold Q.Le mq ofInt; simp only [add_num, add_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _))⟩
  have hHe : ∀ {a b : Cx}, Eqv a b → Eqv (HLf N (XS 5 K) (WK K) (mEF K) a) (HLf N (XS 5 K) (WK K) (mEF K) b) :=
    fun h => add_respects (mul_respects (gm_respects N _ h) (kern_respects 1 0 _ h))
      (neg_respects (mul_respects (gm_respects N _ h) (mul_respects (GTD_resp _ _ h) (kern_respects 0 0 _ (GT_resp _ _ h)))))
  have hYt : Q.Lt (mq (TK K + 2)) (yS 5 f (K + 1)) := Q.lt_of_lt_of_le (tk_lt K) (yS_lo 5 f (K + 1))
  have jg := join_gen hHe (q_neg_lt hYt) hYt hl hr (rleft_bd K f) hMr
    (fun z hzr hzl hre => fz_agree (N := N) (j := j) hW hmZ (subR z hzr) hzl hre) hzero
    (R.ofQ_le (ofInt_nonneg _)) (ehB_nonneg N (TK K) j) hbl hbr
  -- Perron on the right side
  have hI := uci_congr (vp_uci hr (Q.le_of_lt hc) (Q.le_refl _) (pM (TK K) (TK K))) (fun t => Fz_line N (TK K) j t)
  have p := psi1_perron N j (TK K) (PhiL (TK K) j) (PhiL_Lam (TK K) j) hI
  have eR := intI_congr (vp_uci hr (Q.le_of_lt hc) (Q.le_refl _) (MK K)) hI hMr.y1 hMr.y2 (pI_ha (TK K)) (pI_hb (TK K))
    (fun t => Fz_line N (TK K) j t)
  exact fin3 p eR jg lr

end Cx

end TDLean.Constructive
