/-
  TDLean.Constructive.CxEFSharpPsi -- **W331: EF9g, the explicit formula for `ψ₁` with the sharp per-box remainder**.

  `Cx.psi1_explicit_bx` (W329) with each box's constant replaced by the sharp one of `Cx.stack_hlf_bd_s` (W330):
  * `Cx.psi1_explicit_bs`: `‖2πi ψ₁(X) − (2πi·X²/2 − (Σ − conj Σ))‖ ≤ Perron + 2·reading + (pieces)`, every piece on
    the boundary of the left rectangle bounded by `sup^s_k = hlfBs …`, whose height dependence comes only from the
    line constants `c_k`, the region parameters `X_T` and the `η` bounds of the box, no longer from `Γ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFSharpBox

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The sharp constant of box `k`. -/
abbrev supKs (N K S0 : Nat) (f : Nat → Nat) (k : Nat) : R :=
  R.ofQ (mq (hlfBs (gmH K f N).B (MK K) (XS 5 K) (5 + 2 * k) S0 (cSt 5 k)))

/-- The left side's bound: the stack twice and the low box. -/
abbrev leftSs (N K S0 : Nat) (f : Nat → Nat) : R :=
  rsumK (fun k => pieceB (supKs N K S0 f k) (yS 5 f k) (yS 5 f (k + 1))) (K + 1) +
    pieceB (supL N K f) (-yS 5 f 0) (yS 5 f 0) +
    rsumK (fun k => pieceB (supKs N K S0 f k) (yS 5 f k) (yS 5 f (k + 1))) (K + 1)

set_option maxHeartbeats 4000000 in
/-- **The explicit formula for `ψ₁` with the sharp per-box remainder.** -/
theorem psi1_explicit_bs (N K j : Nat) (hj : j ≤ 6) (S0 : Nat) (hS0 : 2 ≤ S0) : ∃ f : Nat → Nat,
    (∀ k, k ≤ K + 1 → HLine (yS 5 f k) (clT (5 + 2 * k))) ∧ ∀ E : Nat,
    R.Le (norm (c2pi * ofR (psi1 N) + -(c2pi * ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)) +
        -(csumK (SZ 5 K f (gm N (gmI (XS 5 K))) E (MK K)) (K + 1) +
          -conj (csumK (SZ 5 K f (gm N (gmI (XS 5 K))) E (MK K)) (K + 1))))))
      (pB N (cj j) (TK K) * R.ofQ (SB j) +
        (rsumK (fun k => epsZk (gmH K f N).B E (XS 5 K) (yS 5 f k) (yS 5 f (k + 1))) (K + 1) +
          rsumK (fun k => epsZk (gmH K f N).B E (XS 5 K) (yS 5 f k) (yS 5 f (k + 1))) (K + 1)) +
        (pieceB (supKs N K S0 f K) (invSucc (XS 5 K)) σc +
          pieceB (supKs N K S0 f K) (mq (TK K + 2)) (yS 5 f (K + 1)) +
          pieceB (supKs N K S0 f K) (mq (TK K + 2)) (yS 5 f (K + 1)) +
          pieceB (supKs N K S0 f K) (invSucc (XS 5 K)) σc +
          leftSs N K S0 f +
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
  -- the boxes
  have h0' : Q.Lt (-yS 5 f 0) (yS 5 f 0) := qneg_lt_self (yS5_lo f)
  have hYK : Q.Lt (yS 5 f 0) (yS 5 f (K + 1)) := rtall_lt (yS_lt 5 f) K
  have hny : Q.Le (-yS 5 f (K + 1)) (yS 5 f 0) := Q.le_of_lt (Q.lt_trans (q_neg_lt hYK) h0')
  have bx : ∀ k (hk : k ≤ K), OnBd (boxT (XS 5 K) (yS 5 f k) (yS 5 f (k + 1)) (yS_lt 5 f k))
      (fun z => R.Le (norm (HLf N (XS 5 K) (WK K) (mEF K) z)) (supKs N K S0 f k)) :=
    fun k hk => stack_hlf_bd_s N K S0 hS0 hL hW (Nat.le_trans (m_ge1 _ _ _) (Nat.le_refl _)) hk
  have hCK : ∀ k, R.Le (R.ofQ 0) (supKs N K S0 f k) := fun k => R.ofQ_le (ofInt_nonneg _)
  have topb : ∀ t, R.Le (norm (HLf N (XS 5 K) (WK K) (mEF K) (hp (yS 5 f (K + 1)) (invSucc (XS 5 K)) σc t)))
      (supKs N K S0 f K) := fun t => onBd_top (bx K (Nat.le_refl K)) t
  have hTl := top_piece hl (rleft_bd K f) (hCK K) topb
  have hBl := bot_piece hl (rleft_bd K f) (hCK K) (bot_of_top hHe
    (fun t => hlf_sym hW (in_topT (X := XS 5 K) (h := yS5_top K f) t)) topb)
  -- the right side's ends
  have hYa : Q.Le (-yS 5 f (K + 1)) (yS 5 f K) := Q.le_trans hny (y_mono (yS_lt 5 f) K (Nat.zero_le K))
  have hay : Q.Le (yS 5 f K) (mq (TK K + 2)) := Q.le_trans (yS_hi 5 f K) (yK_le K)
  have hFcR : ∀ s, (boxT (XS 5 K) (mq (TK K + 2)) (yS 5 f (K + 1)) hYt).In s →
      Eqv (HLf N (XS 5 K) (WK K) (mEF K) (conj s)) (conj (HLf N (XS 5 K) (WK K) (mEF K) s)) := fun s hs =>
    hlf_sym hW (boxT_mono (X := XS 5 K) (h := hYt) (h' := yS5_top K f) (Q.le_trans hYa hay) (Q.le_refl _) hs)
  have hbR : ∀ t, R.Le (norm (HLf N (XS 5 K) (WK K) (mEF K) (vp σc (yS 5 f K) (yS 5 f (K + 1)) t))) (supKs N K S0 f K) :=
    fun t => onBd_right (bx K (Nat.le_refl K)) t
  have hRhi := right_hi_bd hHe hay hYt (yS_lt 5 f K) hYa hl (rleft_bd K f) (absmq _ _ (tk_le K)) hFcR (hCK K) hbR
  have hRlo := right_lo_bd hHe hay hYt (yS_lt 5 f K) hYa hl (rleft_bd K f) (absmq _ _ (tk_le K)) hFcR (hCK K) hbR
  -- the left side
  have hFcT : ∀ s, (rtall (qlt_X (XS 5 K)) (yS_lt 5 f) K).In s →
      Eqv (HLf N (XS 5 K) (WK K) (mEF K) (conj s)) (conj (HLf N (XS 5 K) (WK K) (mEF K) s)) := fun s hs =>
    hlf_sym hW (tall_sub_sym (X := XS 5 K) (yS_lt 5 f) K (hY := yS5_top K f) hny hs)
  have hlow : ∀ t, R.Le (norm (HLf N (XS 5 K) (WK K) (mEF K) (vp (invSucc (XS 5 K)) (-yS 5 f 0) (yS 5 f 0) t)))
      (supL N K f) := fun t =>
    low_hlf_bd (X := XS 5 K) (TL := TK K) (hy := h0') (yS5_le6 f) (tk_ge K) (one_le_W hW)
      (negW_le (Q.le_trans (Q.le_of_lt hYK) (Q.le_trans (yS_hi 5 f (K + 1)) (top_le_W hW))))
      (Q.le_trans (Q.le_of_lt hYK) (Q.le_trans (yS_hi 5 f (K + 1)) (top_le_W hW))) hmL
      (boxT_bd (mk_x1 _ K) (mk_x2 K) (qabs_neg_le (yS_abs K f (Nat.zero_le _))) (yS_abs K f (Nat.zero_le _)))
      (fun z hz => (gmH K f N).bF z (sub_big z (boxT_mono (X := XS 5 K) (h := h0') (h' := yS5_top K f)
        (Q.le_of_lt (q_neg_lt hYK)) (Q.le_of_lt hYK) hz))) (in_leftT t)
  have hLl := left_side_bd hHe (yS_lt 5 f) h0' hl (rleft_bd K f) (fun k hk => yS_abs K f hk) hFcT
    (supKs N K S0 f) hCK (fun k hk t => onBd_left (bx k hk) t) (R.ofQ_le (ofInt_nonneg _)) hlow
  have jg := join_gen2 hHe (q_neg_lt hYt) hYt hl hr (rleft_bd K f) hMr
    (fun z hzr hzl hre => fz_agree (N := N) (j := j) hW hmZ (subR z hzr) hzl hre) hzero
    (ehB_nonneg N (TK K) j) hbr hBl hRlo hRhi hTl hLl
  -- Perron on the right side
  have hI := uci_congr (vp_uci hr (Q.le_of_lt hc) (Q.le_refl _) (pM (TK K) (TK K))) (fun t => Fz_line N (TK K) j t)
  have p := psi1_perron N j (TK K) (PhiL (TK K) j) (PhiL_Lam (TK K) j) hI
  have eR := intI_congr (vp_uci hr (Q.le_of_lt hc) (Q.le_refl _) (MK K)) hI hMr.y1 hMr.y2 (pI_ha (TK K)) (pI_hb (TK K))
    (fun t => Fz_line N (TK K) j t)
  exact fin3 p eR jg lr

end Cx

end TDLean.Constructive
