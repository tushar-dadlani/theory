/-
  TDLean.Constructive.CxEFLeftResL -- **W357: EF11p, the left rectangle topped by the Landau line**.

  The stack of `Cx.left_res` with `K + 2` boxes reaches `y_{K+2} ≈ 2K + 9`; the Landau line `Y` at level `2K + 7`
  lies strictly below it. The new left rectangle `[x₁, 9/8] × [−Y, Y]` is the old one minus the thin box
  `[Y, y_{K+2}]` and its mirror image (two vertical cuts, `Cx.rint_vsplit_T`); on the thin box `∮ g/(s−1) = 0`
  (`Cx.cauchy_pt`, `1` outside) and `∮ g·G′/G` is a residue sum (`Cx.zeta_box_g`), on the mirror box by reflection
  (`Cx.rint_conj_T`):
  * `Cx.comb_res`: the bookkeeping;
  * **`Cx.left_res_L`**: `‖∮_{[x₁,9/8]×[−Y,Y]} g·(1/(s−1) − G′/G) − (2πi·X²/2 − (Σ_L − conj Σ_L))‖ ≤ 2·(stack error)
    + 2·(thin-box error)`, `Σ_L = Σ − 2πi Σ_{thin roots} g`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFThinBox

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem csp_alg (A C N Y : Cx) : Eqv (N) (C + N + Y + -C + -Y) :=
  ⟨RE.eqv [(N).re, (N).im, (C).re, (C).im, (Y).re, (Y).im]
      (e1 := (.var 0))
      (e2 := (.add (.add (.add (.add (.var 2) (.var 0)) (.var 4)) (.neg (.var 2))) (.neg (.var 4))))
      fun v => by qr2,
   RE.eqv [(N).re, (N).im, (C).re, (C).im, (Y).re, (Y).im]
      (e1 := (.var 1))
      (e2 := (.add (.add (.add (.add (.var 3) (.var 1)) (.var 5)) (.neg (.var 3))) (.neg (.var 5))))
      fun v => by qr2⟩

theorem cfin_alg (A cZ Z R0 S cS St cSt : Cx) : Eqv (A + -(-(-cZ)) + -(-Z) + -(R0 + -(S + -St + -(cS + -cSt)))) (A + -(R0 + -(S + -cS)) + (Z + -St) + -(cZ + -cSt)) :=
  ⟨RE.eqv [(A).re, (A).im, (cZ).re, (cZ).im, (Z).re, (Z).im, (R0).re, (R0).im, (S).re, (S).im, (St).re, (St).im, (cS).re, (cS).im, (cSt).re, (cSt).im]
      (e1 := (.add (.add (.add (.var 0) (.neg (.neg (.neg (.var 2))))) (.neg (.neg (.var 4)))) (.neg (.add (.var 6) (.neg (.add (.add (.var 8) (.neg (.var 10))) (.neg (.add (.var 12) (.neg (.var 14))))))))))
      (e2 := (.add (.add (.add (.var 0) (.neg (.add (.var 6) (.neg (.add (.var 8) (.neg (.var 12))))))) (.add (.var 4) (.neg (.var 10)))) (.neg (.add (.var 2) (.neg (.var 14))))))
      fun v => by qr2,
   RE.eqv [(A).re, (A).im, (cZ).re, (cZ).im, (Z).re, (Z).im, (R0).re, (R0).im, (S).re, (S).im, (St).re, (St).im, (cS).re, (cS).im, (cSt).re, (cSt).im]
      (e1 := (.add (.add (.add (.var 1) (.neg (.neg (.neg (.var 3))))) (.neg (.neg (.var 5)))) (.neg (.add (.var 7) (.neg (.add (.add (.var 9) (.neg (.var 11))) (.neg (.add (.var 13) (.neg (.var 15))))))))))
      (e2 := (.add (.add (.add (.var 1) (.neg (.add (.var 7) (.neg (.add (.var 9) (.neg (.var 13))))))) (.add (.var 5) (.neg (.var 11)))) (.neg (.add (.var 3) (.neg (.var 15))))))
      fun v => by qr2⟩


/-- **The bookkeeping of the thin boxes.** -/
theorem comb_res {Anew Aold Yt Ct Z R0 S St : Cx} {e1 e2 : R}
    (hsplit : Eqv Aold (Ct + Anew + Yt)) (hCt : Eqv Ct (-conj Yt)) (hYt : Eqv Yt (-Z))
    (hold : R.Le (norm (Aold + -(R0 + -(S + -conj S)))) e1) (hZ : R.Le (norm (Z + -St)) e2) :
    R.Le (norm (Anew + -(R0 + -((S + -St) + -conj (S + -St))))) (e1 + (e2 + e2)) := by
  have hN : Eqv Anew (Aold + -(-(-conj Z)) + -(-Z)) :=
    eqv_trans (csp_alg Aold Ct Anew Yt) (add_respects (add_respects (eqv_symm hsplit)
      (neg_respects (eqv_trans hCt (neg_respects (eqv_trans (conj_resp hYt) (cj_neg Z)))))) (neg_respects hYt))
  have e : Eqv (Anew + -(R0 + -((S + -St) + -conj (S + -St))))
      ((Aold + -(R0 + -(S + -conj S))) + (Z + -St) + -conj (Z + -St)) :=
    eqv_trans (add_respects hN (neg_respects (add_respects (eqv_refl _) (neg_respects (add_respects (eqv_refl _)
      (neg_respects (cj_sub _ _))))))) (eqv_trans (cfin_alg _ _ _ _ _ _ _ _) (add_respects (eqv_refl _)
        (neg_respects (eqv_symm (cj_sub _ _)))))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add hold hZ)) (R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (cj_norm _)) hZ))
    (R.le_of_eqv ?_)))
  exact RE.eqv [e1, e2] (e1 := .add (.add (.var 0) (.var 1)) (.var 1)) (e2 := .add (.var 0) (.add (.var 1) (.var 1)))
    fun v => by qrpr

section
variable {K : Nat} {Y : Q} (hY1 : Q.Le (mq (5 + 2 * (K + 1)) + -invSucc 3) Y)
  (hY2 : Q.Le Y (mq (5 + 2 * (K + 1)) + invSucc 3))
include hY1

theorem yL_pos : Q.Lt (-Y) Y := Q.lt_of_le_of_lt (Q.neg_le_neg' hY1) (Q.lt_of_lt_of_le (by qfx) hY1)

include hY2 in
theorem yL_abs : Q.Le (Q.abs Y) (mq (MK (K + 1))) :=
  pabsQ_le (Q.le_trans (by qfx) hY1) (Q.le_trans hY2 (by qfx))

include hY2 in
theorem yL_lt_top (f : Nat → Nat) : Q.Lt Y (yS 5 f (K + 1 + 1)) :=
  Q.lt_of_lt_of_le (Q.lt_of_le_of_lt hY2 (by qfx)) (yS_lo 5 f (K + 1 + 1))

end

/-- The new left rectangle `[x₁, 9/8] × [−Y, Y]`. -/
abbrev rleftL (K : Nat) {Y : Q} (hY1 : Q.Le (mq (5 + 2 * (K + 1)) + -invSucc 3) Y) : Rct :=
  boxT (XS 5 (K + 1)) (-Y) Y (yL_pos hY1)

theorem rleftL_bd {K : Nat} {Y : Q} (hY1 : Q.Le (mq (5 + 2 * (K + 1)) + -invSucc 3) Y)
    (hY2 : Q.Le Y (mq (5 + 2 * (K + 1)) + invSucc 3)) : (rleftL K hY1).Bd (MK (K + 1)) :=
  ⟨mk_x1 _ (K + 1), mk_x2 (K + 1), qabs_neg_le (yL_abs hY1 hY2), yL_abs hY1 hY2⟩

/-- The model roots read in the thin box `[Y, y_{K+2}]`. -/
abbrev thinRoots (K : Nat) (f : Nat → Nat) {Y : Q} (hY1 : Q.Le (mq (5 + 2 * (K + 1)) + -invSucc 3) Y)
    (hY2 : Q.Le Y (mq (5 + 2 * (K + 1)) + invSucc 3)) (cY E : Nat) : List (Q × Q) :=
  ((rootsT (zE (XS 5 (K + 1)) (5 + 2 * (K + 1)) (cY + clT (5 + 2 * (K + 1 + 1))) E) (5 + 2 * (K + 1))).map
    (rqa (nEf (XS 5 (K + 1)) (5 + 2 * (K + 1)) (cY + clT (5 + 2 * (K + 1 + 1))) E (MK (K + 1))))).filter
    (inB (boxT (XS 5 (K + 1)) Y (yS 5 f (K + 1 + 1)) (yL_lt_top hY1 hY2 f))
      (4 * m0E (XS 5 (K + 1)) (5 + 2 * (K + 1)) (cY + clT (5 + 2 * (K + 1 + 1))) + 3))

/-- The error of the thin box. -/
abbrev thinErr (B E : Nat) (X : Nat) (Y Yt : Q) : R :=
  R.ofQ 4 * ((R.ofQ (mq B) * R.ofQ (invSucc E + invSucc E)) *
    (R.ofQ (Q.abs (σc - invSucc X)) + R.ofQ (Q.abs (Yt - Y))))


theorem q4le (K : Nat) : Q.Le (mq (2 * 2)) (mq (5 + 2 * (K + 1)) + -invSucc 3) := by qfx
theorem q9le (K : Nat) : Q.Le (((1, 0) : Q × Q).2 + invSucc 8) (mq (5 + 2 * (K + 1)) + -invSucc 3) := by
  show Q.Le (0 + invSucc 8) _; qfx
theorem qWle (K W : Nat) (hW : 5 + 2 * (K + 1) + 3 ≤ W) : Q.Le (-mq W + invSucc 1) (mq (5 + 2 * (K + 1)) + -invSucc 3) := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
theorem k2eq (K : Nat) : 5 + 2 * (K + 1 + 1) = 5 + 2 * (K + 1) + 2 := by omega
theorem two_le_T (K : Nat) : 2 ≤ 5 + 2 * (K + 1) := Nat.le_trans (by decide : 2 ≤ 5) (Nat.le_add_right 5 _)

set_option maxHeartbeats 4000000 in
/-- **The residue formula on the left rectangle topped by the Landau line.** -/
theorem left_res_L (N K : Nat) : ∃ f : Nat → Nat,
    (∀ k, k ≤ K + 1 + 1 → HLine (yS 5 f k) (clT (5 + 2 * k))) ∧
    ∀ {W m : Nat} (hW : 5 + 2 * (K + 1) + 3 ≤ W) (hm : 2 * kgS 5 (K + 1) + 2 ≤ m) {TL : Nat} (hTL : 4 ≤ TL)
      (hmL : 2 * KLow TL + 2 ≤ m) {Y : Q} {cY : Nat} (hLY : HLine Y cY)
      (hY1 : Q.Le (mq (5 + 2 * (K + 1)) + -invSucc 3) Y) (hY2 : Q.Le Y (mq (5 + 2 * (K + 1)) + invSucc 3))
      (hmY : 2 * kgT (XS 5 (K + 1)) (5 + 2 * (K + 1)) (cY + clT (5 + 2 * (K + 1 + 1))) + 2 ≤ m)
      (E : Nat) {ω : Nat → Nat} (hH : UCS (rleftL K hY1).In (HLf N (XS 5 (K + 1)) W m) ω),
      R.Le (norm (rint (HLf N (XS 5 (K + 1)) W m) (rleftL K hY1) hH (rleftL_bd hY1 hY2) +
          -(c2pi * ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)) +
            -((csumK (SZ 5 (K + 1) f (gm N (gmI (XS 5 (K + 1)))) E (MK (K + 1))) (K + 1 + 1) +
                -(c2pi * fSum (gm N (gmI (XS 5 (K + 1)))) (thinRoots K f hY1 hY2 cY E))) +
              -conj (csumK (SZ 5 (K + 1) f (gm N (gmI (XS 5 (K + 1)))) E (MK (K + 1))) (K + 1 + 1) +
                -(c2pi * fSum (gm N (gmI (XS 5 (K + 1)))) (thinRoots K f hY1 hY2 cY E)))))))
        ((rsumK (fun k => epsZk (gmH (K + 1) f N).B E (XS 5 (K + 1)) (yS 5 f k) (yS 5 f (k + 1))) (K + 1 + 1) +
          rsumK (fun k => epsZk (gmH (K + 1) f N).B E (XS 5 (K + 1)) (yS 5 f k) (yS 5 f (k + 1))) (K + 1 + 1)) +
          (thinErr (gmH (K + 1) f N).B E (XS 5 (K + 1)) Y (yS 5 f (K + 1 + 1)) +
            thinErr (gmH (K + 1) f N).B E (XS 5 (K + 1)) Y (yS 5 f (K + 1 + 1)))) := by
  obtain ⟨f, hL, hR⟩ := left_res N (K + 1)
  refine ⟨f, hL, fun {W m} hW hm {TL} hTL hmL {Y cY} hLY hY1 hY2 hmY E ω hH => ?_⟩
  -- notation
  have hYY := yL_pos hY1
  have hYM := yL_abs hY1 hY2
  have hYt := yL_lt_top hY1 hY2 f
  have hYtop := yS5_top (K + 1) f
  have hTop := yS_abs (K + 1) f (Nat.le_refl (K + 1 + 1))
  have hMo : (rleft (K + 1) f).Bd (MK (K + 1)) := ⟨mk_x1 _ _, mk_x2 _, qabs_neg_le hTop, hTop⟩
  have hMt : (boxT (XS 5 (K + 1)) Y (yS 5 f (K + 1 + 1)) hYt).Bd (MK (K + 1)) := ⟨mk_x1 _ _, mk_x2 _, hYM, hTop⟩
  have hMc : (boxT (XS 5 (K + 1)) (-yS 5 f (K + 1 + 1)) (-Y) (q_neg_lt hYt)).Bd (MK (K + 1)) :=
    ⟨mk_x1 _ _, mk_x2 _, qabs_neg_le hTop, qabs_neg_le hYM⟩
  have h1 : Q.Lt (-yS 5 f (K + 1 + 1)) Y := Q.lt_trans (q_neg_lt hYt) hYY
  have hYn : Q.Le (-yS 5 f (K + 1 + 1)) Y := Q.le_of_lt h1
  have inT : ∀ z, (boxT (XS 5 (K + 1)) Y (yS 5 f (K + 1 + 1)) hYt).In z → (rleft (K + 1) f).In z := fun z hz =>
    boxT_mono (X := XS 5 (K + 1)) (h := hYt) (h' := hYtop) hYn (Q.le_refl _) hz
  have inC : ∀ z, (boxT (XS 5 (K + 1)) (-yS 5 f (K + 1 + 1)) (-Y) (q_neg_lt hYt)).In z → (rleft (K + 1) f).In z :=
    fun z hz => boxT_mono (X := XS 5 (K + 1)) (h := q_neg_lt hYt) (h' := hYtop) (Q.le_refl _)
      (Q.le_of_lt (Q.lt_trans hYY hYt)) hz
  -- UCS on the old rectangle
  obtain ⟨ωo, hHo⟩ := left_ucs (K := K + 1) (f := f) (m := m) hW N
  have hold := hR hW hm hTL hmL E hHo
  obtain ⟨HG⟩ := holoGT_left (K := K + 1) (f := f) hW
  obtain ⟨ωZ, hHZ⟩ := ucs_FwF (gmH (K + 1) f N) (sub_big) HG m
  have hbox : ∀ z, (rleft (K + 1) f).In z → PBox 1 0 (MK (K + 1) + 1) z := fun z hz =>
    in_pboxP (rleft_bd (K + 1) f) hz q_abs1 q_abs0
  have hK := ucs_mul (UCS.mono (sub_big) (gmH (K + 1) f N).uF) ((kern_ucs 1 0 (8 + 1) (MK (K + 1) + 1)).mono hbox)
    (fun z hz => (gmH (K + 1) f N).bF z (sub_big z hz)) (fun z hz => kern_bd_box (hbox z hz))
  have hHe : ∀ {a b : Cx}, Eqv a b → Eqv (HLf N (XS 5 (K + 1)) W m a) (HLf N (XS 5 (K + 1)) W m b) :=
    fun h => add_respects (mul_respects (gm_respects N _ h) (kern_respects 1 0 _ h))
      (neg_respects (mul_respects (gm_respects N _ h) (mul_respects (GTD_resp _ _ h) (kern_respects 0 0 _ (GT_resp _ _ h)))))
  -- the two cuts
  have hU1 : UCS (boxT (XS 5 (K + 1)) (-yS 5 f (K + 1 + 1)) Y h1).In (HLf N (XS 5 (K + 1)) W m) ωo :=
    UCS.mono (fun z hz => boxT_mono (X := XS 5 (K + 1)) (h := h1) (h' := hYtop) (Q.le_refl _) (Q.le_of_lt hYt) hz) hHo
  have sp1 := rint_vsplit_T hHe (X := XS 5 (K + 1)) (h := hYtop) (y := Y) h1 hYt hHo hMo hYM hU1 (UCS.mono inT hHo)
  have hM1 : (boxT (XS 5 (K + 1)) (-yS 5 f (K + 1 + 1)) Y h1).Bd (MK (K + 1)) :=
    ⟨mk_x1 _ _, mk_x2 _, qabs_neg_le hTop, hYM⟩
  have sp2 := rint_vsplit_T hHe (X := XS 5 (K + 1)) (h := h1) (y := -Y) (q_neg_lt hYt) hYY hU1
    hM1 (qabs_neg_le hYM) (UCS.mono inC hHo)
    (UCS.mono (fun z hz => boxT_mono (X := XS 5 (K + 1)) (h := hYY) (h' := hYtop) (Q.le_of_lt (q_neg_lt hYt))
      (Q.le_of_lt hYt) hz) hHo)
  -- the thin box
  have hHt : UCS (boxT (XS 5 (K + 1)) Y (yS 5 f (K + 1 + 1)) hYt).In (HLf N (XS 5 (K + 1)) W m) ωo := UCS.mono inT hHo
  have hKt := UCS.mono inT hK
  have hZt := UCS.mono inT hHZ
  have hNt := ucs_neg hZt
  have eA := rint_add hKt hNt hHt hMt
  have eN := rint_neg hZt hNt hMt
  have hout : OutM (boxT (XS 5 (K + 1)) Y (yS 5 f (K + 1 + 1)) hYt) 8 (1, 0) :=
    Or.inr (Or.inr (Or.inl (Q.le_trans (q9le K) hY1)))
  have c0 := cauchy_pt (gmH (K + 1) f N) (mk_one (K + 1)) (boxT (XS 5 (K + 1)) Y (yS 5 f (K + 1 + 1)) hYt)
    (fun z hz => sub_big z (inT z hz)) hMt hout hKt
  have hYv : Eqv (rint (HLf N (XS 5 (K + 1)) W m) (boxT (XS 5 (K + 1)) Y (yS 5 f (K + 1 + 1)) hYt) hHt hMt)
      (-rint (HZt (XS 5 (K + 1)) W m (gm N (gmI (XS 5 (K + 1))))) (boxT (XS 5 (K + 1)) Y (yS 5 f (K + 1 + 1)) hYt)
        hZt hMt) :=
    eqv_trans eA (eqv_trans (add_respects c0 eN) (zero_add' _))
  -- the mirror box
  have hHc : UCS (boxT (XS 5 (K + 1)) (-yS 5 f (K + 1 + 1)) (-Y) (q_neg_lt hYt)).In (HLf N (XS 5 (K + 1)) W m) ωo :=
    UCS.mono inC hHo
  have cj := rint_conj_T hHe (fun s hs => hlf_sym (K := K + 1) hW (inT s hs)) hHt hHc hMt hMc
  -- the residues of the thin box
  have hXL : 4 * zXT (5 + 2 * (K + 1) + 3) + 3 ≤ XS 5 (K + 1) :=
    le_natSumK (fun k => 4 * zXT (5 + 2 * k + 3) + 3) (K + 1) (Nat.le_refl _)
  have hy2 : Q.Le (yS 5 f (K + 1 + 1)) (mq (5 + 2 * (K + 1) + 2) + invSucc 3) := by
    have h := yS_hi 5 f (K + 1 + 1)
    rw [k2eq K] at h
    exact h
  have hWy2 : Q.Le (yS 5 f (K + 1 + 1)) (mq W + -invSucc 1) := Q.le_trans (yS_hi 5 f (K + 1 + 1)) (top_le_W hW)
  have hWy1 : Q.Le (-mq W + invSucc 1) Y := Q.le_trans (qWle K W hW) hY1
  have bz := zeta_box_g (X := XS 5 (K + 1)) (T := 5 + 2 * (K + 1)) (c := cY + clT (5 + 2 * (K + 1 + 1))) hYt
    (x1_le1 (K + 1)) hXL (two_le_T K) (HLine.mono hLY (Nat.le_add_right _ _))
    (HLine.mono (hL (K + 1 + 1) (Nat.le_refl _)) (Nat.le_add_left _ _)) (Q.le_trans (q4le K) hY1) hY1 hy2
    (one_le_W hW) hWy1 hWy2 hmY (gmH (K + 1) f N) (mk_one (K + 1)) (fun z hz => sub_big z (inT z hz)) hMt E hZt
  -- combine
  have hNew := rint_congr (UCS.mono (fun z hz => boxT_mono (X := XS 5 (K + 1)) (h := hYY) (h' := hYtop)
      (Q.le_of_lt (q_neg_lt hYt)) (Q.le_of_lt hYt) hz) hHo) hH ⟨mk_x1 _ _, mk_x2 _, qabs_neg_le hYM, hYM⟩
    (rleftL_bd hY1 hY2) (fun z _ => eqv_refl (HLf N (XS 5 (K + 1)) W m z))
  have hsplit := eqv_trans sp1 (add_respects (eqv_trans sp2 (add_respects (eqv_refl _) hNew)) (eqv_refl _))
  exact comb_res hsplit cj hYv hold bz

end Cx

end TDLean.Constructive
