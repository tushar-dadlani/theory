/-
  TDLean.Constructive.CxEFJoin2 -- **W321: explicit formula EF7d-f, the two contours agree on `Re s = 9/8`**.

  The `ψ₁` contour of W301 lives on `[1 − δ/2, c] × [−(T+2), T+2]` with the integrand
  `F_z = (Q + 1/(s−1))·g_z`, `Q = −ζ′/ζ − 1/(s−1)` from the zero-free region; the left rectangle of W320 carries
  `g·(1/(s−1) − G′/G)`. To join them along `Re s = 9/8`:
  * `Cx.contour_sub`: `∮ F_z = 2πi·X²/2` on any sub-rectangle around `1` (the proof of `Cx.contour_val`);
  * `Cx.rright_zero`: hence `∮ F_z = 0` on the right part `[9/8, c] × [−(T+2), T+2]` (`c = 1 + 1/(j+1)`, `j ≤ 6`);
  * `Cx.fz_agree`: on `Re s ≥ 9/8` inside both rectangles the two integrands agree: `Q = −G′/G` (both are built
    from the same `η`, which does not depend on its strip index or clamp, and the clamped `1/G` is exact once
    the clamp index exceeds the region's apartness constant), the kernels at `1` agree (`|s − 1| ≥ 1/8`), and
    `g = g_z`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFLeftG
import TDLean.Constructive.CxPNTPsi1

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem Fz_respects (N T j : Nat) {a b : Cx} (h : Eqv a b) : Eqv (Fz N T j a) (Fz N T j b) :=
  mul_respects (add_respects (qTot_respects T h) (kern_respects _ _ _ h)) (gz_respects N h)

/-- **`∮ F_z = 2πi·X²/2` on any sub-rectangle containing a neighbourhood of `1`.** -/
theorem contour_sub (N T j : Nat) (r : Rct) (sub : ∀ z, r.In z → (zcR T j).In z) (hM : r.Bd (T + 4))
    (hx1 : Q.Lt r.x1 (1 + -invSucc (pE1 T j))) (hx2 : Q.Lt (1 + invSucc (pE1 T j)) r.x2)
    (hy1 : Q.Lt r.y1 (0 + -invSucc (pE1 T j))) (hy2 : Q.Lt (0 + invSucc (pE1 T j)) r.y2)
    {ω : Nat → Nat} (hF : UCS r.In (Fz N T j) ω) :
    Eqv (rint (Fz N T j) r hF hM) (c2pi * ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1))) := by
  have hDe : ∀ {a b : Cx}, Eqv a b → (zcR T j).In a → (zcR T j).In b := fun h ha => Rct.In_respects h ha
  obtain ⟨G1, ω1, B1, B1', d1, b1, b1'⟩ := holo_mul (holo_qTot T j) (holo_gz N T j)
  have hP1e : ∀ {a b : Cx}, Eqv a b → Eqv (qTot T a * gz N a) (qTot T b * gz N b) :=
    fun h => mul_respects (qTot_respects T h) (gz_respects N h)
  have hP1 := ucs_of_deriv hDe hP1e d1 b1'
  have c1 := rect_cauchy hP1e hP1 d1 (M := T + 4) (by omega) r sub hM
  obtain ⟨G2, ω2, B2, B2', d2, b2, b2'⟩ := holo_gz N T j
  have hGe : ∀ {a b : Cx}, Eqv a b → Eqv (gz N a) (gz N b) := fun h => gz_respects N h
  have hG := ucs_of_deriv hDe hGe d2 b2'
  have hbox : ∀ z, r.In z → PBox 1 0 (T + 4 + 1) z := fun z hz => in_pboxP hM hz q_abs1 q_abs0
  have hK := ucs_mul (hG.mono sub) ((kern_ucs 1 0 (pE1 T j + 1) (T + 4 + 1)).mono hbox)
    (fun z hz => b2 z (sub z hz)) (fun z hz => kern_bd_box (hbox z hz))
  have c2 := rect_cif hGe hG d2 (fun z hz => b2 z hz) b2' (M := T + 4) (by omega) q_abs1 q_abs0 r
    sub hM hbox hx1 hx2 hy1 hy2 hK
  have hS := ucs_add (hP1.mono sub) hK
  have e1 := rint_congr hF hS hM hM fun z _ => fz_alg _ _ _
  have e2 := rint_add (hP1.mono sub) hK hS hM
  exact eqv_trans e1 (eqv_trans e2 (eqv_trans (add_respects c1 (eqv_trans c2 (mul_respects (eqv_refl _) (gz_one N))))
    (zero_add' _)))

theorem sc_lt_cj {j : Nat} (hj : j ≤ 6) : Q.Lt σc (cj j) := by unfold cj; qfx

theorem x1_lt_sc (T j : Nat) : Q.Lt (zcR T j).x1 σc :=
  Q.lt_of_le_of_lt (one_sub_le _ (half_nonneg T)) (by decide)

theorem sc_abs (T : Nat) : Q.Le (Q.abs σc) (mq (T + 4)) := pabsQ_le (by qfx) (by qfx)

theorem pE1_ge8 (T j : Nat) : 8 ≤ pE1 T j := by unfold pE1; have := (zdT T).den_pos; omega

theorem e1_sc (T j : Nat) : Q.Lt (1 + invSucc (pE1 T j)) σc :=
  Q.lt_of_le_of_lt (Q.add_le_add (Q.le_refl 1) (invSucc_anti (pE1_ge8 T j))) (by decide)

theorem bcb_alg (b c : Cx) : Eqv c ((b + c) + -b) :=
  ⟨RE.eqv [b.re, c.re] (e1 := .var 1) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) fun v => by qrpr,
    RE.eqv [b.im, c.im] (e1 := .var 1) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) fun v => by qrpr⟩

theorem canc3_alg {a b c v : Cx} (h : Eqv a (b + c)) (ha : Eqv a v) (hb : Eqv b v) : Eqv c (ofR (R.ofQ 0)) :=
  eqv_trans (bcb_alg b c) (eqv_trans (add_respects (eqv_symm h) (eqv_refl _))
    (eqv_trans (add_respects ha (neg_respects hb)) (sub_self_zero v)))

/-- **`∮ F_z = 0` on the right part** `[9/8, c] × [−(T+2), T+2]`. -/
theorem rright_zero (N T j : Nat) (hj : j ≤ 6) {ω : Nat → Nat}
    (hF : UCS (rcutR (zcR T j) σc (sc_lt_cj hj)).In (Fz N T j) ω) :
    Eqv (rint (Fz N T j) (rcutR (zcR T j) σc (sc_lt_cj hj)) hF
      ⟨sc_abs T, (zcR_bd T j).x2, (zcR_bd T j).y1, (zcR_bd T j).y2⟩) (ofR (R.ofQ 0)) := by
  obtain ⟨ω0, h0⟩ := Fz_ucs N T j
  have hs := rint_hsplit (fun h => Fz_respects N T j h) (zcR T j) (x1_lt_sc T j) (sc_lt_cj hj) h0 (zcR_bd T j)
    (sc_abs T)
  have cv := contour_val N T j h0
  have cm := contour_sub N T j (rcutL (zcR T j) σc (x1_lt_sc T j))
    (fun z hz => ⟨⟨hz.1.1, R.le_trans hz.1.2 (R.ofQ_le (Q.le_of_lt (sc_lt_cj hj)))⟩, hz.2⟩)
    ⟨(zcR_bd T j).x1, sc_abs T, (zcR_bd T j).y1, (zcR_bd T j).y2⟩ (e1_x1 T j) (e1_sc T j) (e1_y1 T j) (e1_y2 T j)
    (UCS.mono (fun z hz => ⟨⟨hz.1.1, R.le_trans hz.1.2 (R.ofQ_le (Q.le_of_lt (sc_lt_cj hj)))⟩, hz.2⟩) h0)
  exact eqv_trans (rint_congr hF (UCS.mono (fun z hz => ⟨⟨R.le_trans (R.ofQ_le (Q.le_of_lt (x1_lt_sc T j))) hz.1.1,
    hz.1.2⟩, hz.2⟩) h0) _ _ (fun _ _ => eqv_refl _)) (canc3_alg hs cv cm)

/-- `g = g_z` where both kernels are exact. -/
theorem gm_gzI (N X : Nat) {s : Cx} (h0 : Far 0 0 1 s) (h1 : Far (-1) 0 1 s) : Eqv (gm N (gmI X) s) (gz N s) :=
  gm_gz (E' := 2 * (2 * X + 1) + 1) (by omega) h0 h1

theorem fzag_alg (P k g : Cx) : Eqv ((-P + k) * g) (g * k + -(g * P)) :=
  ⟨RE.eqv [P.re, P.im, k.re, k.im, g.re, g.im]
      (e1 := .add (.mul (.add (.neg (.var 0)) (.var 2)) (.var 4)) (.neg (.mul (.add (.neg (.var 1)) (.var 3)) (.var 5))))
      (e2 := .add (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3))))
        (.neg (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))) fun v => by qr2,
    RE.eqv [P.re, P.im, k.re, k.im, g.re, g.im]
      (e1 := .add (.mul (.add (.neg (.var 0)) (.var 2)) (.var 5)) (.mul (.add (.neg (.var 1)) (.var 3)) (.var 4)))
      (e2 := .add (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))
        (.neg (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))) fun v => by qr2⟩

/-- **The two integrands agree on `Re s ≥ 9/8`** inside both rectangles. -/
theorem fz_agree {N T j K : Nat} {f : Nat → Nat} {W m : Nat} (hW : 5 + 2 * K + 3 ≤ W)
    (hmZ : 2 * zrK (T + 3) + 2 ≤ m) {s : Cx} (hz : (zcR T j).In s) (hsL : (rleft K f).In s)
    (hre : R.Le (R.ofQ σc) s.re) : Eqv (Fz N T j s) (HLf N (XS 5 K) W m s) := by
  have hZ := zcR_in hz
  have hb := inB_left hW s hsL
  have e1 : Eqv (eT (ofInt_nonneg W) (boxG_edom (XS 5 K) W 0) s) (rEta (zReg (T + 3)) s hZ) :=
    eta_eqv _ _ _ _ (clampSq_eqv hb)
  have e2 : Eqv (eTD (ofInt_nonneg W) (boxG_edom (XS 5 K) W 0) s) (rEtaD (zReg (T + 3)) s hZ) :=
    etaD_eqv _ _ _ _ (clampSq_eqv hb)
  have eG : Eqv (GT (ofInt_nonneg W) (boxG_edom (XS 5 K) W 0) s)
      (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * rEta (zReg (T + 3)) s hZ) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) e1)
  have eGD : Eqv (GTD (ofInt_nonneg W) (boxG_edom (XS 5 K) W 0) s)
      (rEta (zReg (T + 3)) s hZ + (s + -ofR (R.ofQ 1)) * rEtaD (zReg (T + 3)) s hZ) :=
    add_respects e1 (mul_respects (eqv_refl _) e2)
  have hlow : R.Le (R.ofQ (invSucc (zrK (T + 3)))) (norm (GT (ofInt_nonneg W) (boxG_edom (XS 5 K) W 0) s)) :=
    R.le_of_le_of_eqv ((zReg (T + 3)).apart s hZ) (norm_respects (eqv_symm eG))
  have a1 : Apart0 (GT (ofInt_nonneg W) (boxG_edom (XS 5 K) W 0) s + -ctr 0 0) :=
    ⟨zrK (T + 3), R.le_trans hlow (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩
  have k1 := kern_eq_inv (dsq_of_far (invSucc_nonneg _) hlow (hmG_mono hmZ)) a1
  have eW : Eqv (wF (GT (ofInt_nonneg W) (boxG_edom (XS 5 K) W 0)) (GTD (ofInt_nonneg W) (boxG_edom (XS 5 K) W 0)) m s)
      ((rEta (zReg (T + 3)) s hZ + (s + -ofR (R.ofQ 1)) * rEtaD (zReg (T + 3)) s hZ) *
        inv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * rEta (zReg (T + 3)) s hZ)
          ⟨(zReg (T + 3)).K, (zReg (T + 3)).apart s hZ⟩) :=
    mul_respects eGD (eqv_trans k1 (inv_resp (eqv_trans (wsub0 _) eG) _ _))
  have eq : Eqv (qTot T s) (-((rEta (zReg (T + 3)) s hZ + (s + -ofR (R.ofQ 1)) * rEtaD (zReg (T + 3)) s hZ) *
        inv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * rEta (zReg (T + 3)) s hZ)
          ⟨(zReg (T + 3)).K, (zReg (T + 3)).apart s hZ⟩)) := qTot_eq hZ
  have kk := kern_far (px := 1) (py := 0) (E := 8) (E' := pE1 T j) (pE1_ge8 T j)
    (Or.inl (farLo (q := 1) (a := σc) (by decide) hre))
  have gg := gm_gzI N (XS 5 K) (Or.inl (farLo (q := 0) (a := σc) (by decide) hre))
    (Or.inl (farLo (q := -1) (a := σc) (by decide) hre))
  show Eqv ((qTot T s + kern 1 0 (pE1 T j + 1) s) * gz N s) _
  exact eqv_trans (mul_respects (add_respects eq kk) (eqv_symm gg)) (eqv_trans (fzag_alg _ _ _)
    (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) (eqv_symm eW)))))

end Cx

end TDLean.Constructive
