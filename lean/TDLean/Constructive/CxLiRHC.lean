/-
  TDLean.Constructive.CxLiRHC -- **W1066: under RH, `2πλ_n ≥ −(errors)` on one wide rectangle**
  (move 14, L4).

  **`Cx.li_contour`**: under RH, for every good height `y` (`WSide k K_g`), every `a` with `2n ≤ a + 1`, `N`,
  and bounds `L_F ≥ lfB(·)` (log growth of `ξ′/ξ`) and `e_b ≥ e^{c(X² − y²)}`,

      Im(2πi λ_n) ≥ −5/(N+1) − ε_bot − ε_right − ε_B,

  where `ε_bot = O(2^{2n}·e_b·(K_g(k+1)² + L_F)·X)`, `ε_right = O(n²/a² · L_F · y)` and `ε_B = O(c)` (`c = 1/((a+2)²+1)`).
  The proof cuts `R = [1/2 − X, X] × [−y, y]` into six pieces (`Cx.lg_split5`), applies `Cx.li_piece_rh` on the
  five pieces off the clamp square, `Cx.li_box1` on the box around `w = 1/2`, and bounds `∮_{∂R}` by the bottom
  side and the right edge of the odd part (`Cx.lg_rotodd`, `Cx.le_bot_pt`, `Cx.le_right_pt`).

  This is a consequence of RH; RH is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiRHB

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem lc_M2 (a k : Nat) : 2 ≤ lcM a k := by unfold lcM; omega
theorem lc_E01 (Eb : Nat) : 1 ≤ 2 * (2 * Eb + 1) + 1 := by omega
theorem lc_E0b {Eb : Nat} (h : 7 ≤ 2 * Eb + 1) : 7 ≤ 2 * (2 * Eb + 1) + 1 := by omega
theorem lc_12 : 1 ≤ 2 := by decide

theorem lc_im_lb {Y : Cx} {e : Q} (h : R.Le (norm Y) (R.ofQ e)) : R.Le (-(R.ofQ e)) Y.im :=
  R.le_trans (R.neg_le_neg h) (R.le_trans (R.neg_le_neg (abs_im_le Y)) (R.le_trans (R.neg_le_neg (R.neg_le_abs Y.im))
    (R.le_of_eqv (RE.eqv [Y.im] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrc))))

theorem lc_prod_r {LF : Nat} {e : Q} {E L : R} (he : R.Le E (R.ofQ (mq 3))) (hL : R.Le L (R.ofQ (mq LF)))
    (hL0 : R.Le (R.ofQ 0) L) (hP : Q.Le 0 e) :
    R.Le (R.ofQ e * (R.ofQ (mq 2) * E) * L) (R.ofQ (e * (mq 2 * mq 3) * mq LF)) := by
  have h2 : R.Le (R.ofQ (mq 2) * E) (R.ofQ (mq 2 * mq 3)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) he) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
  exact R.le_trans (rmul_le2 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hP) h2) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
    hL (R.ofQ_le (Q.mul_nonneg hP (Q.mul_nonneg (ofInt_nonneg 2) (ofInt_nonneg 3)))) hL0)
    (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))

/-! ## The error terms -/

/-- The bound of `‖ξ′·kern(ξ)‖` on the residue box (`xiHolo` at size `2`, kernel index `8`). -/
abbrev lcBF : Nat := XB' (2 * 2) * (2 * XB (2 * 2) * ((2 * 3 + 2) * (2 * 3 + 2)))

/-- The bottom side error. -/
abbrev lcEbot {k Kg : Nat} (G : WSide k Kg) (a m LF : Nat) (eb : Q) : Q :=
  (mq (2 ^ (m + 1) + 2 ^ (m + 1)) * (mq 2 * eb) * (mq (Kg * (k + 1) * (k + 1)) + mq LF)) *
      Q.abs (mq (a + 2) - (hfQ - mq (a + 2))) +
    (mq (2 ^ (m + 1) + 2 ^ (m + 1)) * (mq 2 * eb) * (mq (Kg * (k + 1) * (k + 1)) + mq LF)) *
      Q.abs (mq (a + 2) - (hfQ - mq (a + 2)))

/-- The right edge error. -/
abbrev lcErt {k Kg : Nat} (G : WSide k Kg) (a m LF : Nat) : Q :=
  (mq (2 * (m + 1)) * invSucc a * (mq (2 * (m + 1)) * invSucc a) * (mq 2 * mq 3) * mq LF) * Q.abs (G.y - -G.y) +
    (mq (2 * (m + 1)) * invSucc a * (mq (2 * (m + 1)) * invSucc a) * (mq 2 * mq 3) * mq LF) * Q.abs (G.y - -G.y)

/-- The residue box error. -/
abbrev lcEB (m a Eb : Nat) : Q :=
  mq 4 * (mq (lpBW m (2 * (2 * Eb + 1) + 1) 2) * (mq 3 * invSucc (lcC a)) * mq lcBF) *
    (Q.abs ((hfQ + invSucc (2 * Eb + 1)) - (hfQ - invSucc (2 * Eb + 1))) +
      Q.abs (invSucc (2 * Eb + 1) - -invSucc (2 * Eb + 1)))

theorem lq_offX (a : Nat) : Q.Le (invSucc 3 + invSucc 8) (mq (a + 2)) := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega

theorem lc_x2 {B : Nat} (hB : 7 ≤ B) : Q.Le (hfQ - invSucc B) (invSucc 3 + invSucc 1) :=
  Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (invSucc_nonneg B))) (by decide)

set_option maxHeartbeats 1000000 in
/-- **Under RH, `Im(2πi λ_n) ≥ −5/(N+1) − ε_bot − ε_right − ε_B`** on the wide rectangle at a good height. -/
theorem li_contour (hRH : RiemannHypothesis) {k Kg : Nat} (G : WSide k Kg) (m a N : Nat) (hn : 2 * (m + 1) ≤ a + 1)
    {A Eb : Nat} (hA : ∀ i, R.Le (R.ofQ (mq (i + 1)) * R.abs (xiA (i + 1))) (R.ofQ (mq A)))
    (hEb : 8 * (2 * A + 1) + ωh 1 ≤ Eb) {LF : Nat} {eb : Q} (heb0 : Q.Le 0 eb)
    (hLF1 : R.Le (lfB (2 * lcM a k + 1)) (R.ofQ (mq LF))) (hLF2 : R.Le (lfB (2 * lcM a k + 1 + 1)) (R.ofQ (mq LF)))
    (heb : R.Le (R.exp (R.ofQ (invSucc (lcC a) * (mq (a + 2) * mq (a + 2)) + -(invSucc (lcC a) * (G.y * G.y)))))
      (R.ofQ eb)) :
    R.Le (-(R.ofQ (mq 5 * invSucc N) + R.ofQ (lcEbot G a m LF eb + lcErt G a m LF) + R.ofQ (lcEB m a Eb)))
      (c2pi * ofR (liL (m + 1))).im := by
  have hB7 := lc_B7 hEb
  obtain ⟨c0, hc0⟩ := rh_xi_off hRH (2 * lcM a k + 1) 8
  have hM := lcR_bd G a
  have hM1 := lc_M1 a k
  have hc : ∀ w : Cx, R.Le (norm w) (R.ofQ (mq (2 * lcM a k))) →
      R.Le (R.ofQ (invSucc 8)) (R.abs (w.re + -R.ofQ (invSucc 3))) → R.Le (R.ofQ (invSucc c0)) (norm (Xi w)) :=
    fun w h h' => hc0 w (R.le_trans h (mq_cast_le (Nat.le_succ _))) h'
  have hFe : ∀ {x y : Cx}, Eqv x y → Eqv (liPhi (m + 1) (2 * (2 * Eb + 1) + 1) (lcC a) (2 * (2 * c0 + 2 * G.c + 7) + 2) x)
      (liPhi (m + 1) (2 * (2 * Eb + 1) + 1) (lcC a) (2 * (2 * c0 + 2 * G.c + 7) + 2) y) :=
    fun e => lg_phi_resp _ _ _ _ e
  have h1 := lq_1 a
  have h2 := lq_2 hB7
  have h3 := lq_3 (2 * Eb + 1)
  have h4 := lq_4 a (2 * Eb + 1)
  have h7 : Q.Lt (invSucc (2 * Eb + 1)) G.y := Q.lt_of_lt_of_le (lq_7 (2 * Eb) k) G.ylo
  have h5 : Q.Lt (-G.y) (-invSucc (2 * Eb + 1)) := wq_neg_lt h7
  have h6 := lq_6 (2 * Eb + 1)
  have hM2 := lc_M2 a k
  have hxa : Q.Le (Q.abs (-invSucc 3)) (mq (lcM a k)) := Q.le_trans (lq_abs_nb 3) (mq_le_of hM1)
  have hxb : Q.Le (Q.abs (hfQ - invSucc (2 * Eb + 1))) (mq (lcM a k)) := Q.le_trans (lq_abs_hb _) (mq_le_of hM2)
  have hxc : Q.Le (Q.abs (hfQ + invSucc (2 * Eb + 1))) (mq (lcM a k)) := Q.le_trans (lq_abs_hb' _) (mq_le_of hM2)
  have hya : Q.Le (Q.abs (-invSucc (2 * Eb + 1))) (mq (lcM a k)) := Q.le_trans (lq_abs_nb _) (mq_le_of hM1)
  have hyb : Q.Le (Q.abs (invSucc (2 * Eb + 1))) (mq (lcM a k)) := Q.le_trans (lq_abs_b _) (mq_le_of hM1)
  have B1 : (rcutL (lcR G a) (-invSucc 3) h1).Bd (lcM a k) := ⟨hM.x1, hxa, hM.y1, hM.y2⟩
  have B2 : (rcutL (lgR1 (lcR G a) h2 h3 h4) (hfQ - invSucc (2 * Eb + 1)) h2).Bd (lcM a k) := ⟨hxa, hxb, hM.y1, hM.y2⟩
  have B3 : (rcutLo (lgCol (lcR G a) h2 h3 h4) (-invSucc (2 * Eb + 1)) h5).Bd (lcM a k) := ⟨hxb, hxc, hM.y1, hya⟩
  have B4 : (rcutLo (lgC2 (lcR G a) h2 h3 h4 h6 h7) (invSucc (2 * Eb + 1)) h6).Bd (lcM a k) := ⟨hxb, hxc, hya, hyb⟩
  have B5 : (rcutHi (lgC2 (lcR G a) h2 h3 h4 h6 h7) (invSucc (2 * Eb + 1)) h7).Bd (lcM a k) := ⟨hxb, hxc, hyb, hM.y2⟩
  have B6 : (rcutR (lgR2 (lcR G a) h2 h3 h4) (hfQ + invSucc (2 * Eb + 1)) h4).Bd (lcM a k) := ⟨hxc, hM.x2, hM.y1, hM.y2⟩
  have BB : (rcutLo (lgC2 (lcR G a) h2 h3 h4 h6 h7) (invSucc (2 * Eb + 1)) h6).Bd 2 :=
    ⟨lq_abs_hb _, lq_abs_hb' _, Q.le_trans (lq_abs_nb _) (by decide), Q.le_trans (lq_abs_b _) (by decide)⟩
  obtain ⟨_, hF⟩ := lg_phi_ucs hM (m + 1) (2 * (2 * Eb + 1) + 1) (lcC a) (2 * (2 * c0 + 2 * G.c + 7) + 2)
  obtain ⟨_, U1⟩ := lg_phi_ucs B1 (m + 1) (2 * (2 * Eb + 1) + 1) (lcC a) (2 * (2 * c0 + 2 * G.c + 7) + 2)
  obtain ⟨_, U2⟩ := lg_phi_ucs B2 (m + 1) (2 * (2 * Eb + 1) + 1) (lcC a) (2 * (2 * c0 + 2 * G.c + 7) + 2)
  obtain ⟨_, U3⟩ := lg_phi_ucs B3 (m + 1) (2 * (2 * Eb + 1) + 1) (lcC a) (2 * (2 * c0 + 2 * G.c + 7) + 2)
  obtain ⟨_, U4⟩ := lg_phi_ucs B4 (m + 1) (2 * (2 * Eb + 1) + 1) (lcC a) (2 * (2 * c0 + 2 * G.c + 7) + 2)
  obtain ⟨_, U5⟩ := lg_phi_ucs B5 (m + 1) (2 * (2 * Eb + 1) + 1) (lcC a) (2 * (2 * c0 + 2 * G.c + 7) + 2)
  obtain ⟨_, U6⟩ := lg_phi_ucs B6 (m + 1) (2 * (2 * Eb + 1) + 1) (lcC a) (2 * (2 * c0 + 2 * G.c + 7) + 2)
  obtain ⟨_, UB⟩ := lg_phi_ucs BB (m + 1) (2 * (2 * Eb + 1) + 1) (lcC a) (2 * (2 * c0 + 2 * G.c + 7) + 2)
  have es := lg_split5 hFe (lcR G a) h1 h2 h3 h4 h5 h6 h7 hF hM hxa hxb hxc hya hyb U1 B1 U2 B2 U3 B3 U4 B4 U5 B5 U6 B6
  have hE0 := lc_E0b hB7
  have hfb : Q.Le (invSucc (2 * (2 * Eb + 1) + 1)) (invSucc (2 * Eb + 1)) := invSucc_anti (lc_E0 Eb)
  -- the five pieces
  have p1 := li_piece_rh hRH B1 hM1 (la_low_mono (lc_c0 c0 G.c) (la_low_off B1 hc fun z hz =>
      la_off_le (R.le_trans hz.1.2 (R.ofQ_le lq_off_m)))) hE0
    (fun z hz => la_far_le (q := invSucc 1) (invSucc_anti (lc_E01 Eb)) (R.le_trans hz.1.2
      (R.ofQ_le (show Q.Le (-invSucc 3) (invSucc 1 + -invSucc 1) by decide))))
    m (lcC a) N U1
  have p2 := li_piece_rh hRH B2 hM1 (la_low_mono (lc_c0g c0 G.c) (la_low_strip G h2 (lc_x2 hB7) B2 hc
      (la_off_le (R.ofQ_le lq_off_m)) (la_off_ge (R.ofQ_le (lq_off_hb hB7))))) hE0
    (fun z hz => la_far_le hfb hz.1.2) m (lcC a) N U2
  have p3 := li_piece_rh hRH B3 hM1 (la_low_mono (lc_c0 c0 G.c) (la_low_off B3 hc fun z hz =>
      la_off_ge (R.le_trans (R.ofQ_le (lq_off_hb hB7)) hz.1.1))) hE0
    (fun z hz => la_far_ile hfb hz.2.2) m (lcC a) N U3
  have p4 := li_piece_rh hRH B5 hM1 (la_low_mono (lc_c0 c0 G.c) (la_low_off B5 hc fun z hz =>
      la_off_ge (R.le_trans (R.ofQ_le (lq_off_hb hB7)) hz.1.1))) hE0
    (fun z hz => la_far_ige hfb hz.2.1) m (lcC a) N U5
  have p5 := li_piece_rh hRH B6 hM1 (la_low_mono (lc_c0 c0 G.c) (la_low_off B6 hc fun z hz =>
      la_off_ge (R.le_trans (R.ofQ_le (lq_off_hb' _)) hz.1.1))) hE0
    (fun z hz => la_far_ge hfb hz.1.1) m (lcC a) N U6
  -- the residue box
  have hbox := li_box1 BB lc_12 (C0 := 1) (by decide) (by decide) (lq_m1 (2 * Eb + 1)) (lq_m2 (2 * Eb + 1))
    (lq_m3 (2 * Eb + 1)) (lq_m4 (2 * Eb + 1)) hA hEb (lc_kg7 c0 G.c)
    (fun z hz => lc_hin hz.1.1 hz.1.2 hz.2.1 hz.2.2) m (lcC a) UB
  have eB := rint_congr U4 UB B4 BB fun _ _ => eqv_refl _
  have hb : R.Le (-(R.ofQ (lcEB m a Eb))) ((rint _ _ U4 B4).im + (c2pi * ofR (liL (m + 1))).im) :=
    R.le_trans (lc_im_lb hbox) (R.le_of_eqv (R.add_respects (R.eqv_symm eB.2) (R.eqv_refl _)))
  -- the bottom side and the right edge
  have hxs : Q.Eqv (hfQ - (lcR G a).x2) (lcR G a).x1 := Q.eqv_refl _
  have hxs' : Q.Eqv (hfQ - (lcR G a).x1) (lcR G a).x2 := lq_xs' a
  have hys : Q.Eqv (0 - (lcR G a).y2) (lcR G a).y1 := wys G.y
  have hys' : Q.Eqv (0 - (lcR G a).y1) (lcR G a).y2 := wys' G.y
  have hFr := ucs_rot hxs hxs' hys hys' hF
  have hFo := ucs_add hF (ucs_neg hFr)
  have er := lg_rotodd hFe hxs hxs' hys hys' hF hFr hFo hM
  have hoff : ∀ w : Cx, R.Le (norm w) (R.ofQ (mq (2 * lcM a k + 1))) →
      R.Le (R.ofQ (invSucc 2)) (R.abs (w.re + -R.ofQ (invSucc 3))) → R.Le (R.ofQ (invSucc c0)) (norm (Xi w)) :=
    fun w h h' => hc0 w h (R.le_trans (R.ofQ_le (invSucc_anti (by decide))) h')
  have hbot := intI_bound (hp_uci hFo (Q.le_refl _) (Q.le_of_lt (lcR G a).hy) (lcM a k)) hM.x1 hM.x2
    (c := mq (2 ^ (m + 1) + 2 ^ (m + 1)) * (mq 2 * eb) * (mq (Kg * (k + 1) * (k + 1)) + mq LF))
    (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) heb0))
      (Q.add_nonneg (ofInt_nonneg _) (ofInt_nonneg _)))
    (fun t _ => R.le_trans (le_bot_pt G hoff (lc_kg1 c0 G.c) (lc_kg2 c0 G.c) (m + 1) (2 * (2 * Eb + 1) + 1) (lcC a)
      (X := mq (a + 2)) (ofInt_nonneg _) (lc_hx a (R.clampQ_lo _ _ t) (R.clampQ_hi (Q.le_of_lt (lcR G a).hx) t))
      (in_ballR hM (hp_in (lcR G a) (Q.le_refl _) (Q.le_of_lt (lcR G a).hy) t)) (lc_hy G))
      (lc_prod_q (P := 0) heb0 heb hLF2 (R.exp_nonneg _) (lfB_nonneg _) (ofInt_nonneg _)))
  have hexp : R.Le (R.exp (R.ofQ (invSucc (lcC a) * (mq (a + 2) * mq (a + 2))))) (R.ofQ (mq 3)) :=
    R.le_trans (R.exp_mono (R.ofQ_le (lc_cX a))) e_le3
  have hrt := intI_bound (vp_uci hFo (Q.le_of_lt (lcR G a).hx) (Q.le_refl _) (lcM a k)) hM.y1 hM.y2
    (c := mq (2 * (m + 1)) * invSucc a * (mq (2 * (m + 1)) * invSucc a) * (mq 2 * mq 3) * mq LF)
    (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
      (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))) (ofInt_nonneg _))
    (fun t _ => R.le_trans (norm_mul_cI _) (R.le_trans (le_right_pt (lc_kg2 c0 G.c) (m + 1) (2 * (2 * Eb + 1) + 1) (lcC a) a hn
      (in_ballR hM (vp_in (lcR G a) (Q.le_of_lt (lcR G a).hx) (Q.le_refl _) t))
      (hc0 _ (R.le_trans (in_ballR hM (vp_in (lcR G a) (Q.le_of_lt (lcR G a).hx) (Q.le_refl _) t))
        (mq_cast_le (Nat.le_succ _))) (la_off_ge (R.ofQ_le (lq_offX a)))))
      (lc_prod_r hexp hLF1 (lfB_nonneg _) (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
        (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))))))
  have hr : R.Le (rint _ (lcR G a) hF hM).im (R.ofQ (lcEbot G a m LF eb + lcErt G a m LF)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (abs_im_le _) (R.le_trans (R.le_of_eqv (norm_respects er))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hbot hrt) (R.le_of_eqv R.ofQ_add)))))
  exact lc_fin es.2 p1 p2 p3 p4 p5 hb hr

end Cx

end TDLean.Constructive
