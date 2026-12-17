/-
  TDLean.Constructive.CxEFPsiL -- **W359: EF11r, the explicit formula for `ψ₁` on the contour topped by the Landau
  line**.

  The left rectangle is `[x₁, 9/8] × [−Y, Y]` with `Y ≈ 2K + 7` the Landau line of `Cx.top_line_full`
  (`|G′/G| ≪ log² T` there, superpolynomial in nothing), its residues those of `Cx.left_res_L`; the right rectangle
  and Perron's formula are those of `Cx.psi1_explicit_bs`. Every boundary piece now carries a pointwise bound:
  * the top and bottom on the Landau line by `Cx.top_pt` (`g ≪ X^{c+1}/T²` times `log`-size `G′/G`);
  * the two ends `2K+6 ≤ |t| ≤ Y` of the right side by `Cx.right_pt`;
  * the left side `Re s = 1/(X+1)` by `Cx.left_pt` on the segments `[y_k, y_{k+1}]` (`g ≪ X/y_k²`), and the low box
    `|t| ≤ y₀` by `Cx.low_hlf_bd`.
  * **`Cx.psi1_explicit_L`**: `‖2πi ψ₁(X) − (2πi·X²/2 − (Σ_L − conj Σ_L))‖ ≤ Perron + 2·(residue reading) + pieces`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFPieces
import TDLean.Constructive.CxEFTopLine
import TDLean.Constructive.CxEFSharpPsi
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem q2_hi (X W : Nat) (hW : 1 ≤ W) : Q.Le (mq 2 + -x0G X W) (mq W) := by
  have h0 : (0 : Int) ≤ (W : Int) * X := Int.mul_nonneg (by omega) (by omega)
  have hW' : ((1 : Nat) : Int) ≤ (W : Int) := Int.ofNat_le.2 hW
  have h1 : (X : Int) * ((1 : Nat) : Int) ≤ (X : Int) * W := Int.mul_le_mul_of_nonneg_left hW' (by omega)
  simp only [x0G, Q.Le, invSucc, mq, ofInt, add_num, add_den, neg_num, neg_den]; push_cast at h1 ⊢
  revert h0 h1; iring_nf; intro h0 h1; omega

theorem q_sub_mq0 (a : Q) : Q.Eqv a (a + -mq 0) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem sc_le2 : Q.Le σc (mq 2) := by unfold σc Q.Le mq ofInt; decide

/-- **A point of the strip `[1/(X+1), 2] × [a, b]`, `|a|, |b| ≤ W`, lies in the clamp square.** -/
theorem boxG_of {X W : Nat} (hW : 1 ≤ W) {v : Cx} (h1 : R.Le (R.ofQ (invSucc X)) v.re) (h2 : R.Le v.re (R.ofQ (mq 2)))
    {a b : Q} (ha : Q.Le (-mq W) a) (hb : Q.Le b (mq W)) (h3 : R.Le (R.ofQ a) v.im) (h4 : R.Le v.im (R.ofQ b)) :
    Box (x0G X W) (mq 0) (mq W) v :=
  ⟨abs_subq_le h1 h2 (Q.le_trans (x0G_lo X W) (Q.add_le_add (invSucc_anti (by omega)) (Q.le_refl _))) (q2_hi X W hW),
    abs_subq_le h3 h4 (Q.le_trans ha (Q.le_of_eqv (q_sub_mq0 a))) (Q.le_trans (Q.le_of_eqv (Q.eqv_symm (q_sub_mq0 b))) hb)⟩

/-- **The integrand is real-symmetric** on the strip `[1/(X+1), 9/8] × [a, b]`, `|a|, |b| ≤ W`. -/
theorem hlf_symI {N X W m : Nat} (hW : 1 ≤ W) {s : Cx} (h1 : R.Le (R.ofQ (invSucc X)) s.re)
    (h2 : R.Le s.re (R.ofQ σc)) {a b : Q} (ha : Q.Le (-mq W) a) (hb : Q.Le b (mq W)) (h3 : R.Le (R.ofQ a) s.im)
    (h4 : R.Le s.im (R.ofQ b)) : Eqv (HLf N X W m (conj s)) (conj (HLf N X W m s)) := by
  have h2' := R.le_trans h2 (R.ofQ_le sc_le2)
  exact hlf_conj (boxG_of hW h1 h2' ha hb h3 h4) (boxG_of (a := -b) (b := -a) hW h1 h2' (Q.neg_le_neg' hb)
    (Q.le_trans (Q.neg_le_neg' ha) (Q.le_of_eqv (qneg_neg2 _)))
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_neg_eqv b))) (R.neg_le_neg h4))
    (R.le_trans (R.neg_le_neg h3) (R.le_of_eqv (ofQ_neg_eqv a))))

/-- **The two integrands agree (clamp-square form) on `Re s ≥ 9/8`** inside both rectangles. -/
theorem fz_agreeB {N T j X W m : Nat}
    (hmZ : 2 * zrK (T + 3) + 2 ≤ m) {s : Cx} (hz : (zcR T j).In s) (hb : Box (x0G X W) (mq 0) (mq W) s)
    (hre : R.Le (R.ofQ σc) s.re) : Eqv (Fz N T j s) (HLf N X W m s) := by
  have hZ := zcR_in hz
  have e1 : Eqv (eT (ofInt_nonneg W) (boxG_edom X W 0) s) (rEta (zReg (T + 3)) s hZ) :=
    eta_eqv _ _ _ _ (clampSq_eqv hb)
  have e2 : Eqv (eTD (ofInt_nonneg W) (boxG_edom X W 0) s) (rEtaD (zReg (T + 3)) s hZ) :=
    etaD_eqv _ _ _ _ (clampSq_eqv hb)
  have eG : Eqv (GT (ofInt_nonneg W) (boxG_edom X W 0) s)
      (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * rEta (zReg (T + 3)) s hZ) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) e1)
  have eGD : Eqv (GTD (ofInt_nonneg W) (boxG_edom X W 0) s)
      (rEta (zReg (T + 3)) s hZ + (s + -ofR (R.ofQ 1)) * rEtaD (zReg (T + 3)) s hZ) :=
    add_respects e1 (mul_respects (eqv_refl _) e2)
  have hlow : R.Le (R.ofQ (invSucc (zrK (T + 3)))) (norm (GT (ofInt_nonneg W) (boxG_edom X W 0) s)) :=
    R.le_of_le_of_eqv ((zReg (T + 3)).apart s hZ) (norm_respects (eqv_symm eG))
  have a1 : Apart0 (GT (ofInt_nonneg W) (boxG_edom X W 0) s + -ctr 0 0) :=
    ⟨zrK (T + 3), R.le_trans hlow (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩
  have k1 := kern_eq_inv (dsq_of_far (invSucc_nonneg _) hlow (hmG_mono hmZ)) a1
  have eW : Eqv (wF (GT (ofInt_nonneg W) (boxG_edom X W 0)) (GTD (ofInt_nonneg W) (boxG_edom X W 0)) m s)
      ((rEta (zReg (T + 3)) s hZ + (s + -ofR (R.ofQ 1)) * rEtaD (zReg (T + 3)) s hZ) *
        inv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * rEta (zReg (T + 3)) s hZ)
          ⟨(zReg (T + 3)).K, (zReg (T + 3)).apart s hZ⟩) :=
    mul_respects eGD (eqv_trans k1 (inv_resp (eqv_trans (wsub0 _) eG) _ _))
  have eq : Eqv (qTot T s) (-((rEta (zReg (T + 3)) s hZ + (s + -ofR (R.ofQ 1)) * rEtaD (zReg (T + 3)) s hZ) *
        inv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * rEta (zReg (T + 3)) s hZ)
          ⟨(zReg (T + 3)).K, (zReg (T + 3)).apart s hZ⟩)) := qTot_eq hZ
  have kk := kern_far (px := 1) (py := 0) (E := 8) (E' := pE1 T j) (pE1_ge8 T j)
    (Or.inl (farLo (q := 1) (a := σc) (by decide) hre))
  have gg := gm_gzI N X (Or.inl (farLo (q := 0) (a := σc) (by decide) hre))
    (Or.inl (farLo (q := -1) (a := σc) (by decide) hre))
  show Eqv ((qTot T s + kern 1 0 (pE1 T j + 1) s) * gz N s) _
  exact eqv_trans (mul_respects (add_respects eq kk) (eqv_symm gg)) (eqv_trans (fzag_alg _ _ _)
    (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) (eqv_symm eW)))))

/-- `|Im v| ≤ T + 1 ≤ W` and `1/(X+1) ≤ Re v ≤ 2` put `v` in the clamp square. -/
theorem boxG_abs {X W T : Nat} (hW : 1 ≤ W) (hTW : T + 1 ≤ W) {v : Cx} (h1 : R.Le (R.ofQ (invSucc X)) v.re)
    (h2 : R.Le v.re (R.ofQ (mq 2))) (h3 : R.Le (R.abs v.im) (R.ofQ (mq (T + 1)))) : Box (x0G X W) (mq 0) (mq W) v :=
  ⟨abs_subq_le h1 h2 (Q.le_trans (x0G_lo X W) (Q.add_le_add (invSucc_anti (by omega)) (Q.le_refl _))) (q2_hi X W hW),
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [v.im] (e1 := .add (.var 0) (.neg (.const (mq 0))))
      (e2 := .var 0) fun v => by qr2))) (R.le_trans h3 (mq_cast_le hTW))⟩

theorem qmq_lt {a b : Nat} (h : a < b) : Q.Lt (mq a) (mq b) := by unfold Q.Lt mq ofInt; simp only; push_cast; omega

theorem qnegW (W n : Nat) : Q.Le (-mq W) (mq n) := by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega

/-- The heights of the left side: the stack's lines `y₀ < ⋯ < y_K`, then the Landau line `Y` (then anything
increasing). -/
def yLs (f : Nat → Nat) (K : Nat) (Y : Q) (k : Nat) : Q :=
  if k ≤ K then yS 5 f k else if k = K + 1 then Y else mq (k + 2 * K + 8)

theorem yLs_le {f : Nat → Nat} {K : Nat} {Y : Q} {k : Nat} (hk : k ≤ K) : yLs f K Y k = yS 5 f k := by
  unfold yLs; rw [if_pos hk]

theorem yLs_top (f : Nat → Nat) (K : Nat) (Y : Q) : yLs f K Y (K + 1) = Y := by
  unfold yLs; rw [if_neg (by omega), if_pos rfl]

theorem yLs_hi {f : Nat → Nat} {K : Nat} {Y : Q} {k : Nat} (hk : K + 2 ≤ k) : yLs f K Y k = mq (k + 2 * K + 8) := by
  unfold yLs; rw [if_neg (by omega), if_neg (by omega)]

theorem yLs_lt {f : Nat → Nat} {K : Nat} {Y : Q} (hYK : Q.Lt (yS 5 f K) Y) (hY : Q.Le Y (mq (2 * K + 8))) :
    ∀ k, Q.Lt (yLs f K Y k) (yLs f K Y (k + 1)) := by
  intro k
  rcases Nat.lt_or_ge k K with h | h
  · rw [yLs_le (Nat.le_of_lt h), yLs_le h]; exact yS_lt 5 f k
  · rcases Nat.eq_or_lt_of_le h with h | h
    · rw [← h, yLs_le (Nat.le_refl _), yLs_top]; exact hYK
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← h', yLs_top, yLs_hi (by omega)]; exact Q.lt_of_le_of_lt hY (qmq_lt (by omega))
      · rw [yLs_hi (by omega), yLs_hi (by omega)]; exact qmq_lt (by omega)

/-- The Landau line at height `T = 2K + 7`. -/
abbrev YL (K iy : Nat) : Q := mq (5 + 2 * (K + 1)) + (y0c + mq iy * invSucc (ShL (5 + 2 * (K + 1))))

theorem yLd_lo (K iy : Nat) : Q.Le (mq (5 + 2 * (K + 1)) + -invSucc 3) (YL K iy) :=
  Q.add_le_add (Q.le_refl _) (Q.le_trans (show Q.Le (-invSucc 3) y0c by unfold y0c invSucc Q.Le; decide)
    (by unfold ShL; exact yl_lo _ iy))

theorem yLd_hi {K iy : Nat} (hiy : iy ≤ bpB (zK 7) (5 + 2 * (K + 1) + 6)) :
    Q.Le (YL K iy) (mq (5 + 2 * (K + 1)) + invSucc 3) :=
  Q.add_le_add (Q.le_refl _) (by unfold ShL; exact yl_hi hiy)

/-- The segments of the left side: `y_k ≥ 4 + 2k` and `y_{k+1} ≤ 2K + 7¼`. -/
theorem yLs_seg (f : Nat → Nat) {K : Nat} {Y : Q} (hY2 : Q.Le Y (mq (5 + 2 * (K + 1)) + invSucc 3)) {k : Nat}
    (hk : k ≤ K) : Q.Le (mq (4 + 2 * k)) (yLs f K Y k) ∧ Q.Le (yLs f K Y (k + 1)) (mq (2 * K + 7) + invSucc 3) := by
  refine ⟨?_, ?_⟩
  · rw [yLs_le hk]; exact Q.le_trans (by qfx) (yS_lo 5 f k)
  · rcases Nat.lt_or_ge k K with h | h
    · rw [yLs_le h]; exact Q.le_trans (yS_hi 5 f (k + 1)) (by qfx)
    · rw [show k = K by omega, yLs_top]; exact Q.le_trans hY2 (by qfx)

theorem norm_vp_le {x a b : Q} (t : R) (hx0 : Q.Le 0 x) (hx1 : Q.Le x 1) (ha : Q.Le 0 a) (hab : Q.Le a b) {S : Nat}
    (hS : Q.Le (1 + b) (mq S)) : R.Le (norm (vp x a b t)) (R.ofQ (mq S)) := by
  have c0 : R.Le (R.ofQ 0) (R.clampQ a b t) := R.le_trans (R.ofQ_le ha) (R.clampQ_lo a b t)
  show R.Le (R.abs (R.ofQ x) + R.abs (R.clampQ a b t)) _
  exact R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hx0))) (R.ofQ_le hx1))
    (R.le_trans (R.le_of_eqv (R.abs_of_nonneg c0)) (R.clampQ_hi hab t))) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le hS))

theorem norm_hp_le {y a b : Q} (t : R) (hy : Q.Le 0 y) (ha : Q.Le 0 a) (hab : Q.Le a b) {S : Nat}
    (hS : Q.Le (b + y) (mq S)) : R.Le (norm (hp y a b t)) (R.ofQ (mq S)) := by
  have c0 : R.Le (R.ofQ 0) (R.clampQ a b t) := R.le_trans (R.ofQ_le ha) (R.clampQ_lo a b t)
  show R.Le (R.abs (R.clampQ a b t) + R.abs (R.ofQ y)) _
  exact R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_of_nonneg c0)) (R.clampQ_hi hab t))
    (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hy)))) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le hS))

/-- `Cx.left_side_bd` with the top of the sequence named. -/
theorem left_side_Y {Hl : Cx → Cx} (hHe : ∀ {a b : Cx}, Eqv a b → Eqv (Hl a) (Hl b)) {X M N : Nat} {y : Nat → Q}
    (hy : ∀ k, Q.Lt (y k) (y (k + 1))) (h0 : Q.Lt (-y 0) (y 0)) {Y : Q} (hYe : y (N + 1) = Y) {hY : Q.Lt (-Y) Y}
    {ω : Nat → Nat} (hl : UCS (boxT X (-Y) Y hY).In Hl ω) (hMl : (boxT X (-Y) Y hY).Bd M)
    (hyM : ∀ k, k ≤ N + 1 → Q.Le (Q.abs (y k)) (mq M))
    (hFc : ∀ s, (rtall (qlt_X X) hy N).In s → Eqv (Hl (conj s)) (conj (Hl s)))
    (C : Nat → R) (hC : ∀ k, R.Le (R.ofQ 0) (C k))
    (hb : ∀ k, k ≤ N → ∀ t, R.Le (norm (Hl (vp (invSucc X) (y k) (y (k + 1)) t))) (C k))
    {CL : R} (hCL : R.Le (R.ofQ 0) CL) (hlow : ∀ t, R.Le (norm (Hl (vp (invSucc X) (-y 0) (y 0) t))) CL) :
    R.Le (norm (intI (fun t => Hl (vp (invSucc X) (-Y) Y t) * cI)
        (vp_uci hl (Q.le_refl _) (Q.le_of_lt (qlt_X X)) M) hMl.y1 hMl.y2))
      (rsumK (fun k => pieceB (C k) (y k) (y (k + 1))) (N + 1) + pieceB CL (-y 0) (y 0) +
        rsumK (fun k => pieceB (C k) (y k) (y (k + 1))) (N + 1)) := by
  subst hYe
  exact left_side_bd hHe hy h0 hl hMl hyM hFc C hC hb hCL hlow


/-! ## The constants -/

/-- The clamp index of `1/G`: large enough for every piece. -/
abbrev mEFL (K S0 : Nat) : Nat :=
  2 * (kgS 5 (K + 1) + KLow (TK K) + zrK (TK K + 3) +
    kgT (XS 5 (K + 1)) (5 + 2 * (K + 1)) (cLand (5 + 2 * (K + 1)) + clT (5 + 2 * (K + 1 + 1))) +
    (zK 7 * zK 7 + 2 * zK 7) +
    (RCs (XS 5 (K + 1)) S0 (cLand (5 + 2 * (K + 1))) * RCs (XS 5 (K + 1)) S0 (cLand (5 + 2 * (K + 1))) +
      2 * RCs (XS 5 (K + 1)) S0 (cLand (5 + 2 * (K + 1)))) +
    (RCs (XS 5 (K + 1)) S0 (8 * zXT (5 + 2 * K + 3) + 11) * RCs (XS 5 (K + 1)) S0 (8 * zXT (5 + 2 * K + 3) + 11) +
      2 * RCs (XS 5 (K + 1)) S0 (8 * zXT (5 + 2 * K + 3) + 11))) + 2

theorem m7_ge (a b c d e f g : Nat) : 2 * a + 2 ≤ 2 * (a + b + c + d + e + f + g) + 2 ∧
    2 * b + 2 ≤ 2 * (a + b + c + d + e + f + g) + 2 ∧ 2 * c + 2 ≤ 2 * (a + b + c + d + e + f + g) + 2 ∧
    2 * d + 2 ≤ 2 * (a + b + c + d + e + f + g) + 2 ∧ 2 * e + 2 ≤ 2 * (a + b + c + d + e + f + g) + 2 ∧
    2 * f + 2 ≤ 2 * (a + b + c + d + e + f + g) + 2 ∧ 2 * g + 2 ≤ 2 * (a + b + c + d + e + f + g) + 2 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem mEFL_ge (K S0 : Nat) : 2 * kgS 5 (K + 1) + 2 ≤ mEFL K S0 ∧ 2 * KLow (TK K) + 2 ≤ mEFL K S0 ∧
    2 * zrK (TK K + 3) + 2 ≤ mEFL K S0 ∧
    2 * kgT (XS 5 (K + 1)) (5 + 2 * (K + 1)) (cLand (5 + 2 * (K + 1)) + clT (5 + 2 * (K + 1 + 1))) + 2 ≤ mEFL K S0 ∧
    2 * (zK 7 * zK 7 + 2 * zK 7) + 2 ≤ mEFL K S0 ∧
    2 * (RCs (XS 5 (K + 1)) S0 (cLand (5 + 2 * (K + 1))) * RCs (XS 5 (K + 1)) S0 (cLand (5 + 2 * (K + 1))) +
      2 * RCs (XS 5 (K + 1)) S0 (cLand (5 + 2 * (K + 1)))) + 2 ≤ mEFL K S0 ∧
    2 * (RCs (XS 5 (K + 1)) S0 (8 * zXT (5 + 2 * K + 3) + 11) * RCs (XS 5 (K + 1)) S0 (8 * zXT (5 + 2 * K + 3) + 11) +
      2 * RCs (XS 5 (K + 1)) S0 (8 * zXT (5 + 2 * K + 3) + 11)) + 2 ≤ mEFL K S0 :=
  m7_ge _ _ _ _ _ _ _

theorem tk_le1 (K : Nat) : 2 * K + 4 + 2 ≤ MK (K + 1) := by simp only [MK]; omega

/-- The bound on the Landau line (top and bottom). -/
abbrev CtopL (N K S0 N0 : Nat) : R :=
  gmB N σc (TK K + 2) * R.ofQ (mq 2 * invSucc (TK K + 2 - 1)) + gmB N σc (TK K + 2) * TopB (5 + 2 * (K + 1)) S0 N0

/-- The bound on the two ends `2K + 6 ≤ |t| ≤ Y` of the right side. -/
abbrev CrL (N K : Nat) : R :=
  gmB N σc (TK K + 2) * R.ofQ (mq 2 * invSucc (TK K + 2 - 1)) +
    gmB N σc (TK K + 2) * (R.ofQ 2 * (R.ofQ (mq (2 * (0 + 1))) + R.ofQ (mq LamB7)))

/-- The bound on the `k`-th segment `[y_k, y_{k+1}]` of the left side. -/
abbrev ClL (N K S0 N0 a k : Nat) : R :=
  gmB N (invSucc (XS 5 (K + 1))) (4 + 2 * k) * R.ofQ (mq 2 * invSucc (4 + 2 * k - 1)) +
    gmB N (invSucc (XS 5 (K + 1))) (4 + 2 * k) * LEB S0 N0 a (5 + 2 * K + 3)

/-- The bound on the low box `|t| ≤ y₀`. -/
abbrev CLowL (N K : Nat) (f : Nat → Nat) : R :=
  R.ofQ (mq (lowHB (gmH (K + 1) f N).B (MK (K + 1)) (XS 5 (K + 1)) (TK K)))

theorem LEB_nonneg (S1 N0 a T : Nat) : R.Le (R.ofQ 0) (LEB S1 N0 a T) := by
  have q0 : ∀ n, R.Le (R.ofQ 0) (R.ofQ (mq n)) := fun n => R.ofQ_le (ofInt_nonneg _)
  have h2 : R.Le (R.ofQ 0) (R.ofQ 2) := R.ofQ_le (by unfold Q.Le; decide)
  have hZ : R.Le (R.ofQ 0) (ZnB a T) := R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg
    (ofInt_nonneg _) (ofInt_nonneg _)) (invSucc_nonneg _)) (ofInt_nonneg _))) (q0 _)
  unfold LEB
  exact R.add_nn (R.mul_nonneg h2 (q0 _)) (R.add_nn (R.add_nn (norm_nonneg _) (PsiB_nonneg _ _))
    (R.add_nn (R.add_nn (norm_nonneg _) (PsiB_nonneg _ _)) (R.mul_nonneg h2 hZ)))

theorem ClL_nonneg (N K S0 N0 a k : Nat) : R.Le (R.ofQ 0) (ClL N K S0 N0 a k) :=
  R.add_nn (R.mul_nonneg (gmB_nonneg _ _ _) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))))
    (R.mul_nonneg (gmB_nonneg _ _ _) (LEB_nonneg _ _ _ _))


/-! ## Numeric side facts (kept out of the big context) -/

theorem nW1 (K : Nat) : 1 ≤ WK (K + 1) := by simp only [WK]; omega
theorem nW2 (K : Nat) : 5 + 2 * (K + 1) + 1 ≤ WK (K + 1) := by simp only [WK]; omega
theorem nT5 (K : Nat) : 5 ≤ 5 + 2 * (K + 1) := by omega
theorem nTK2 (K : Nat) : 2 ≤ TK K + 2 := by omega
theorem nD4 (k : Nat) : 4 ≤ 4 + 2 * k := by omega
theorem nS2 {K S0 : Nat} (h : 5 + 2 * (K + 1) + 3 ≤ S0) : 2 ≤ S0 := by omega
theorem nX3 {a X : Nat} (h : 2 * a + 3 ≤ X) : 3 ≤ X := by omega
theorem qYW (K : Nat) : Q.Le (mq (5 + 2 * (K + 1)) + invSucc 3) (mq (WK (K + 1))) := by simp only [WK]; qfx
theorem qY0 (K : Nat) : Q.Le 0 (mq (5 + 2 * (K + 1)) + -invSucc 3) := by qfx
theorem qY4 (K : Nat) : Q.Le (mq (2 * 2)) (mq (5 + 2 * (K + 1)) + -invSucc 3) := by qfx
theorem qTS (K : Nat) : Q.Le (σc + (mq (5 + 2 * (K + 1)) + invSucc 3)) (mq (5 + 2 * (K + 1) + 2)) := by qfx
theorem qYK (K : Nat) : Q.Lt (mq (5 + 2 * K) + invSucc 3) (mq (5 + 2 * (K + 1)) + -invSucc 3) := by qfx
theorem qY8 (K : Nat) : Q.Le (mq (5 + 2 * (K + 1)) + invSucc 3) (mq (2 * K + 8)) := by qfx
theorem q05 : Q.Le (mq 0) (mq 5 + -invSucc 3) := by qfx
theorem q12 : Q.Le 1 (mq 2) := by qfx
theorem qhW (K : Nat) : Q.Le (mq (2 * K + 7) + invSucc 3) (mq (WK (K + 1))) := by simp only [WK]; qfx
theorem qhT (K : Nat) : Q.Le (mq (2 * K + 7) + invSucc 3) (mq (5 + 2 * K + 3)) := by qfx
theorem qhS {K S0 : Nat} (h : 5 + 2 * (K + 1) + 3 ≤ S0) : Q.Le (1 + (mq (2 * K + 7) + invSucc 3)) (mq S0) := by qfx
theorem qhT1 (K : Nat) : Q.Le (1 + (mq (2 * K + 7) + invSucc 3)) (mq (5 + 2 * K + 3 + 1)) := by qfx

/-! ## The assembly -/

set_option maxHeartbeats 2000000 in
/-- **The explicit formula for `ψ₁` on the contour topped by the Landau line.** With `T = 2K + 7`, the stack lines
`y_k ≈ 5 + 2k` and the Landau line `Y ≈ T` (`|G′/G| ≤ TopB` there), and `Σ_L` the model roots below `Y`:
`‖2πi ψ₁(X) − (2πi·X²/2 − (Σ_L − conj Σ_L))‖ ≤ Perron + 2·(residue reading) + 2·(thin box) + (pieces)`, every piece
a pointwise bound times a length. -/
theorem psi1_explicit_L (N K j : Nat) (hj : j ≤ 6) {S0 N0 a : Nat} (hS0 : 5 + 2 * (K + 1) + 3 ≤ S0)
    (hN0 : Z0 + 1 ≤ N0) (hX1 : 2 * a + 3 ≤ XS 5 (K + 1)) (hSN : S0 + 2 ≤ 2 ^ a - 1)
    (hNK : (4 * Kb1 (S0 + 2) + 1) ^ (1 + 1) ≤ 2 ^ a - 1 + 1) : ∃ f : Nat → Nat,
    (∀ k, k ≤ K + 1 + 1 → HLine (yS 5 f k) (clT (5 + 2 * k))) ∧
    ∃ iy, ∃ hiy : iy ≤ bpB (zK 7) (5 + 2 * (K + 1) + 6), HLine (YL K iy) (cLand (5 + 2 * (K + 1))) ∧ ∀ E : Nat,
    R.Le (norm (c2pi * ofR (psi1 N) + -(c2pi * ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)) +
        -((csumK (SZ 5 (K + 1) f (gm N (gmI (XS 5 (K + 1)))) E (MK (K + 1))) (K + 1 + 1) +
            -(c2pi * fSum (gm N (gmI (XS 5 (K + 1))))
              (thinRoots K f (yLd_lo K iy) (yLd_hi hiy) (cLand (5 + 2 * (K + 1))) E))) +
          -conj (csumK (SZ 5 (K + 1) f (gm N (gmI (XS 5 (K + 1)))) E (MK (K + 1))) (K + 1 + 1) +
            -(c2pi * fSum (gm N (gmI (XS 5 (K + 1))))
              (thinRoots K f (yLd_lo K iy) (yLd_hi hiy) (cLand (5 + 2 * (K + 1))) E)))))))
      (pB N (cj j) (TK K) * R.ofQ (SB j) +
        ((rsumK (fun k => epsZk (gmH (K + 1) f N).B E (XS 5 (K + 1)) (yS 5 f k) (yS 5 f (k + 1))) (K + 1 + 1) +
          rsumK (fun k => epsZk (gmH (K + 1) f N).B E (XS 5 (K + 1)) (yS 5 f k) (yS 5 f (k + 1))) (K + 1 + 1)) +
          (thinErr (gmH (K + 1) f N).B E (XS 5 (K + 1)) (YL K iy) (yS 5 f (K + 1 + 1)) +
            thinErr (gmH (K + 1) f N).B E (XS 5 (K + 1)) (YL K iy) (yS 5 f (K + 1 + 1)))) +
        (pieceB (CtopL N K S0 N0) (invSucc (XS 5 (K + 1))) σc +
          pieceB (CrL N K) (mq (TK K + 2)) (YL K iy) +
          pieceB (CrL N K) (mq (TK K + 2)) (YL K iy) +
          pieceB (CtopL N K S0 N0) (invSucc (XS 5 (K + 1))) σc +
          (rsumK (fun k => pieceB (ClL N K S0 N0 a k) (yLs f K (YL K iy) k) (yLs f K (YL K iy) (k + 1))) (K + 1) +
            pieceB (CLowL N K f) (-yLs f K (YL K iy) 0) (yLs f K (YL K iy) 0) +
            rsumK (fun k => pieceB (ClL N K S0 N0 a k) (yLs f K (YL K iy) k) (yLs f K (YL K iy) (k + 1))) (K + 1)) +
          pieceB (ehB N (TK K) j) σc (cj j) + pieceB (ehB N (TK K) j) σc (cj j))) := by
  obtain ⟨f, hL, hR⟩ := left_res_L N K
  have hW : 5 + 2 * (K + 1) + 3 ≤ WK (K + 1) := wk_ge (K + 1)
  have hX3 : 3 ≤ XS 5 (K + 1) := nX3 hX1
  obtain ⟨iy, hiy, hLY, hTop⟩ := top_line_full (T := 5 + 2 * (K + 1)) (X := XS 5 (K + 1)) (S0 := S0) (N := N0)
    (ofInt_nonneg (WK (K + 1))) (boxG_edom (XS 5 (K + 1)) (WK (K + 1)) 0) (nT5 K) hN0 hX3 hS0
    (fun v h1 h2 h3 => boxG_abs (nW1 K) (nW2 K) h1 h2 h3)
  refine ⟨f, hL, iy, hiy, hLY, fun E => ?_⟩
  have hY1 := yLd_lo K iy
  have hY2 := yLd_hi hiy
  obtain ⟨hm1, hm2, hmZ, hmY, hmR, hmT, hmLe⟩ := mEFL_ge K S0
  obtain ⟨ωo, hHo⟩ := left_ucs (K := K + 1) (f := f) (m := mEFL K S0) hW N
  have hYt := yL_lt_top hY1 hY2 f
  have hl : UCS (rleftL K hY1).In (HLf N (XS 5 (K + 1)) (WK (K + 1)) (mEFL K S0)) ωo :=
    UCS.mono (fun z hz => boxT_mono (X := XS 5 (K + 1)) (h := yL_pos hY1) (h' := yS5_top (K + 1) f)
      (Q.le_of_lt (q_neg_lt hYt)) (Q.le_of_lt hYt) hz) hHo
  have hMl := rleftL_bd hY1 hY2
  have lr := hR hW hm1 (tk_ge K) hm2 hLY hY1 hY2 hmY E hl
  -- the right rectangle
  have hc := sc_lt_cj hj
  have hy := neg_lt_mq (TK K + 1)
  have subR : ∀ z, (rrT (cj j) (mq (TK K + 2)) hc hy).In z → (zcR (TK K) j).In z := fun z hz =>
    ⟨⟨R.le_trans (R.ofQ_le (Q.le_of_lt (x1_lt_sc (TK K) j))) hz.1.1, hz.1.2⟩, hz.2⟩
  obtain ⟨ω0, h0⟩ := Fz_ucs N (TK K) j
  have hr : UCS (rrT (cj j) (mq (TK K + 2)) hc hy).In (Fz N (TK K) j) ω0 := UCS.mono subR h0
  have hMr : (rrT (cj j) (mq (TK K + 2)) hc hy).Bd (MK (K + 1)) :=
    ⟨mk_x2 (K + 1), cj_abs j (K + 1), absnegmq _ _ (tk_le1 K), absmq _ _ (tk_le1 K)⟩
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
  have hHe : ∀ {a b : Cx}, Eqv a b → Eqv (HLf N (XS 5 (K + 1)) (WK (K + 1)) (mEFL K S0) a)
      (HLf N (XS 5 (K + 1)) (WK (K + 1)) (mEFL K S0) b) :=
    fun h => add_respects (mul_respects (gm_respects N _ h) (kern_respects 1 0 _ h))
      (neg_respects (mul_respects (gm_respects N _ h) (mul_respects (GTD_resp _ _ h) (kern_respects 0 0 _ (GT_resp _ _ h)))))
  -- heights
  have hy2Y : Q.Lt (mq (TK K + 2)) (YL K iy) := Q.lt_of_lt_of_le (tk_lt K) hY1
  have hYW : Q.Le (YL K iy) (mq (WK (K + 1))) := Q.le_trans hY2 (qYW K)
  have hnYW : Q.Le (-mq (WK (K + 1))) (-YL K iy) := Q.neg_le_neg' hYW
  have hY0 : Q.Le 0 (YL K iy) := Q.le_trans (qY0 K) hY1
  have hW1 : 1 ≤ WK (K + 1) := nW1 K
  -- the top and the bottom: the Landau line
  have topb : ∀ t, R.Le (norm (HLf N (XS 5 (K + 1)) (WK (K + 1)) (mEFL K S0) (hp (YL K iy) (invSucc (XS 5 (K + 1))) σc t)))
      (CtopL N K S0 N0) := fun t => by
    have hre1 := R.clampQ_lo (invSucc (XS 5 (K + 1))) σc t
    have hre2 := R.clampQ_hi (Q.le_of_lt (qlt_X (XS 5 (K + 1)))) t
    exact top_pt (D := TK K + 2) (S := 5 + 2 * (K + 1) + 2) (z := (hp (YL K iy) (invSucc (XS 5 (K + 1))) σc t)) S0 (nS2 hS0) (nTK2 K) hLY (Q.le_trans (qY4 K) hY1)
      (Q.le_of_lt hy2Y)
      (boxG_of (v := (hp (YL K iy) (invSucc (XS 5 (K + 1))) σc t)) (a := YL K iy) (b := YL K iy) hW1 hre1 (R.le_trans hre2 (R.ofQ_le sc_le2))
        (Q.le_trans hnYW (Q.le_of_lt (yL_pos hY1))) hYW (R.le_refl _) (R.le_refl _))
      (R.eqv_refl _) hre1 hre2
      (norm_hp_le t hY0 (invSucc_nonneg _) (Q.le_of_lt (qlt_X _)) (Q.le_trans (Q.add_le_add (Q.le_refl σc) hY2) (qTS K)))
      (hTop (hp (YL K iy) (invSucc (XS 5 (K + 1))) σc t) (R.eqv_refl _) hre1 hre2) hmT
  have hCt : R.Le (R.ofQ 0) (CtopL N K S0 N0) := R.le_trans (norm_nonneg _) (topb (R.ofQ 0))
  have hTl := top_piece hl hMl hCt topb
  have hBl := bot_piece hl hMl hCt (bot_of_top hHe (fun t => hlf_symI (s := (hp (YL K iy) (invSucc (XS 5 (K + 1))) σc t)) hW1 (R.clampQ_lo _ _ t)
    (R.clampQ_hi (Q.le_of_lt (qlt_X (XS 5 (K + 1)))) t) (a := YL K iy) (b := YL K iy)
    (Q.le_trans hnYW (Q.le_of_lt (yL_pos hY1))) hYW (R.le_refl _) (R.le_refl _)) topb)
  -- the right side's ends
  have hbR : ∀ t, R.Le (norm (HLf N (XS 5 (K + 1)) (WK (K + 1)) (mEFL K S0) (vp σc (mq (TK K + 2)) (YL K iy) t)))
      (CrL N K) := fun t => by
    have him1 := R.clampQ_lo (mq (TK K + 2)) (YL K iy) t
    have him2 := R.clampQ_hi (Q.le_of_lt hy2Y) t
    have hi0 : R.Le (R.ofQ 0) (R.clampQ (mq (TK K + 2)) (YL K iy) t) := R.le_trans (R.ofQ_le (ofInt_nonneg _)) him1
    exact right_pt (D := TK K + 2) (z := (vp σc (mq (TK K + 2)) (YL K iy) t)) (nTK2 K)
      (boxG_of (v := (vp σc (mq (TK K + 2)) (YL K iy) t)) hW1 (R.ofQ_le (Q.le_of_lt (qlt_X _))) (R.ofQ_le sc_le2) (qnegW _ _) hYW him1 him2) (R.eqv_refl _)
      (R.le_trans him1 (R.le_of_eqv (R.eqv_symm (R.abs_of_nonneg hi0)))) hmR
  have hCr : R.Le (R.ofQ 0) (CrL N K) := R.le_trans (norm_nonneg _) (hbR (R.ofQ 0))
  have hFcR : ∀ s, (boxT (XS 5 (K + 1)) (mq (TK K + 2)) (YL K iy) hy2Y).In s →
      Eqv (HLf N (XS 5 (K + 1)) (WK (K + 1)) (mEFL K S0) (conj s))
        (conj (HLf N (XS 5 (K + 1)) (WK (K + 1)) (mEFL K S0) s)) := fun s hs =>
    hlf_symI (s := s) hW1 hs.1.1 hs.1.2 (qnegW _ _) hYW hs.2.1 hs.2.2
  have hYa : Q.Le (-YL K iy) (mq (TK K + 2)) := Q.le_trans (Q.le_of_lt (q_neg_lt hy2Y)) (Q.le_of_lt hy)
  have hRhi := right_hi_bd hHe (Q.le_refl _) hy2Y hy2Y hYa hl hMl (absmq _ _ (tk_le1 K)) hFcR hCr hbR
  have hRlo := right_lo_bd hHe (Q.le_refl _) hy2Y hy2Y hYa hl hMl (absmq _ _ (tk_le1 K)) hFcR hCr hbR
  -- the left side
  have hYK : Q.Lt (yS 5 f K) (YL K iy) := Q.lt_of_le_of_lt (yS_hi 5 f K) (Q.lt_of_lt_of_le (qYK K) hY1)
  have hY8 : Q.Le (YL K iy) (mq (2 * K + 8)) := Q.le_trans hY2 (qY8 K)
  have hyL := yLs_lt (f := f) hYK hY8
  have h0L : Q.Lt (-yLs f K (YL K iy) 0) (yLs f K (YL K iy) 0) := by
    rw [yLs_le (Nat.zero_le K)]; exact qneg_lt_self (yS5_lo f)
  have hyM : ∀ k, k ≤ K + 1 → Q.Le (Q.abs (yLs f K (YL K iy) k)) (mq (MK (K + 1))) := fun k hk => by
    rcases Nat.lt_or_ge k (K + 1) with h | h
    · rw [yLs_le (Nat.le_of_lt_succ h)]; exact yS_abs (K + 1) f (Nat.le_succ_of_le hk)
    · rw [Nat.le_antisymm hk h, yLs_top]; exact yL_abs hY1 hY2
  have hlo0 : Q.Le (-mq (WK (K + 1))) (yLs f K (YL K iy) 0) := by
    rw [yLs_le (Nat.zero_le K)]; exact Q.le_trans (qnegW _ 0) (Q.le_trans q05 (yS5_lo f))
  have hhiT : Q.Le (yLs f K (YL K iy) (K + 1)) (mq (WK (K + 1))) := by rw [yLs_top]; exact hYW
  have hFc : ∀ s, (rtall (qlt_X (XS 5 (K + 1))) hyL K).In s →
      Eqv (HLf N (XS 5 (K + 1)) (WK (K + 1)) (mEFL K S0) (conj s))
        (conj (HLf N (XS 5 (K + 1)) (WK (K + 1)) (mEFL K S0) s)) := fun s hs =>
    hlf_symI (s := s) hW1 hs.1.1 hs.1.2 hlo0 hhiT hs.2.1 hs.2.2
  have hX2 : 4 * zXT (5 + 2 * K + 3) + 3 ≤ XS 5 (K + 1) :=
    le_natSumK (fun k => 4 * zXT (5 + 2 * k + 3) + 3) (K + 1) (Nat.le_succ K)
  have hb : ∀ k, k ≤ K → ∀ t, R.Le (norm (HLf N (XS 5 (K + 1)) (WK (K + 1)) (mEFL K S0)
      (vp (invSucc (XS 5 (K + 1))) (yLs f K (YL K iy) k) (yLs f K (YL K iy) (k + 1)) t))) (ClL N K S0 N0 a k) :=
    fun k hk t => by
      obtain ⟨hlo, hhi⟩ := yLs_seg f hY2 hk
      have hab := Q.le_of_lt (hyL k)
      have him1 := R.clampQ_lo (yLs f K (YL K iy) k) (yLs f K (YL K iy) (k + 1)) t
      have him2 := R.clampQ_hi hab t
      exact left_pt (D := 4 + 2 * k) (T := 5 + 2 * K + 3) (z := (vp (invSucc (XS 5 (K + 1))) (yLs f K (YL K iy) k) (yLs f K (YL K iy) (k + 1)) t)) S0 (nS2 hS0) (nD4 k) hN0 hX1 hX2 hSN hNK
        (boxG_of (v := (vp (invSucc (XS 5 (K + 1))) (yLs f K (YL K iy) k) (yLs f K (YL K iy) (k + 1)) t)) hW1 (R.ofQ_le (Q.le_refl _)) (R.ofQ_le (Q.le_trans (invSucc_le_one _) q12))
          (Q.le_trans (qnegW _ _) hlo) (Q.le_trans hhi (qhW K)) him1 him2)
        (R.eqv_refl _) (R.le_trans (R.ofQ_le hlo) him1) (R.le_trans him2 (R.ofQ_le (Q.le_trans hhi (qhT K))))
        (norm_vp_le t (invSucc_nonneg _) (invSucc_le_one _) (Q.le_trans (ofInt_nonneg _) hlo) hab
          (Q.le_trans (Q.add_le_add (Q.le_refl 1) hhi) (qhS hS0)))
        (norm_vp_le t (invSucc_nonneg _) (invSucc_le_one _) (Q.le_trans (ofInt_nonneg _) hlo) hab
          (Q.le_trans (Q.add_le_add (Q.le_refl 1) hhi) (qhT1 K))) hmLe
  have hy00 : Q.Lt (-yS 5 f 0) (yS 5 f 0) := qneg_lt_self (yS5_lo f)
  have hYK2 : Q.Lt (yS 5 f 0) (yS 5 f (K + 1 + 1)) := rtall_lt (yS_lt 5 f) (K + 1)
  have hWy : Q.Le (yS 5 f 0) (mq (WK (K + 1)) + -invSucc 1) :=
    Q.le_trans (Q.le_of_lt hYK2) (Q.le_trans (yS_hi 5 f (K + 1 + 1)) (top_le_W hW))
  have hlow0 : ∀ t, R.Le (norm (HLf N (XS 5 (K + 1)) (WK (K + 1)) (mEFL K S0)
      (vp (invSucc (XS 5 (K + 1))) (-yS 5 f 0) (yS 5 f 0) t))) (CLowL N K f) := fun t =>
    low_hlf_bd (X := XS 5 (K + 1)) (TL := TK K) (hy := hy00) (yS5_le6 f) (tk_ge K) hW1 (negW_le hWy) hWy hm2
      (boxT_bd (mk_x1 _ (K + 1)) (mk_x2 (K + 1)) (qabs_neg_le (yS_abs (K + 1) f (Nat.zero_le _)))
        (yS_abs (K + 1) f (Nat.zero_le _)))
      (fun z hz => (gmH (K + 1) f N).bF z (sub_big z (boxT_mono (X := XS 5 (K + 1)) (h := hy00)
        (h' := yS5_top (K + 1) f) (Q.le_of_lt (q_neg_lt hYK2)) (Q.le_of_lt hYK2) hz))) (in_leftT t)
  have hlow : ∀ t, R.Le (norm (HLf N (XS 5 (K + 1)) (WK (K + 1)) (mEFL K S0)
      (vp (invSucc (XS 5 (K + 1))) (-yLs f K (YL K iy) 0) (yLs f K (YL K iy) 0) t))) (CLowL N K f) := fun t => by
    rw [yLs_le (Nat.zero_le K)]; exact hlow0 t
  have hLl := left_side_Y hHe hyL h0L (yLs_top f K (YL K iy)) hl hMl hyM hFc (ClL N K S0 N0 a)
    (fun k => ClL_nonneg N K S0 N0 a k) hb (R.ofQ_le (ofInt_nonneg _)) hlow
  -- join the two contours
  have jg := join_gen2 hHe (q_neg_lt hy2Y) hy2Y hl hr hMl hMr
    (fun z hzr hzl hre => fz_agreeB (N := N) (j := j) hmZ (subR z hzr)
      (boxG_of (v := z) hW1 hzl.1.1 (R.le_trans hzl.1.2 (R.ofQ_le sc_le2)) hnYW hYW hzl.2.1 hzl.2.2) hre) hzero
    (ehB_nonneg N (TK K) j) hbr hBl hRlo hRhi hTl hLl
  -- Perron on the right side
  have hI := uci_congr (vp_uci hr (Q.le_of_lt hc) (Q.le_refl _) (pM (TK K) (TK K))) (fun t => Fz_line N (TK K) j t)
  have p := psi1_perron N j (TK K) (PhiL (TK K) j) (PhiL_Lam (TK K) j) hI
  have eR := intI_congr (vp_uci hr (Q.le_of_lt hc) (Q.le_refl _) (MK (K + 1))) hI hMr.y1 hMr.y2 (pI_ha (TK K))
    (pI_hb (TK K)) (fun t => Fz_line N (TK K) j t)
  exact fin3 p eR jg lr

end Cx

end TDLean.Constructive
