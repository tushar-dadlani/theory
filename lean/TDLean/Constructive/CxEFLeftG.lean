/-
  TDLean.Constructive.CxEFLeftG -- **W320: explicit formula EF7d-e, the left rectangle with the test function**.

  With `F = g(s) = X·X^s/(s(s+1))` (`Cx.gm`, holomorphic on a margin rectangle `Cx.rbigS`, `g(s̄) = conj g(s)`) the
  integrand of the explicit formula on the left rectangle is `g(s)·(1/(s−1) − G′/G(s))` (`Cx.HLf`, `1/(s−1)` as the
  clamped kernel at `1`). Its contour integral is the residue `2πi·X²/2` at `s = 1` (`Cx.rect_cif`) minus the
  residue sums of `Cx.left_stack`:
  * `Cx.left_res`: `‖∮_{[x₁, 9/8]×[−Y, Y]} g·(1/(s−1) − G′/G) − (2πi·X²/2 − (Σ − conj Σ))‖ ≤ 2·(stack error)`,
    `Σ = 2πi Σ_{model roots ρ̃ above y₀} g(ρ̃)`;
  * `Cx.left_ucs`: the integrand is uniformly continuous on the left rectangle.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFLeft
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The margin rectangle -/

theorem xb_lt (X : Nat) : Q.Lt (invSucc (2 * X + 1)) (σc + invSucc 1) := by qfx

theorem wid_lt {Y : Q} (h : Q.Lt (-Y) Y) : Q.Lt (-(Y + invSucc 1)) (Y + invSucc 1) :=
  Q.lt_of_le_of_lt (Q.le_of_eqv (negadd_eqv Y)) (Q.add_lt_add_of_lt_of_le h (by decide))
where
  negadd_eqv (Y : Q) : Q.Eqv (-(Y + invSucc 1)) (-Y + -invSucc 1) := by
    unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

/-- **The margin rectangle** `[1/(2X+2), 9/8 + 1/2] × [−(Y+1/2), Y+1/2]`. -/
def rbigS (X : Nat) (Y : Q) (hY : Q.Lt (-Y) Y) : Rct :=
  ⟨invSucc (2 * X + 1), σc + invSucc 1, -(Y + invSucc 1), Y + invSucc 1, xb_lt X, wid_lt hY⟩

/-- The margin of the left rectangle lies in the margin rectangle. -/
theorem fat_in_rbigS {X : Nat} {Y μ : Q} {h : Q.Lt (-Y) Y} (hμ : Q.Le μ (invSucc (2 * X + 1))) {s : Cx}
    (hs : Fat (boxT X (-Y) Y h) μ s) : (rbigS X Y h).In s := by
  have hμ1 : Q.Le μ (invSucc 1) := Q.le_trans hμ (invSucc_anti (by omega))
  obtain ⟨re1, re2⟩ := fatT_re hμ hs
  refine ⟨⟨re1, re2⟩, R.le_trans (R.ofQ_le ?_) hs.2.1, R.le_trans hs.2.2 (R.ofQ_le (Q.add_le_add (Q.le_refl _) hμ1))⟩
  exact Q.le_trans (Q.le_of_eqv (wid_lt.negadd_eqv Y)) (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' hμ1))

/-- The bound for the corners with `K + 1` stacked boxes. -/
abbrev MK (K : Nat) : Nat := 5 + 2 * K + 4

theorem mk_y {k K : Nat} (hk : k ≤ K + 1) : Q.Le (mq (5 + 2 * k) + invSucc 3) (mq (MK K)) := by qfx

theorem mk_y0 (k : Nat) : Q.Le 0 (mq (5 + 2 * k) + -invSucc 3) := by qfx

theorem mk_yh {k K : Nat} (hk : k ≤ K + 1) : Q.Le (mq (5 + 2 * k) + invSucc 3 + invSucc 1) (mq (MK K)) := by qfx

theorem mk_x1 (X K : Nat) : Q.Le (Q.abs (invSucc X)) (mq (MK K)) :=
  pabsQ_le (invSucc_nonneg X) (Q.le_trans (invSucc_le_one X) (by qfx))

theorem mk_x1' (X K : Nat) : Q.Le (Q.abs (invSucc (2 * X + 1))) (mq (MK K)) := mk_x1 _ K

theorem mk_x2 (K : Nat) : Q.Le (Q.abs σc) (mq (MK K)) := pabsQ_le (by qfx) (by qfx)

theorem mk_x2' (K : Nat) : Q.Le (Q.abs (σc + invSucc 1)) (mq (MK K)) := pabsQ_le (by qfx) (by qfx)

theorem mk_one (K : Nat) : 1 ≤ MK K := by simp only [MK]; omega

section
variable (K : Nat) (f : Nat → Nat)

theorem yS_abs {k : Nat} (hk : k ≤ K + 1) : Q.Le (Q.abs (yS 5 f k)) (mq (MK K)) :=
  pabsQ_le (Q.le_trans (mk_y0 k) (yS_lo 5 f k)) (Q.le_trans (yS_hi 5 f k) (mk_y hk))

theorem yS_absh : Q.Le (Q.abs (yS 5 f (K + 1) + invSucc 1)) (mq (MK K)) :=
  pabsQ_le (Q.le_trans (Q.le_trans (mk_y0 (K + 1)) (yS_lo 5 f (K + 1)))
    (Q.le_add_of_nonneg_right (invSucc_nonneg 1)))
    (Q.le_trans (Q.add_le_add (yS_hi 5 f (K + 1)) (Q.le_refl _)) (mk_yh (Nat.le_refl _)))

theorem rleft_bd : (rleft K f).Bd (MK K) :=
  ⟨mk_x1 _ K, mk_x2 K, qabs_neg_le (yS_abs K f (Nat.le_refl _)), yS_abs K f (Nat.le_refl _)⟩

theorem rbig_bd : (rbigS (XS 5 K) (yS 5 f (K + 1)) (yS5_top K f)).Bd (MK K) :=
  ⟨mk_x1' _ K, mk_x2' K, qabs_neg_le (yS_absh K f), yS_absh K f⟩

/-- The test function index: `g` with its kernels exact on the margin rectangle. -/
abbrev gmI (X : Nat) : Nat := 2 * (2 * X + 1) + 2

/-- **`g` as `HoloR` data** on the margin rectangle. -/
def gmH (N : Nat) : HoloR (rbigS (XS 5 K) (yS 5 f (K + 1)) (yS5_top K f)) (gm N (gmI (XS 5 K)))
    (gmD N (gmI (XS 5 K))) :=
  gm_holoR (X := 2 * XS 5 K + 1) (Q.le_refl _) (rbig_bd K f) N

end

/-- **The explicit-formula integrand on the left rectangle**: `g(s)·(1/(s−1) − G′/G(s))`. -/
abbrev HLf (N X W m : Nat) (s : Cx) : Cx := gm N (gmI X) s * kern 1 0 (8 + 1) s + -HZt X W m (gm N (gmI X)) s

theorem lres_alg (C Z D : Cx) : Eqv ((C + -Z) + -(C + -D)) (-(Z + -D)) :=
  ⟨RE.eqv [C.re, Z.re, D.re] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2)))))
      (e2 := .neg (.add (.var 1) (.neg (.var 2)))) fun v => by qrpr,
    RE.eqv [C.im, Z.im, D.im] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2)))))
      (e2 := .neg (.add (.var 1) (.neg (.var 2)))) fun v => by qrpr⟩

theorem one_lt_x1 {X : Nat} (hX : 1 ≤ X) : Q.Lt (invSucc X) (1 + -invSucc 8) := by
  have h := invSucc_anti hX
  exact Q.lt_of_le_of_lt h (by decide)

theorem one_lt_x2 : Q.Lt (1 + invSucc 8) σc := by decide

theorem negY_lt {Y : Q} (h : Q.Le (mq 5 + -invSucc 3) Y) : Q.Lt (-Y) (0 + -invSucc 8) :=
  Q.lt_of_le_of_lt (Q.neg_le_neg' h) (by decide)

theorem posY_lt {Y : Q} (h : Q.Le (mq 5 + -invSucc 3) Y) : Q.Lt (0 + invSucc 8) Y :=
  Q.lt_of_lt_of_le (by decide) h

section
variable {X : Nat} {Y c : Q} {h : Q.Lt (-Y) Y}
theorem bT_x1 (hc : Q.Lt (invSucc X) c) : Q.Lt (boxT X (-Y) Y h).x1 c := hc
theorem bT_x2 (hc : Q.Lt c σc) : Q.Lt c (boxT X (-Y) Y h).x2 := hc
theorem bT_y1 (hc : Q.Lt (-Y) c) : Q.Lt (boxT X (-Y) Y h).y1 c := hc
theorem bT_y2 (hc : Q.Lt c Y) : Q.Lt c (boxT X (-Y) Y h).y2 := hc
end

theorem gm_oneI (N X : Nat) : Eqv (gm N (gmI X) (ctr 1 0)) (ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1))) :=
  gm_one N (E' := 2 * (2 * X + 1) + 1) (by omega)

theorem x1_le1 (K : Nat) : 1 ≤ XS 5 K :=
  one_le_natSumK (fun k => 4 * zXT (5 + 2 * k + 3) + 3) (fun k => Nat.le_add_left 1 _) K

section
variable {K : Nat} {f : Nat → Nat} {W m : Nat} (hW : 5 + 2 * K + 3 ≤ W)
include hW

theorem inB_left : ∀ z, (rleft K f).In z → Box (x0G (XS 5 K) W) (mq 0) (mq W) z := fun z hz =>
  fatB0 (one_le_W hW) (μ := 0) (invSucc_nonneg _) (negW_le (Q.le_trans (yS_hi 5 f (K + 1)) (top_le_W hW)))
    (Q.le_trans (yS_hi 5 f (K + 1)) (top_le_W hW)) (fat_of_near hz (self_near (Q.le_refl 0)))

/-- `G`, `G′` on the left rectangle, as `HoloR` data. -/
theorem holoGT_left : Nonempty (HoloR (rleft K f) (GT (ofInt_nonneg W) (boxG_edom (XS 5 K) W 0))
    (GTD (ofInt_nonneg W) (boxG_edom (XS 5 K) W 0))) :=
  holoGT_r (ofInt_nonneg W) (boxG_edom (XS 5 K) W 0) (inB_left hW) (rleft_bd K f) (m := 2 * mT (XS 5 K) + 1)
    (fun z hz s hs => boxG_edom (XS 5 K) W 0 s (fatB0 (one_le_W hW) (mu_q (XS 5 K))
      (negW_le (Q.le_trans (yS_hi 5 f (K + 1)) (top_le_W hW))) (Q.le_trans (yS_hi 5 f (K + 1)) (top_le_W hW))
      (fat_of_near hz (R.le_trans hs (R.ofQ_le (mar_q (mT (XS 5 K))))))))

omit hW in
theorem sub_big : ∀ z, (rleft K f).In z → (rbigS (XS 5 K) (yS 5 f (K + 1)) (yS5_top K f)).In z := fun z hz =>
  fat_in_rbigS (μ := 0) (invSucc_nonneg _) (fat_of_near hz (self_near (Q.le_refl 0)))

/-- **The integrand is uniformly continuous** on the left rectangle. -/
theorem left_ucs (N : Nat) : ∃ ω, UCS (rleft K f).In (HLf N (XS 5 K) W m) ω := by
  obtain ⟨HG⟩ := holoGT_left (f := f) hW
  have H := gmH K f N
  obtain ⟨ω1, h1⟩ := ucs_FwF H (sub_big) HG m
  have hbox : ∀ z, (rleft K f).In z → PBox 1 0 (MK K + 1) z := fun z hz =>
    in_pboxP (rleft_bd K f) hz q_abs1 q_abs0
  have hK := ucs_mul (UCS.mono (sub_big) H.uF) ((kern_ucs 1 0 (8 + 1) (MK K + 1)).mono hbox)
    (fun z hz => H.bF z (sub_big z hz)) (fun z hz => kern_bd_box (hbox z hz))
  exact ⟨_, ucs_add hK (ucs_neg h1)⟩

end

set_option maxHeartbeats 4000000 in
/-- **The residue formula of the explicit formula on the left rectangle.** -/
theorem left_res (N K : Nat) : ∃ f : Nat → Nat,
    (∀ k, k ≤ K + 1 → HLine (yS 5 f k) (clT (5 + 2 * k))) ∧
    ∀ {W m : Nat} (hW : 5 + 2 * K + 3 ≤ W) (hm : 2 * kgS 5 K + 2 ≤ m) {TL : Nat} (hTL : 4 ≤ TL)
      (hmL : 2 * KLow TL + 2 ≤ m) (E : Nat) {ω : Nat → Nat} (hH : UCS (rleft K f).In (HLf N (XS 5 K) W m) ω),
      R.Le (norm (rint (HLf N (XS 5 K) W m) (rleft K f) hH (rleft_bd K f) +
          -(c2pi * ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)) +
            -(csumK (SZ 5 K f (gm N (gmI (XS 5 K))) E (MK K)) (K + 1) +
              -conj (csumK (SZ 5 K f (gm N (gmI (XS 5 K))) E (MK K)) (K + 1))))))
        (rsumK (fun k => epsZk (gmH K f N).B E (XS 5 K) (yS 5 f k) (yS 5 f (k + 1))) (K + 1) +
          rsumK (fun k => epsZk (gmH K f N).B E (XS 5 K) (yS 5 f k) (yS 5 f (k + 1))) (K + 1)) := by
  obtain ⟨f, hL, hZ⟩ := left_stack K
  refine ⟨f, hL, fun {W m} hW hm {TL} hTL hmL E ω hH => ?_⟩
  obtain ⟨HG⟩ := holoGT_left (f := f) hW
  obtain ⟨ωZ, hHZ⟩ := ucs_FwF (gmH K f N) (sub_big) HG m
  -- the stack, for `F = g`
  have hS := hZ hW hm hTL hmL (gmH K f N) (fun s => gm_conj N _ s) (M := MK K) (mk_one K)
    (fun s hs => fat_in_rbigS (mu_q (XS 5 K)) hs) (mk_x1 _ K) (mk_x2 K) (fun k hk => yS_abs K f hk) E hHZ
  -- the residue at `1`
  have hbox : ∀ z, (rleft K f).In z → PBox 1 0 (MK K + 1) z := fun z hz =>
    in_pboxP (rleft_bd K f) hz q_abs1 q_abs0
  have hK := ucs_mul (UCS.mono (sub_big) (gmH K f N).uF) ((kern_ucs 1 0 (8 + 1) (MK K + 1)).mono hbox)
    (fun z hz => (gmH K f N).bF z (sub_big z hz)) (fun z hz => kern_bd_box (hbox z hz))
  have hy0 := yS5_lo f
  have hYlo : Q.Le (mq 5 + -invSucc 3) (yS 5 f (K + 1)) :=
    Q.le_trans hy0 (Q.le_of_lt (rtall_lt (yS_lt 5 f) K))
  have cR := rect_cif (gmH K f N).eF (gmH K f N).uF (gmH K f N).der (gmH K f N).bF (gmH K f N).bF' (mk_one K)
    q_abs1 q_abs0 (rleft K f) (sub_big) (rleft_bd K f) hbox (E0 := 8)
    (bT_x1 (X := XS 5 K) (h := yS5_top K f) (one_lt_x1 (x1_le1 K))) (bT_x2 (X := XS 5 K) (h := yS5_top K f) one_lt_x2)
    (bT_y1 (X := XS 5 K) (h := yS5_top K f) (negY_lt hYlo)) (bT_y2 (X := XS 5 K) (h := yS5_top K f) (posY_lt hYlo)) hK
  have g1 := gm_oneI N (XS 5 K)
  -- split the integrand
  have hN := ucs_neg hHZ
  have eA := rint_add hK hN hH (rleft_bd K f)
  have eN := rint_neg hHZ hN (rleft_bd K f)
  have e1 : Eqv (rint (HLf N (XS 5 K) W m) (rleft K f) hH (rleft_bd K f))
      (c2pi * ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)) +
        -rint (HZt (XS 5 K) W m (gm N (gmI (XS 5 K)))) (rleft K f) hHZ (rleft_bd K f)) :=
    eqv_trans eA (add_respects (eqv_trans cR (mul_respects (eqv_refl _) g1)) eN)
  have e2 := lres_alg (c2pi * ofR (R.ofQ (mq (N + 1) * mq (N + 1) * invSucc 1)))
    (rint (HZt (XS 5 K) W m (gm N (gmI (XS 5 K)))) (rleft K f) hHZ (rleft_bd K f))
    (csumK (SZ 5 K f (gm N (gmI (XS 5 K))) E (MK K)) (K + 1) +
      -conj (csumK (SZ 5 K f (gm N (gmI (XS 5 K))) E (MK K)) (K + 1)))
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eqv_trans (add_respects e1 (eqv_refl _)) e2)) (norm_neg _)) hS

end Cx

end TDLean.Constructive
