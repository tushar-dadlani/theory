/-
  TDLean.Constructive.CxEFLeft -- **W319: explicit formula EF7d-d, the left rectangle `[x₁, 9/8] × [−Y, Y]`**.

  One integrand `F·G′/G` on the whole left rectangle, with `η` clamped to one square centred on the real axis
  (`Cx.HZt`), so that it is symmetric under conjugation. The rectangle is cut at `±y₀` (the lowest chosen line):
  * above `y₀`: the stacked residue formula (`Cx.zeta_stack`, model roots of ζ read in each box);
  * between `−y₀` and `y₀`: `∮ = 0`, since the integrand agrees with the certified low-box integrand
    (`Cx.low_cauchy`, `|ξ| ≥ 1/10` up to height 6);
  * below `−y₀`: `∮ = −conj(∮ above)` (`Cx.rint_conj`), when `F(s̄) = conj F(s)`.

  * `Cx.left_stack`: `∮_{[x₁, 9/8]×[−Y,Y]} F·G′/G = Σ − conj Σ` up to twice the stack error, `Σ` the residue sum
    over the model roots above `y₀`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFGm

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The reflected point lies in the reflected rectangle. -/
theorem in_rconj {r : Rct} {s : Cx} (h : r.In s) : (rconj r).In (conj s) :=
  ⟨h.1, R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_neg_eqv _))) (R.neg_le_neg h.2.2),
    R.le_trans (R.neg_le_neg h.2.1) (R.le_of_eqv (ofQ_neg_eqv _))⟩

theorem qneg_lt_self {y : Q} (h : Q.Le (mq 5 + -invSucc 3) y) : Q.Lt (-y) y :=
  Q.lt_of_le_of_lt (Q.neg_le_neg' h) (Q.lt_of_lt_of_le (by unfold Q.Lt mq ofInt invSucc; decide) h)

theorem lft_alg (U S : Cx) :
    Eqv (-conj U + (ofR (R.ofQ 0) + U) + -(S + -conj S)) ((U + -S) + -conj (U + -S)) :=
  ⟨RE.eqv [U.re, S.re]
      (e1 := .add (.add (.neg (.var 0)) (.add (.const 0) (.var 0))) (.neg (.add (.var 1) (.neg (.var 1)))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qrpr,
    RE.eqv [U.im, S.im]
      (e1 := .add (.add (.neg (.neg (.var 0))) (.add (.const 0) (.var 0)))
        (.neg (.add (.var 1) (.neg (.neg (.var 1))))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.neg (.add (.var 0) (.neg (.var 1)))))) fun v => by qrpr⟩

theorem qabs_neg_le {q : Q} {M : Nat} (h : Q.Le (Q.abs q) (mq M)) : Q.Le (Q.abs (-q)) (mq M) :=
  TDLean.Constructive.abs_neg_le h

theorem negW_le {y : Q} {W : Nat} (h : Q.Le y (mq W + -invSucc 1)) : Q.Le (-mq W + invSucc 1) (-y) :=
  Q.le_trans (by qfx) (Q.neg_le_neg' h)

theorem boxT_mono {X : Nat} {a b a' b' : Q} {h : Q.Lt a b} {h' : Q.Lt a' b'} (ha : Q.Le a' a) (hb : Q.Le b b')
    {z : Cx} (hz : (boxT X a b h).In z) : (boxT X a' b' h').In z :=
  ⟨hz.1, R.le_trans (R.ofQ_le ha) hz.2.1, R.le_trans hz.2.2 (R.ofQ_le hb)⟩

theorem fatT_mono {X : Nat} {a b a' b' μ : Q} {h : Q.Lt a b} {h' : Q.Lt a' b'} (ha : Q.Le a' a) (hb : Q.Le b b')
    {z : Cx} (hz : Fat (boxT X a b h) μ z) : Fat (boxT X a' b' h') μ z :=
  ⟨hz.1, R.le_trans (R.ofQ_le (Q.add_le_add ha (Q.le_refl _))) hz.2.1,
    R.le_trans hz.2.2 (R.ofQ_le (Q.add_le_add hb (Q.le_refl _)))⟩

theorem boxT_bd {X M : Nat} {a b : Q} {h : Q.Lt a b} (h1 : Q.Le (Q.abs (invSucc X)) (mq M))
    (h2 : Q.Le (Q.abs σc) (mq M)) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) : (boxT X a b h).Bd M :=
  ⟨h1, h2, ha, hb⟩

theorem in_rconj_T {X : Nat} {a b : Q} {h : Q.Lt a b} {s : Cx} (hs : (boxT X a b h).In s) :
    (boxT X (-b) (-a) (q_neg_lt h)).In (conj s) := in_rconj hs

section
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {X : Nat}
include hFe

theorem rint_vsplit_T {a b y : Q} {h : Q.Lt a b} (h1 : Q.Lt a y) (h2 : Q.Lt y b) {ω : Nat → Nat}
    (hF : UCS (boxT X a b h).In F ω) {M : Nat} (hM : (boxT X a b h).Bd M) (hyM : Q.Le (Q.abs y) (mq M))
    (hF1 : UCS (boxT X a y h1).In F ω) (hF2 : UCS (boxT X y b h2).In F ω) :
    Eqv (rint F (boxT X a b h) hF hM)
      (rint F (boxT X a y h1) hF1 ⟨hM.x1, hM.x2, hM.y1, hyM⟩ + rint F (boxT X y b h2) hF2 ⟨hM.x1, hM.x2, hyM, hM.y2⟩) :=
  rint_vsplit hFe (boxT X a b h) h1 h2 hF hM hyM

theorem rint_conj_T {a b : Q} {h : Q.Lt a b} (hFc : ∀ s, (boxT X a b h).In s → Eqv (F (conj s)) (conj (F s)))
    {ω ω' : Nat → Nat} (hF : UCS (boxT X a b h).In F ω) (hF' : UCS (boxT X (-b) (-a) (q_neg_lt h)).In F ω')
    {M : Nat} (hM : (boxT X a b h).Bd M) (hM' : (boxT X (-b) (-a) (q_neg_lt h)).Bd M) :
    Eqv (rint F (boxT X (-b) (-a) (q_neg_lt h)) hF' hM') (-conj (rint F (boxT X a b h) hF hM)) :=
  rint_conj hFe (boxT X a b h) hFc hF hF' hM hM'

end

theorem rtall_T {F : Cx → Cx} {X : Nat} {y : Nat → Q} (hy : ∀ k, Q.Lt (y k) (y (k + 1))) (N : Nat) {ω : Nat → Nat}
    (hF : UCS (boxT X (y 0) (y (N + 1)) (rtall_lt hy N)).In F ω) {M : Nat}
    (hM : (boxT X (y 0) (y (N + 1)) (rtall_lt hy N)).Bd M) {S : Cx} {ε : R}
    (h : R.Le (norm (rint F (rtall (qlt_X X) hy N) hF hM + -S)) ε) :
    R.Le (norm (rint F (boxT X (y 0) (y (N + 1)) (rtall_lt hy N)) hF hM + -S)) ε := h

theorem one_le_W {N W : Nat} (h : 5 + 2 * N + 3 ≤ W) : 1 ≤ W := by omega

theorem top_le_W {N W : Nat} (h : 5 + 2 * N + 3 ≤ W) :
    Q.Le (mq (5 + 2 * (N + 1)) + invSucc 3) (mq W + -invSucc 1) := by qfx

theorem yS5_lo (f : Nat → Nat) : Q.Le (mq 5 + -invSucc 3) (yS 5 f 0) := yS_lo 5 f 0

theorem yS5_le6 (f : Nat → Nat) : Q.Le (yS 5 f 0) (mq 6) := Q.le_trans (yS_hi 5 f 0) (by qfx)

theorem yS5_top (N : Nat) (f : Nat → Nat) : Q.Lt (-yS 5 f (N + 1)) (yS 5 f (N + 1)) :=
  Q.lt_trans (q_neg_lt (rtall_lt (yS_lt 5 f) N)) (Q.lt_trans (qneg_lt_self (yS5_lo f)) (rtall_lt (yS_lt 5 f) N))

/-- **The left rectangle** `[1/(X+1), 9/8] × [−Y, Y]`, `Y` the top chosen line. -/
abbrev rleft (N : Nat) (f : Nat → Nat) : Rct := boxT (XS 5 N) (-yS 5 f (N + 1)) (yS 5 f (N + 1)) (yS5_top N f)

set_option maxHeartbeats 4000000 in
/-- **The residue formula on the left rectangle**: the upper stack, nothing in the strip `|t| ≤ y₀`, and the
mirror image below. -/
theorem left_stack (N : Nat) : ∃ f : Nat → Nat,
    (∀ k, k ≤ N + 1 → HLine (yS 5 f k) (clT (5 + 2 * k))) ∧
    ∀ {W m : Nat} (hW : 5 + 2 * N + 3 ≤ W) (hm : 2 * kgS 5 N + 2 ≤ m) {TL : Nat} (hTL : 4 ≤ TL) (hmL : 2 * KLow TL + 2 ≤ m)
      {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') (hFc : ∀ s, Eqv (F (conj s)) (conj (F s)))
      {M : Nat} (hM1 : 1 ≤ M)
      (hsub : ∀ s, Fat (rleft N f) (mq 8 * rho (mT (XS 5 N))) s → r0.In s)
      (hxM1 : Q.Le (Q.abs (invSucc (XS 5 N))) (mq M)) (hxM2 : Q.Le (Q.abs σc) (mq M))
      (hyM : ∀ k, k ≤ N + 1 → Q.Le (Q.abs (yS 5 f k)) (mq M)) (E : Nat) {ω : Nat → Nat}
      (hH : UCS (rleft N f).In (HZt (XS 5 N) W m F) ω),
      R.Le (norm (rint (HZt (XS 5 N) W m F) (rleft N f) hH
          ⟨hxM1, hxM2, qabs_neg_le (hyM (N + 1) (Nat.le_refl _)), hyM (N + 1) (Nat.le_refl _)⟩ +
          -(csumK (SZ 5 N f F E M) (N + 1) + -conj (csumK (SZ 5 N f F E M) (N + 1)))))
        (rsumK (fun k => epsZk H.B E (XS 5 N) (yS 5 f k) (yS 5 f (k + 1))) (N + 1) +
          rsumK (fun k => epsZk H.B E (XS 5 N) (yS 5 f k) (yS 5 f (k + 1))) (N + 1)) := by
  obtain ⟨f, hL, hZ⟩ := zeta_stack 5 N (Nat.le_refl 5)
  refine ⟨f, hL, fun {W m} hW hm {TL} hTL hmL {r0 F F'} H hFc M hM1 hsub hxM1 hxM2 hyM E ω hH => ?_⟩
  have hy0lo := yS5_lo f
  have hy0 : Q.Lt (-yS 5 f 0) (yS 5 f 0) := qneg_lt_self hy0lo
  have hy6 := yS5_le6 f
  have hYt : Q.Lt (yS 5 f 0) (yS 5 f (N + 1)) := rtall_lt (yS_lt 5 f) N
  have hYb : Q.Le (-yS 5 f (N + 1)) (yS 5 f 0) := Q.le_of_lt (Q.lt_trans (q_neg_lt hYt) hy0)
  have hYb' : Q.Le (-yS 5 f (N + 1)) (-yS 5 f 0) := Q.le_of_lt (q_neg_lt hYt)
  have hYl : Q.Lt (-yS 5 f 0) (yS 5 f (N + 1)) := Q.lt_trans hy0 hYt
  have hYt' : Q.Le (-yS 5 f 0) (yS 5 f (N + 1)) := Q.le_of_lt hYl
  -- the clamp square contains the margin of the left rectangle
  have hW2 : Q.Le (yS 5 f (N + 1)) (mq W + -invSucc 1) := Q.le_trans (yS_hi 5 f (N + 1)) (top_le_W hW)
  have hW1 : Q.Le (-mq W + invSucc 1) (-yS 5 f (N + 1)) := negW_le hW2
  have inB : ∀ z, (rleft N f).In z → Box (x0G (XS 5 N) W) (mq 0) (mq W) z := fun z hz =>
    fatB0 (one_le_W hW) (μ := 0) (invSucc_nonneg _) hW1 hW2 (fat_of_near hz (self_near (Q.le_refl 0)))
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (HZt (XS 5 N) W m F a) (HZt (XS 5 N) W m F b) := fun h =>
    mul_respects (H.eF h) (mul_respects (GTD_resp _ _ h) (kern_respects 0 0 _ (GT_resp _ _ h)))
  -- the three pieces
  have inU : ∀ z, (boxT (XS 5 N) (yS 5 f 0) (yS 5 f (N + 1)) hYt).In z → (rleft N f).In z := fun z hz =>
    boxT_mono (X := XS 5 N) (h := hYt) (h' := yS5_top N f) hYb (Q.le_refl _) hz
  have inD : ∀ z, (boxT (XS 5 N) (-yS 5 f (N + 1)) (-yS 5 f 0) (q_neg_lt hYt)).In z → (rleft N f).In z :=
    fun z hz => boxT_mono (X := XS 5 N) (h := q_neg_lt hYt) (h' := yS5_top N f) (Q.le_refl _) hYt' hz
  have inL : ∀ z, (boxT (XS 5 N) (-yS 5 f 0) (yS 5 f 0) hy0).In z → (rleft N f).In z := fun z hz =>
    boxT_mono (X := XS 5 N) (h := hy0) (h' := yS5_top N f) hYb' (Q.le_of_lt hYt) hz
  have inH : ∀ z, (boxT (XS 5 N) (-yS 5 f 0) (yS 5 f (N + 1)) hYl).In z → (rleft N f).In z := fun z hz =>
    boxT_mono (X := XS 5 N) (h := hYl) (h' := yS5_top N f) hYb' (Q.le_refl _) hz
  have hU : UCS (boxT (XS 5 N) (yS 5 f 0) (yS 5 f (N + 1)) hYt).In (HZt (XS 5 N) W m F) ω := UCS.mono inU hH
  have hD : UCS (boxT (XS 5 N) (-yS 5 f (N + 1)) (-yS 5 f 0) (q_neg_lt hYt)).In (HZt (XS 5 N) W m F) ω :=
    UCS.mono inD hH
  have hLu : UCS (boxT (XS 5 N) (-yS 5 f 0) (yS 5 f 0) hy0).In (HZt (XS 5 N) W m F) ω := UCS.mono inL hH
  have hHi : UCS (boxT (XS 5 N) (-yS 5 f 0) (yS 5 f (N + 1)) hYl).In (HZt (XS 5 N) W m F) ω := UCS.mono inH hH
  have aY := hyM (N + 1) (Nat.le_refl _)
  have a0 := hyM 0 (Nat.zero_le _)
  have hM : (rleft N f).Bd M := boxT_bd hxM1 hxM2 (qabs_neg_le aY) aY
  have hMU : (boxT (XS 5 N) (yS 5 f 0) (yS 5 f (N + 1)) hYt).Bd M := boxT_bd hxM1 hxM2 a0 aY
  have hMD : (boxT (XS 5 N) (-yS 5 f (N + 1)) (-yS 5 f 0) (q_neg_lt hYt)).Bd M :=
    boxT_bd hxM1 hxM2 (qabs_neg_le aY) (qabs_neg_le a0)
  have hML : (boxT (XS 5 N) (-yS 5 f 0) (yS 5 f 0) hy0).Bd M := boxT_bd hxM1 hxM2 (qabs_neg_le a0) a0
  -- cut at `−y₀` and `y₀`
  have s1 := rint_vsplit_T hFe (X := XS 5 N) (h := yS5_top N f) (q_neg_lt hYt) hYl hH hM (qabs_neg_le a0) hD hHi
  have s2 := rint_vsplit_T hFe (X := XS 5 N) (h := hYl) hy0 hYt hHi (boxT_bd hxM1 hxM2 (qabs_neg_le a0) aY) a0 hLu hU
  have eSp : Eqv (rint (HZt (XS 5 N) W m F) (rleft N f) hH hM)
      (rint (HZt (XS 5 N) W m F) (boxT (XS 5 N) (-yS 5 f (N + 1)) (-yS 5 f 0) (q_neg_lt hYt)) hD hMD +
        (rint (HZt (XS 5 N) W m F) (boxT (XS 5 N) (-yS 5 f 0) (yS 5 f 0) hy0) hLu hML +
          rint (HZt (XS 5 N) W m F) (boxT (XS 5 N) (yS 5 f 0) (yS 5 f (N + 1)) hYt) hU hMU)) :=
    eqv_trans s1 (add_respects (eqv_refl _) s2)
  -- below: the mirror image
  have hFc' : ∀ s, (boxT (XS 5 N) (yS 5 f 0) (yS 5 f (N + 1)) hYt).In s →
      Eqv (HZt (XS 5 N) W m F (conj s)) (conj (HZt (XS 5 N) W m F s)) := by
    intro s hs
    have g := GT_conj (ofInt_nonneg W) (boxG_edom (XS 5 N) W 0) (inB s (inU s hs)) (inB _ (inD _ (in_rconj_T hs)))
    refine eqv_trans (mul_respects (hFc s) (mul_respects g.2 (eqv_trans (kern_respects 0 0 m g.1)
      (kern_conj 0 m _)))) ?_
    exact eqv_symm (eqv_trans (cj_mul _ _) (mul_respects (eqv_refl _) (cj_mul _ _)))
  have eD := rint_conj_T hFe (X := XS 5 N) (h := hYt) hFc' hU hD hMU hMD
  -- the strip: Cauchy
  have hsubL : ∀ s, Fat (boxT (XS 5 N) (-yS 5 f 0) (yS 5 f 0) hy0) (mq 8 * rho (mT (XS 5 N))) s → r0.In s :=
    fun s hs => hsub s (fatT_mono (X := XS 5 N) (h := hy0) (h' := yS5_top N f) hYb' (Q.le_of_lt hYt) hs)
  obtain ⟨ωL, hHL⟩ := low_ucs (T := TL) (X := XS 5 N) hTL hy6 (hy := hy0) H hsubL
  have c0 := low_cauchy (T := TL) (X := XS 5 N) hTL hy6 (hy := hy0) H hsubL hHL hM1 hML
  have agL : ∀ z, (boxT (XS 5 N) (-yS 5 f 0) (yS 5 f 0) hy0).In z →
      Eqv (HZt (XS 5 N) W m F z) (HL TL (XS 5 N) F z) := by
    intro z hz
    have hf : (zLow TL (XS 5 N) hTL (yS 5 f 0) hy0 hy6).D z :=
      fat_of_near hz (self_near (Q.mul_nonneg (ofInt_nonneg 8) (invSucc_nonneg _)))
    have hb := fatL_box hy6 (mu_q (XS 5 N)) hf
    have e1 : Eqv (eT (ofInt_nonneg 8) (boxG_edom (XS 5 N) 8 0) z)
        (eta (2 * XS 5 N + 1) (2 * 8 + 1 + (0 + 8)) z ((zLow TL (XS 5 N) hTL (yS 5 f 0) hy0 hy6).edom z hf).1
          ((zLow TL (XS 5 N) hTL (yS 5 f 0) hy0 hy6).edom z hf).2) :=
      eta_eqv _ _ _ _ (clampSq_eqv hb)
    have hlow : R.Le (R.ofQ (invSucc (KLow TL))) (norm (GT (ofInt_nonneg 8) (boxG_edom (XS 5 N) 8 0) z)) :=
      R.le_of_le_of_eqv ((zLow TL (XS 5 N) hTL (yS 5 f 0) hy0 hy6).apart z hf)
        (norm_respects (eqv_symm (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e1))))
    have e := GT_agree (ofInt_nonneg 8) (boxG_edom (XS 5 N) 8 0) (ofInt_nonneg W) (boxG_edom (XS 5 N) W 0) hb
      (inB z (inL z hz))
    exact mul_respects (eqv_refl _) (eqv_symm (wF_agree e.1 e.2 hlow (Nat.le_refl _) hmL))
  have eL : Eqv (rint (HZt (XS 5 N) W m F) (boxT (XS 5 N) (-yS 5 f 0) (yS 5 f 0) hy0) hLu hML)
      (ofR (R.ofQ 0)) := eqv_trans (rint_congr hLu hHL hML hML agL) c0
  -- above: the stack
  have hS : R.Le (norm (rint (HZt (XS 5 N) W m F) (boxT (XS 5 N) (yS 5 f 0) (yS 5 f (N + 1)) hYt) hU hMU +
      -csumK (SZ 5 N f F E M) (N + 1)))
      (rsumK (fun k => epsZk H.B E (XS 5 N) (yS 5 f k) (yS 5 f (k + 1))) (N + 1)) :=
    rtall_T (yS_lt 5 f) N hU hMU (hZ hW hm H hM1 (fun z hz => hsub z (fat_of_near (inU z hz) (self_near
      (Q.mul_nonneg (ofInt_nonneg 8) (invSucc_nonneg _))))) hxM1 hxM2 hyM E hU)
  -- combine
  have e3 : Eqv (rint (HZt (XS 5 N) W m F) (rleft N f) hH hM +
      -(csumK (SZ 5 N f F E M) (N + 1) + -conj (csumK (SZ 5 N f F E M) (N + 1))))
      ((rint (HZt (XS 5 N) W m F) (boxT (XS 5 N) (yS 5 f 0) (yS 5 f (N + 1)) hYt) hU hMU + -csumK (SZ 5 N f F E M) (N + 1)) +
        -conj (rint (HZt (XS 5 N) W m F) (boxT (XS 5 N) (yS 5 f 0) (yS 5 f (N + 1)) hYt) hU hMU +
          -csumK (SZ 5 N f F E M) (N + 1))) :=
    eqv_trans (add_respects (eqv_trans eSp (add_respects eD (add_respects eL (eqv_refl _)))) (eqv_refl _))
      (lft_alg _ _)
  have fin : R.Le (norm ((rint (HZt (XS 5 N) W m F) (boxT (XS 5 N) (yS 5 f 0) (yS 5 f (N + 1)) hYt) hU hMU +
      -csumK (SZ 5 N f F E M) (N + 1)) +
        -conj (rint (HZt (XS 5 N) W m F) (boxT (XS 5 N) (yS 5 f 0) (yS 5 f (N + 1)) hYt) hU hMU +
          -csumK (SZ 5 N f F E M) (N + 1))))
      (rsumK (fun k => epsZk H.B E (XS 5 N) (yS 5 f k) (yS 5 f (k + 1))) (N + 1) +
        rsumK (fun k => epsZk H.B E (XS 5 N) (yS 5 f k) (yS 5 f (k + 1))) (N + 1)) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add hS
      (R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (norm_conj _)) hS))
  exact R.le_of_eqv_of_le (norm_respects e3) fin

end Cx

end TDLean.Constructive
