/-
  TDLean.Constructive.CxEFBlocks3 -- **W327: EF9c, the low box, mirror images and reflected sides**.

  The remaining rectangular pieces of the left rectangle:
  * `Cx.vint_conj`: for `F(s̄) = conj F(s)` on a rectangle `r`, the integral over a vertical side of the reflected
    rectangle is `−conj` of the integral over the same side of `r`; so a side below the real axis costs exactly
    what its mirror image above does;
  * `Cx.low_hlf_bd`: the explicit-formula integrand is bounded everywhere in the low box `[x₁, 9/8] × [−y, y]`
    (`y ≤ 6`) by the low box's own constants (`|G| ≥ 1/(K_low+1)` from the RH-to-15 tiles);
  * `Cx.hlf_conj`, `Cx.hlf_norm_conj`: the integrand is symmetric under conjugation, so its bound at `s` holds at
    `s̄`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFBlocks2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A reflected vertical side**: `∫_{−y₂}^{−y₁} F(x+it) i dt = −conj ∫_{y₁}^{y₂} F(x+it) i dt`. -/
theorem vint_conj {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (r : Rct) (hFc : ∀ s, r.In s → Eqv (F (conj s)) (conj (F s))) {ω ω' : Nat → Nat} (hF : UCS r.In F ω)
    (hF' : UCS (rconj r).In F ω') {M : Nat} (hM : r.Bd M) (hM' : (rconj r).Bd M) (x : Q)
    (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2) :
    Eqv (intI (fun t => F (vp x (-r.y2) (-r.y1) t) * cI) (vp_uci hF' (r := rconj r) hx1 hx2 M) hM'.y1 hM'.y2)
      (-conj (intI (fun t => F (vp x r.y1 r.y2 t) * cI) (vp_uci hF hx1 hx2 M) hM.y1 hM.y2)) := by
  have hge : ∀ (a b : Q), ∀ s t : R, R.Eqv s t → Eqv (F (vp x a b s) * cI) (F (vp x a b t) * cI) :=
    fun a b s t h => mul_respects (hFe (vp_resp x a b h)) (eqv_refl _)
  have hab : Q.Le r.y1 r.y2 := Q.le_of_lt r.hy
  have e2 : Q.Eqv (-r.y2) (0 - r.y2) := by unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  have e1 : Q.Eqv (-r.y1) (0 - r.y1) := by unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  have ha' : Q.Le (Q.abs (0 - r.y2)) (mq M) := Q.le_of_eqv_of_le (Q.abs_respects e2) hM'.y1
  have hb' : Q.Le (Q.abs (0 - r.y1)) (mq M) := Q.le_of_eqv_of_le (Q.abs_respects e1) hM'.y2
  have u := vp_uci hF hx1 hx2 M
  have u' := vp_uci hF' (r := rconj r) hx1 hx2 M
  refine eqv_trans (intI_endpoints u' u' (hge (-r.y2) (-r.y1)) e2 e1 hM'.y1 hM'.y2 ha' hb') ?_
  refine eqv_trans (eqv_symm (intI_refl0 u' (hge (-r.y2) (-r.y1)) hab hM.y1 hM.y2 ha' hb')) ?_
  refine eqv_trans (intI_congr_on _ (uci_negc u) _ _ hM.y1 hM.y2 hab fun q hq1 hq2 =>
    eqv_trans (mul_respects (eqv_trans (hFe (vp_conj_refl hq1 hq2)) (hFc _ (vp_in r hx1 hx2 (R.ofQ q))))
      (eqv_refl cI)) (cjI_alg _)) ?_
  exact intI_negc u (uci_negc u) hM.y1 hM.y2

/-- `‖−conj z‖ = ‖z‖`. -/
theorem norm_negconj (z : Cx) : R.Eqv (norm (-conj z)) (norm z) := R.eqv_trans (norm_neg _) (norm_conj _)

/-- The constant of `Cx.low_hlf_bd`. -/
abbrev lowHB (B M X TL : Nat) : Nat :=
  B * (2 * (M + 1) * ((8 + 1) * (8 + 1))) +
    B * ((etaB (2 * X + 1) (2 * 8 + 1 + (0 + 8)) + (2 * M + 1) * etaDB (2 * X + 1) (2 * 8 + 1 + (0 + 8))) *
      (2 * (KLow TL + 1)))

/-- **The explicit-formula integrand in the low box**, bounded by the low box's own constants. -/
theorem low_hlf_bd {X TL W m M B : Nat} {y : Q} {hy : Q.Lt (-y) y} (hy6 : Q.Le y (mq 6)) (hTL : 4 ≤ TL)
    (hWp : 1 ≤ W) (hW1 : Q.Le (-mq W + invSucc 1) (-y)) (hW2 : Q.Le y (mq W + -invSucc 1))
    (hm : 2 * KLow TL + 2 ≤ m) (hM : (boxT X (-y) y hy).Bd M) {F : Cx → Cx}
    (hF : ∀ z, (boxT X (-y) y hy).In z → R.Le (norm (F z)) (R.ofQ (mq B))) {z : Cx} (hz : (boxT X (-y) y hy).In z) :
    R.Le (norm (F z * kern 1 0 (8 + 1) z + -HZt X W m F z)) (R.ofQ (mq (lowHB B M X TL))) := by
  have hf : (zLow TL X hTL y hy hy6).D z := fat_of_near hz (self_near (Q.mul_nonneg (ofInt_nonneg 8) (invSucc_nonneg _)))
  have hb := fatL_box hy6 (mu_q X) hf
  have e1 : Eqv (eT (ofInt_nonneg 8) (boxG_edom X 8 0) z)
      (eta (2 * X + 1) (2 * 8 + 1 + (0 + 8)) z ((zLow TL X hTL y hy hy6).edom z hf).1
        ((zLow TL X hTL y hy hy6).edom z hf).2) := eta_eqv _ _ _ _ (clampSq_eqv hb)
  have hlow : R.Le (R.ofQ (invSucc (KLow TL))) (norm (GT (ofInt_nonneg 8) (boxG_edom X 8 0) z)) :=
    R.le_of_le_of_eqv ((zLow TL X hTL y hy hy6).apart z hf)
      (norm_respects (eqv_symm (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e1))))
  have hxg : Box (x0G X W) (mq 0) (mq W) z :=
    fatB0 hWp (μ := 0) (invSucc_nonneg _) hW1 hW2 (fat_of_near hz (self_near (Q.le_refl 0)))
  have e := GT_agree (ofInt_nonneg 8) (boxG_edom X 8 0) (ofInt_nonneg W) (boxG_edom X W 0) hb hxg
  have ag := wF_agree e.1 e.2 hlow (Nat.le_refl _) hm
  have hS1 : R.Le (norm (z + -ofR (R.ofQ 1))) (R.ofQ (mq (2 * M + 1))) := bd_add (in_ballR hM hz) norm_mone_le
  have hGD := bd_add (eT_bd (ofInt_nonneg 8) (boxG_edom X 8 0) z) (bd_mul hS1 (eTD_bd (ofInt_nonneg 8) (boxG_edom X 8 0) z))
  have hZ := R.le_of_eqv_of_le (norm_respects (mul_respects (eqv_refl (F z)) (eqv_symm ag)))
    (bd_mul (hF z hz) (wF_bd hlow (Nat.le_refl _) hGD))
  exact bd_add (bd_mul (hF z hz) (kern_bd_box (in_pboxP hM hz q_abs1 q_abs0))) (bd_neg hZ)

/-- **The integrand is symmetric under conjugation** where `s` and `s̄` lie in the clamp square. -/
theorem hlf_conj {N X W m : Nat} {s : Cx} (hs : Box (x0G X W) (mq 0) (mq W) s)
    (hs' : Box (x0G X W) (mq 0) (mq W) (conj s)) : Eqv (HLf N X W m (conj s)) (conj (HLf N X W m s)) := by
  have g := GT_conj (ofInt_nonneg W) (boxG_edom X W 0) hs hs'
  have eZ : Eqv (HZt X W m (gm N (gmI X)) (conj s)) (conj (HZt X W m (gm N (gmI X)) s)) := by
    refine eqv_trans (mul_respects (gm_conj N _ s) (mul_respects g.2 (eqv_trans (kern_respects 0 0 m g.1)
      (kern_conj 0 m _)))) ?_
    exact eqv_symm (eqv_trans (cj_mul _ _) (mul_respects (eqv_refl _) (cj_mul _ _)))
  refine eqv_trans (add_respects (mul_respects (gm_conj N _ s) (kern_conj 1 (8 + 1) s)) (neg_respects eZ)) ?_
  exact eqv_symm (eqv_trans (cj_add _ _) (add_respects (cj_mul _ _) (cj_neg _)))

theorem hlf_norm_conj {N X W m : Nat} {s : Cx} (hs : Box (x0G X W) (mq 0) (mq W) s)
    (hs' : Box (x0G X W) (mq 0) (mq W) (conj s)) {C : R} (h : R.Le (norm (HLf N X W m s)) C) :
    R.Le (norm (HLf N X W m (conj s))) C :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_respects (hlf_conj hs hs')) (norm_conj _)) h

end Cx

end TDLean.Constructive
