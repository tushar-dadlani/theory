/-
  TDLean.Constructive.CxEFSharpBox -- **W330: EF9f, the sharp per-box constant**.

  The constant of a box (`Cx.kgT`, through `Cx.KZb` and the reflection constant `Cx.RC`) grew with the height `T`
  like `((T+2)!)²` times an exponential: on the part of the box left of `Re s = ½`, `|ζ(s)|` was bounded below from
  `|ζ(1−s)|` with `Γ(s/2)` and `Γ((1−s)/2)` bounded separately. With the height-independent reflection
  (`Cx.refl_sharp`, W324) the same chain gives
  * `Cx.edge_hz_s`, `Cx.edge_left_s`, `Cx.zeta_onBd_s`: `|ζ| ≥ 1/(KZs+1)` on the boundary of a box, with
    `KZs = RCs j S₀ (c + 8X_T + 11) + K₇` polynomial in the line constant `c` and the region parameter `X_T`;
  * `Cx.GT_onBdT_s`: `|G| ≥ 1/(k^s_T+1)` there, `k^s_T = KZs² + 2·KZs`;
  * `Cx.box_hlf_bd_s`, `Cx.stack_hlf_bd_s`: the explicit-formula integrand on the sides of a box is
    `≤ B·2(M+1)·81 + B·(η_B + (2M+1)η′_B)·2(k^s_T+1)` (the clamp is still inactive by the old bound, the inverse is
    bounded by the new one, `Cx.wF_bd2`).
  `S₀ ≥ 2` only bounds the real points `Re(s/2)`, `Re((1−s)/2)`; it is kept a variable so that no astronomically
  large closed constant is formed (take `S₀ = 2`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFBlocks5

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem le_RCs (j S0 c : Nat) : c ≤ RCs j S0 c := by
  have hGB : 1 ≤ GamB (2 * j + 1) S0 := by unfold GamB; omega
  have hX : 1 ≤ E1 ^ (8 * 1) * (GLA S0 + 1) := Nat.mul_pos (Nat.pow_pos E1_pos) (Nat.succ_pos _)
  unfold RCs
  generalize GamB (2 * j + 1) S0 = B at hGB ⊢
  generalize E1 ^ (8 * 1) * (GLA S0 + 1) = X at hX ⊢
  have h1 : c + 1 ≤ (c + 1) * (c + 1) := le_mul_one (Nat.succ_pos c)
  have h2 : (c + 1) * (c + 1) ≤ 2 * ((c + 1) * (c + 1)) := le_mul_one (by decide)
  generalize 2 * ((c + 1) * (c + 1)) = P at h2 ⊢
  generalize (c + 1) * (c + 1) = C2 at h1 h2
  have h3 := le_mul_one (a := P) hX
  have h4 := le_mul_one (a := X * P) (Nat.mul_pos hGB hGB)
  generalize X * P = XP at h3 h4 ⊢
  generalize B * B * XP = N at h4 ⊢
  omega

/-- **A horizontal edge**: `|ζ(s)| ≥ 1/(RC+1)` on `Im s = y`, `1/(j+1) ≤ Re s ≤ 17/10`. -/
theorem edge_hz_s {y : Q} {c j S : Nat} (S0 : Nat) (hS0 : 2 ≤ S0) (hL : HLine y c) (hy : Q.Le (mq (2 * 2)) y) {s : Cx}
    (him : R.Eqv s.im (R.ofQ y)) (hj : R.Le (R.ofQ (invSucc j)) s.re) (hre : R.Le s.re (R.ofQ s17))
    (hS : R.Le (norm s) (R.ofQ (mq S))) {j' S' : Nat} (hs : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S')))
    (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc (RCs j S0 c))) (norm (zetaC j' S' s hs hS' a)) := by
  have hs0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) hj
  refine R.le_cases (s.re + -R.ofQ (invSucc 1)) (fun h1 => ?_) (fun h2 => ?_)
  · have hh := le_of_sub_le0 h1
    have hY : R.Le (R.ofQ (mq (2 * 2))) (R.abs s.im) :=
      R.le_trans (R.ofQ_le hy) (R.le_trans (R.le_of_eqv (R.eqv_symm him)) (R.le_abs_self' _))
    refine refl_sharp S0 hS0 hj hh hS hY (fun u hu hs1 hS1 a1 => ?_) hs hS' a
    exact hL.cj (one_sub_im hu him) (R.le_trans (one_sub_half hh) (R.le_of_eqv (R.eqv_symm (one_sub_re hu))))
      (R.le_trans (R.le_of_eqv (one_sub_re hu)) (one_sub_s17 hs0)) hs1 hS1 a1
  · exact R.le_trans (R.ofQ_le (invSucc_anti (le_RCs j S0 c))) (hL s him (ge_of_sub_ge0 h2) hre hs hS' a)

/-- **The left edge**: `|ζ(s)| ≥ 1/(RC+1)` on `Re s = x₁ ≤ 1/(4X+4)`, `4 ≤ Im s ≤ T′`. -/
theorem edge_left_s {x1 : Q} {j S T' cL : Nat} (S0 : Nat) (hS0 : 2 ≤ S0) (hc : 8 * zXT T' + 11 ≤ cL) (hj : Q.Le (invSucc j) x1) (hxh : Q.Le x1 (invSucc 1))
    (hxL : Q.Le x1 (invSucc (4 * zXT T' + 3))) (hST : S ≤ 2 * T' + 2) {s : Cx} (hre : R.Eqv s.re (R.ofQ x1))
    (hy1 : R.Le (R.ofQ (mq (2 * 2))) s.im) (hy2 : R.Le s.im (R.ofQ (mq T')))
    (hS : R.Le (norm s) (R.ofQ (mq S))) {j' S' : Nat} (hs : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S')))
    (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc (RCs j S0 cL))) (norm (zetaC j' S' s hs hS' a)) := by
  have hpos : R.Le (R.ofQ 0) s.im :=
    R.le_trans (R.ofQ_le (ofInt_nonneg _)) hy1
  have habs : R.Eqv (R.abs s.im) s.im := R.abs_of_nonneg hpos
  have hY : R.Le (R.ofQ (mq (2 * 2))) (R.abs s.im) := R.le_trans hy1 (R.le_of_eqv (R.eqv_symm habs))
  refine refl_sharp S0 hS0 (R.le_trans (R.ofQ_le hj) (R.le_of_eqv (R.eqv_symm hre))) (R.le_trans (R.le_of_eqv hre)
    (R.ofQ_le hxh)) hS hY (fun u hu hs1 hS1 a1 => ?_) hs hS' a
  have hau : R.Eqv (R.abs u.im) s.im :=
    R.eqv_trans (R.abs_respects hu.2) (R.eqv_trans (abs_im_one_sub s) habs)
  have ht1 : R.Le (R.ofQ 1) (R.abs u.im) :=
    R.le_trans (R.ofQ_le (Q.le_trans (show Q.Le 1 (mq 1) by unfold Q.Le mq ofInt; decide)
      (mq_le_of (show 1 ≤ 2 * 2 by decide))))
      (R.le_trans hy1 (R.le_of_eqv (R.eqv_symm hau)))
  have htT : R.Le (R.abs u.im) (R.ofQ (mq T')) := R.le_trans (R.le_of_eqv hau) hy2
  have hur : R.Eqv u.re (R.ofQ 1 + -R.ofQ x1) := R.eqv_trans (one_sub_re hu) (R.add_respects (R.eqv_refl _) (R.neg_respects hre))
  have hσ1 : R.Le (R.ofQ 1 + -R.ofQ (invSucc (4 * zXT T' + 3))) u.re :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hxL))) (R.le_of_eqv (R.eqv_symm hur))
  have hu1 : ZStrip 1 u :=
    R.le_trans (one_sub_half (R.ofQ_le hxh)) (R.le_of_eqv (R.eqv_symm hur))
  have huS : R.Le (norm u) (R.ofQ (mq (zS T'))) := by
    refine R.le_trans (R.le_of_eqv (norm_respects hu)) (R.le_trans (norm_add_le _ _) (R.le_trans
      (R.add_le_add norm_one_le (R.le_of_eqv_of_le (norm_neg _) hS)) (R.le_trans (R.le_of_eqv (mq_addR 1 S))
        (mq_cast_le (by unfold zS; omega)))))
  have l := zeta_low_reg T' ht1 htT hσ1 hu1 huS
  exact R.le_trans (R.ofQ_le (invSucc_anti hc)) (R.le_of_le_of_eqv l (norm_respects (zetaC_eqv2 (eqv_refl u) _ _ _ _ _ _)))

/-- The constant of `Cx.zeta_onBd_s`: no dependence on the height through `Γ`. -/
abbrev KZs (j T' S0 c : Nat) : Nat := RCs j S0 (c + (8 * zXT T' + 11)) + zK 7

/-- **`|ζ| ≥ 1/(K+1)` on the boundary of the box.** -/
theorem zeta_onBd_s (r : Rct) {c j T' : Nat} (S0 : Nat) (hS0 : 2 ≤ S0) (hL1 : HLine r.y1 c) (hL2 : HLine r.y2 c)
    (hj : Q.Le (invSucc j) r.x1) (hxh : Q.Le r.x1 (invSucc 1)) (hxL : Q.Le r.x1 (invSucc (4 * zXT T' + 3)))
    (hx2 : Q.Le (1 + invSucc 7) r.x2) (hx2' : Q.Le r.x2 s17)
    (hy1 : Q.Le (mq (2 * 2)) r.y1) (hy2 : Q.Le r.y2 (mq T')) :
    OnBd r (fun x => ∀ {j' S' : Nat} (hs : ZStrip j' x) (hS : R.Le (norm x) (R.ofQ (mq S')))
      (a : Apart x (ofR (R.ofQ 1))), R.Le (R.ofQ (invSucc (KZs j T' S0 c))) (norm (zetaC j' S' x hs hS a))) := by
  have h0x : Q.Le 0 r.x1 := Q.le_trans (invSucc_nonneg j) hj
  have hx22 : Q.Le r.x2 (mq 2) := Q.le_trans hx2' (by unfold Q.Le s17 mq ofInt; decide)
  have h0y : Q.Le 0 r.y1 := Q.le_trans (ofInt_nonneg _) hy1
  have hyy : Q.Le (mq (2 * 2)) r.y2 := Q.le_trans hy1 (Q.le_of_lt r.hy)
  have hK : RCs j S0 (c + (8 * zXT T' + 11)) ≤ KZs j T' S0 c := Nat.le_add_right _ _
  have hL : ∀ {y : Q}, HLine y c → Q.Le (mq (2 * 2)) y → ∀ (x : Cx), r.In x → R.Eqv x.im (R.ofQ y) →
      ∀ {j' S' : Nat} (hs : ZStrip j' x) (hS : R.Le (norm x) (R.ofQ (mq S'))) (a : Apart x (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc (KZs j T' S0 c))) (norm (zetaC j' S' x hs hS a)) :=
    fun hLy hy x hx him _ _ hs hS a => R.le_trans (R.ofQ_le (invSucc_anti hK))
      (edge_hz_s S0 hS0 (j := j) (S := T' + 2) (c := c + (8 * zXT T' + 11)) (hLy.mono (Nat.le_add_right c (8 * zXT T' + 11))) hy him
        (R.le_trans (R.ofQ_le hj) hx.1.1) (R.le_trans hx.1.2 (R.ofQ_le hx2')) (norm_box h0x hx22 h0y hy2 hx) hs hS a)
  intro t
  refine ⟨hL hL1 hy1 _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (R.eqv_refl _),
    hL hL2 hyy _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (R.eqv_refl _), ?_, ?_⟩
  · intro j' S' hs hS a
    have hx := vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t
    have e := edge_left_s S0 hS0 (j := j) (S := T' + 2) (T' := T') (cL := c + (8 * zXT T' + 11)) (Nat.le_add_left _ c)
      hj hxh hxL (by omega) (s := vp r.x1 r.y1 r.y2 t) (R.eqv_refl _) (R.le_trans (R.ofQ_le hy1) hx.2.1)
      (R.le_trans hx.2.2 (R.ofQ_le hy2)) (norm_box h0x hx22 h0y hy2 hx) hs hS a
    exact R.le_trans (R.ofQ_le (invSucc_anti hK)) e
  · intro j' S' hs hS a
    have h78 : R.Le (R.ofQ 1 + R.ofQ (invSucc 7)) (vp r.x2 r.y1 r.y2 t).re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 7))) (e2 := .const (1 + invSucc 7))
        fun _ => Q.eqv_refl _)) (R.ofQ_le hx2)
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (zC_right h78 hs hS a)

/-- The constant of `Cx.GT_onBdT_s`. -/
abbrev kgTs (X T S0 c : Nat) : Nat := KZs X (T + 3) S0 c * KZs X (T + 3) S0 c + 2 * KZs X (T + 3) S0 c

/-- **`|G| ≥ 1/(k+1)` on the boundary of the box at height `T`.** -/
theorem GT_onBdT_s {X T c : Nat} (S0 : Nat) (hS0 : 2 ≤ S0) {y1 y2 : Q} {hy : Q.Lt y1 y2} (hX1 : 1 ≤ X) (hXL : 4 * zXT (T + 3) + 3 ≤ X)
    (hL1 : HLine y1 c) (hL2 : HLine y2 c) (hZy : Q.Le (mq (2 * 2)) y1)
    (hy1 : Q.Le (mq T + -invSucc 3) y1) (hy2 : Q.Le y2 (mq (T + 2) + invSucc 3)) :
    OnBd (boxT X y1 y2 hy) (fun x => R.Le (R.ofQ (invSucc (kgTs X T S0 c))) (norm (GT mq2_nonneg (boxT_edom X T) x))) := by
  have hy2' : Q.Le y2 (mq (T + 3)) := Q.le_trans hy2 (by qfx)
  have hz := zeta_onBd_s (boxT X y1 y2 hy) (c := c) (j := X) (T' := T + 3) S0 hS0 hL1 hL2 (Q.le_refl _) (invSucc_anti hX1)
    (invSucc_anti hXL) (show Q.Le (1 + invSucc 7) σc by qfx) (show Q.Le σc s17 by qfx) hZy hy2'
  refine OnBd_of_in hz hz (fun x hx h _ => GT_low (K := KZs X (T + 3) S0 c) mq2_nonneg (boxT_edom X T)
    (fatT_box (μ := 0) (invSucc_nonneg _) hy1 hy2 (fat_of_near hx (self_near (Q.le_refl 0)))) ?_ h)
  exact R.le_trans (R.ofQ_le (Q.le_trans (mq_le_of (show 2 ≤ 2 * 2 by decide)) hZy))
    (R.le_trans hx.2.1 (R.le_abs_self' _))

/-- `Cx.wF_bd` with the clamp made inactive by one lower bound and the inverse bounded by another. -/
theorem wF_bd2 {G G' : Cx → Cx} {m kg kg2 B : Nat} {x : Cx} (hlow : R.Le (R.ofQ (invSucc kg)) (norm (G x)))
    (hm : 2 * kg + 2 ≤ m) (hlow2 : R.Le (R.ofQ (invSucc kg2)) (norm (G x)))
    (hB : R.Le (norm (G' x)) (R.ofQ (mq B))) :
    R.Le (norm (wF G G' m x)) (R.ofQ (mq (B * (2 * (kg2 + 1))))) := by
  let a1 : Apart0 (G x + -ctr 0 0) := ⟨kg, R.le_trans hlow (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩
  let a2 : Apart0 (G x + -ctr 0 0) := ⟨kg2, R.le_trans hlow2 (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩
  have k1 := kern_eq_inv (dsq_of_far (invSucc_nonneg kg) hlow (hmG_mono hm)) a1
  exact bd_mul hB (R.le_of_eqv_of_le (norm_respects (eqv_trans k1 (inv_resp (eqv_refl _) a1 a2))) (inv_bdK a2 rfl))

/-- The constant of `Cx.box_hlf_bd_s`. -/
abbrev hlfBs (B M X T S0 c : Nat) : Nat :=
  B * (2 * (M + 1) * ((8 + 1) * (8 + 1))) +
    B * ((etaB (2 * X + 1) (T + 8) + (2 * M + 1) * etaDB (2 * X + 1) (T + 8)) * (2 * (kgTs X T S0 c + 1)))

/-- **The explicit-formula integrand on the sides of one box, with the sharp constant.** -/
theorem box_hlf_bd_s {X T c W m M B : Nat} (S0 : Nat) (hS0 : 2 ≤ S0) {y1 y2 : Q} {hy : Q.Lt y1 y2} (hX1 : 1 ≤ X)
    (hXL : 4 * zXT (T + 3) + 3 ≤ X) (hL1 : HLine y1 c) (hL2 : HLine y2 c) (hZy : Q.Le (mq (2 * 2)) y1)
    (hy1 : Q.Le (mq T + -invSucc 3) y1) (hy2 : Q.Le y2 (mq (T + 2) + invSucc 3))
    (hWp : 1 ≤ W) (hW1 : Q.Le (-mq W + invSucc 1) y1) (hW2 : Q.Le y2 (mq W + -invSucc 1))
    (hm : 2 * kgT X T c + 2 ≤ m) (hM : (boxT X y1 y2 hy).Bd M) {F : Cx → Cx}
    (hF : ∀ z, (boxT X y1 y2 hy).In z → R.Le (norm (F z)) (R.ofQ (mq B))) :
    OnBd (boxT X y1 y2 hy) (fun z => R.Le (norm (F z * kern 1 0 (8 + 1) z + -HZt X W m F z))
      (R.ofQ (mq (hlfBs B M X T S0 c)))) := by
  have onb := GT_onBdT (hy := hy) hX1 hXL hL1 hL2 hZy hy1 hy2
  have onb2 := GT_onBdT_s S0 hS0 (hy := hy) hX1 hXL hL1 hL2 hZy hy1 hy2
  have at_pt : ∀ z, (boxT X y1 y2 hy).In z →
      R.Le (R.ofQ (invSucc (kgT X T c))) (norm (GT mq2_nonneg (boxT_edom X T) z)) →
      R.Le (R.ofQ (invSucc (kgTs X T S0 c))) (norm (GT mq2_nonneg (boxT_edom X T) z)) →
      R.Le (norm (F z * kern 1 0 (8 + 1) z + -HZt X W m F z)) (R.ofQ (mq (hlfBs B M X T S0 c))) := by
    intro z hz hlow hlow2
    have hxk := fatT_box (μ := 0) (invSucc_nonneg _) hy1 hy2 (fat_of_near hz (self_near (Q.le_refl 0)))
    have hxg : Box (x0G X W) (mq 0) (mq W) z :=
      fatB0 hWp (μ := 0) (invSucc_nonneg _) hW1 hW2 (fat_of_near hz (self_near (Q.le_refl 0)))
    have e := GT_agree mq2_nonneg (boxT_edom X T) (ofInt_nonneg W) (boxG_edom X W 0) hxk hxg
    have ag := wF_agree e.1 e.2 hlow (Nat.le_refl _) hm
    have hS1 : R.Le (norm (z + -ofR (R.ofQ 1))) (R.ofQ (mq (2 * M + 1))) := bd_add (in_ballR hM hz) norm_mone_le
    have hGD : R.Le (norm (GTD mq2_nonneg (boxT_edom X T) z))
        (R.ofQ (mq (etaB (2 * X + 1) (T + 8) + (2 * M + 1) * etaDB (2 * X + 1) (T + 8)))) :=
      bd_add (eT_bd mq2_nonneg (boxT_edom X T) z) (bd_mul hS1 (eTD_bd mq2_nonneg (boxT_edom X T) z))
    have hW := wF_bd2 hlow (Nat.le_refl _) hlow2 hGD
    have hZ : R.Le (norm (HZt X W m F z))
        (R.ofQ (mq (B * ((etaB (2 * X + 1) (T + 8) + (2 * M + 1) * etaDB (2 * X + 1) (T + 8)) *
          (2 * (kgTs X T S0 c + 1)))))) :=
      R.le_of_eqv_of_le (norm_respects (mul_respects (eqv_refl _) (eqv_symm ag))) (bd_mul (hF z hz) hW)
    exact bd_add (bd_mul (hF z hz) (kern_bd_box (in_pboxP hM hz q_abs1 q_abs0))) (bd_neg hZ)
  intro t
  exact ⟨at_pt _ (hp_in _ (Q.le_refl _) (Q.le_of_lt hy) t) (onb t).1 (onb2 t).1,
    at_pt _ (hp_in _ (Q.le_of_lt hy) (Q.le_refl _) t) (onb t).2.1 (onb2 t).2.1,
    at_pt _ (vp_in _ (Q.le_refl _) (Q.le_of_lt (qlt_X X)) t) (onb t).2.2.1 (onb2 t).2.2.1,
    at_pt _ (vp_in _ (Q.le_of_lt (qlt_X X)) (Q.le_refl _) t) (onb t).2.2.2 (onb2 t).2.2.2⟩

/-- **The `k`-th box of the stack, with the sharp constant.** -/
theorem stack_hlf_bd_s (N K : Nat) (S0 : Nat) (hS0 : 2 ≤ S0) {f : Nat → Nat} (hL : ∀ k, k ≤ K + 1 → HLine (yS 5 f k) (clT (5 + 2 * k)))
    {W m : Nat} (hW : 5 + 2 * K + 3 ≤ W) (hm : 2 * kgS 5 K + 2 ≤ m) {k : Nat} (hk : k ≤ K) :
    OnBd (boxT (XS 5 K) (yS 5 f k) (yS 5 f (k + 1)) (yS_lt 5 f k)) (fun z => R.Le (norm (HLf N (XS 5 K) W m z))
      (R.ofQ (mq (hlfBs (gmH K f N).B (MK K) (XS 5 K) (5 + 2 * k) S0 (cSt 5 k))))) := by
  have hL1 : HLine (yS 5 f k) (cSt 5 k) := HLine.mono (y := yS 5 f k) (c := clT (5 + 2 * k)) (c' := cSt 5 k)
    (hL k (Nat.le_succ_of_le hk)) (Nat.le_add_right (clT (5 + 2 * k)) (clT (5 + 2 * (k + 1))))
  have hL2 : HLine (yS 5 f (k + 1)) (cSt 5 k) := HLine.mono (y := yS 5 f (k + 1))
    (c := clT (5 + 2 * (k + 1))) (c' := cSt 5 k) (hL (k + 1) (Nat.succ_le_succ hk))
    (Nat.le_add_left (clT (5 + 2 * (k + 1))) (clT (5 + 2 * k)))
  have hy1 : Q.Le (mq (5 + 2 * k) + -invSucc 3) (yS 5 f k) := yS_lo 5 f k
  have hy2 : Q.Le (yS 5 f (k + 1)) (mq (5 + 2 * k + 2) + invSucc 3) := by
    have h := yS_hi 5 f (k + 1)
    rw [two_succ k] at h
    exact h
  have hkg : 2 * kgT (XS 5 K) (5 + 2 * k) (cSt 5 k) + 2 ≤ m :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (le_natSumK (fun k => kgT (XS 5 K) (5 + 2 * k) (cSt 5 k)) K hk)) 2) hm
  exact box_hlf_bd_s S0 hS0 (x1_le1 K) (le_natSumK (fun k => 4 * zXT (5 + 2 * k + 3) + 3) K hk) hL1 hL2
    (Q.le_trans (yZ_q (five_ge k)) hy1) hy1 hy2 (one_le_W hW) (Q.le_trans (negW_lo W k) hy1)
    (Q.le_trans (y_mono (yS_lt 5 f) (K + 1) (Nat.succ_le_succ hk)) (Q.le_trans (yS_hi 5 f (K + 1)) (top_le_W hW)))
    hkg (boxT_bd (mk_x1 _ K) (mk_x2 K) (yS_abs K f (Nat.le_succ_of_le hk)) (yS_abs K f (Nat.succ_le_succ hk)))
    (fun z hz => (gmH K f N).bF z (sub_big z (box_in_left hk hz)))

end Cx

end TDLean.Constructive
