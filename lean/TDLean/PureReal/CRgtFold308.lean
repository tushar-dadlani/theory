/-
  TDLean.PureReal.CRgtFold308 -- **H322: the right side of the symmetric box, folded at the real axis, with no axioms at all** (the parts of `TDLean.Constructive.CxRgtFold` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave422.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CCountSym308
import TDLean.PureReal.CGamBot308
import TDLean.PureReal.CZetaConj308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

/-- `‖conj a − conj b‖ = ‖a − b‖` (from `TDLean.Constructive.CxCountSides`). -/
theorem conj_sub_norm (a b : C) : R.Eqv (n1 (conj a + -conj b)) (n1 (a + -b)) :=
  R.eqv_trans (n1_respects (eqv_symm (cj_sub a b))) (n1_conj _)

/-- `W i = −conj(conj W · i)`. -/
theorem fold_cI_alg (W : C) : Eqv (W * I) (-(conj (conj W * I))) :=
  ⟨RE.eqvQ [W.re, W.im] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1))))
    (e2 := .neg (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.neg (.var 1)) (.const 1))))) (by decide +kernel),
   RE.eqvQ [W.re, W.im] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0)))
    (e2 := .neg (.neg (.add (.mul (.var 0) (.const 1)) (.mul (.neg (.var 1)) (.const 0))))) (by decide +kernel)⟩

theorem im_neg_conj_add (I : C) : R.Eqv (-conj I + I).im (I.im + I.im) :=
  RE.eqvQ [I.im] (e1 := .add (.neg (.neg (.var 0))) (.var 0)) (e2 := .add (.var 0) (.var 0)) (by decide +kernel)

/-- **The right side of the symmetric box: `Im R = 2 Im ∫₀^{y₂}`.** -/
theorem rRgt_fold {r : Rct} {M : Nat} (hM : r.Bd M) (m : Nat) (hy1 : Q.Eqv r.y1 (-r.y2)) (hy10 : Q.Lt r.y1 0)
    (hy0 : Q.Lt 0 r.y2) (h0 : Q.Le (Q.abs 0) (qn M)) :
    R.Eqv (rRgt ((xiHolo hM).ucs m).2 hM).im
      ((intI (fun t => wF Xi Xid m (vp r.x2 r.y1 r.y2 t) * I)
          (vp_uci ((xiHolo hM).ucs m).2 (Q.le_of_lt' r.hx) (Q.le_refl _) M) h0 hM.y2).im +
        (intI (fun t => wF Xi Xid m (vp r.x2 r.y1 r.y2 t) * I)
          (vp_uci ((xiHolo hM).ucs m).2 (Q.le_of_lt' r.hx) (Q.le_refl _) M) h0 hM.y2).im) := by
  have hx1 := Q.le_of_lt' r.hx
  have gU := vp_uci ((xiHolo hM).ucs m).2 hx1 (Q.le_refl _) M
  have hge : ∀ x y, R.Eqv x y → Eqv (wF Xi Xid m (vp r.x2 r.y1 r.y2 x) * I) (wF Xi Xid m (vp r.x2 r.y1 r.y2 y) * I) :=
    fun x y e => mul_respects (wXi_respects m (vp_resp _ _ _ e)) (eqv_refl _)
  have hsplit := intI_split gU (fun h => hge _ _ h) hM.y1 h0 hM.y2 hy10 hy0
  have hGU : ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (((xiHolo hM).ucs m).1 k))) →
      R.Le (n1 (conj (wF Xi Xid m (vp r.x2 r.y1 r.y2 x) * I) + -conj (wF Xi Xid m (vp r.x2 r.y1 r.y2 y) * I)))
        (R.ofQ (invSucc k)) := fun k x y h =>
    R.le_of_eqv_of_le (conj_sub_norm _ _) (R.le_trans (R.le_of_eqv_of_le (n1_respects (mulI_alg _ _))
      (n1_mul_I _)) (((xiHolo hM).ucs m).2 k _ _ (vp_in r hx1 (Q.le_refl _) x) (vp_in r hx1 (Q.le_refl _) y)
        (R.le_trans (n1_vp_sub _ _ _ x y) h)))
  have hG := uci_conj gU
  have hGe : ∀ x y, R.Eqv x y → Eqv (conj (wF Xi Xid m (vp r.x2 r.y1 r.y2 x) * I))
      (conj (wF Xi Xid m (vp r.x2 r.y1 r.y2 y) * I)) := fun x y e => conj_respects (hge x y e)
  have heb : Q.Eqv (0 - r.y1) r.y2 :=
    Q.eqv_trans' (show Q.Eqv (0 - r.y1) (-r.y1) by generalize r.y1 = a; pring) (Q.eqv_trans' (Q.neg_respects hy1) (show Q.Eqv (-(-r.y2)) r.y2 by generalize r.y2 = a; pring))
  have hL := side_refl2 0 hGU hG gU hGe (Q.le_of_lt' hy10) hM.y1 h0 h0 hM.y2 (by decide) heb
    fun q hq1 hq2 => by
      have hqy2 : Q.Le q r.y2 := Q.le_trans hq2 (Q.le_of_lt' hy0)
      have hv : Eqv (vp r.x2 r.y1 r.y2 (R.ofQ 0 + -R.ofQ q)) (conj (vp r.x2 r.y1 r.y2 (R.ofQ q))) := by
        refine ⟨R.eqv_refl _, ?_⟩
        have l1 : R.Le (R.ofQ r.y1) (R.ofQ 0 + -R.ofQ q) :=
          R.le_trans (R.ofQ_le (Q.le_of_lt' hy10)) (R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 0)
            (e2 := .add (.const 0) (.neg (.const 0))) (by decide +kernel))) (R.add_le_add (R.le_refl _)
              (R.neg_le_neg (R.ofQ_le hq2))))
        have l2 : R.Le (R.ofQ 0 + -R.ofQ q) (R.ofQ r.y2) :=
          R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hq1)))
            (R.le_of_eqv (R.eqv_trans (RE.eqv [] (e1 := .add (.const 0) (.neg (.const r.y1)))
              (e2 := .const (0 - r.y1)) fun _ => Q.eqv_refl' _) (R.ofQ_eqv heb)))
        show R.Eqv (R.clampQ r.y1 r.y2 (R.ofQ 0 + -R.ofQ q)) (-R.clampQ r.y1 r.y2 (R.ofQ q))
        exact R.eqv_trans (R.clampQ_eqv l1 l2) (R.eqv_trans (RE.eqvQ [R.ofQ q]
      (e1 := .add (.const 0) (.neg (.var 0)))
      (e2 := .neg (.var 0))
      (by decide +kernel)) (R.neg_respects (R.eqv_symm (clamp_self hq1 hqy2))))
      exact eqv_trans (fold_cI_alg _) (neg_respects (conj_respects (mul_respects
        (eqv_trans (wXi_conj m _) (wXi_respects m (eqv_symm hv))) (eqv_refl _))))
  have hc := cj_intI gU hG h0 hM.y2 fun u => eqv_refl _
  have htot : Eqv (rRgt ((xiHolo hM).ucs m).2 hM)
      (-conj (intI (fun t => wF Xi Xid m (vp r.x2 r.y1 r.y2 t) * I) gU h0 hM.y2) +
        intI (fun t => wF Xi Xid m (vp r.x2 r.y1 r.y2 t) * I) gU h0 hM.y2) :=
    eqv_trans hsplit (add_respects (eqv_trans hL (neg_respects (eqv_symm hc))) (eqv_refl _))
  exact R.eqv_trans htot.2 (im_neg_conj_add _)


/-- The upper half `[x₁, x₂] × [0, y₂]` of a rectangle. -/
abbrev topHalf (r : Rct) (hy0 : Q.Lt 0 r.y2) : Rct := ⟨r.x1, r.x2, 0, r.y2, r.hx, hy0⟩

theorem arctan_zero_im {x y : R} (hx : R.PosBound x) (hy : R.Eqv y (R.ofQ 0)) : R.Eqv (R.arctan (y * R.inv x hx)) (R.ofQ 0) :=
  R.eqv_trans (R.arctan_respects (R.eqv_trans (R.mul_respects hy (R.eqv_refl _))
    (RE.eqvQ [R.inv x hx] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) (by decide +kernel)))) R.arctan_zero

theorem bc_alg (n Rr T L Lb Z Zb : R) (hc : R.Eqv n (Rr + -(T + T))) (hR : R.Eqv Rr (((L + -Lb) + (Z + -Zb)) + ((L + -Lb) + (Z + -Zb))))
    (hLb : R.Eqv Lb (R.ofQ 0)) (hZb : R.Eqv Zb (R.ofQ 0)) : R.Eqv n (((L + Z) + (L + Z)) + -(T + T)) := by
  refine R.eqv_trans hc (R.add_respects (R.eqv_trans hR ?_) (R.eqv_refl _))
  refine R.eqv_trans (R.add_respects
    (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects hLb)) (R.add_respects (R.eqv_refl _) (R.neg_respects hZb)))
    (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects hLb)) (R.add_respects (R.eqv_refl _) (R.neg_respects hZb)))) ?_
  exact RE.eqvQ [L, Z] (e1 := .add (.add (.add (.var 0) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0))))
      (.add (.add (.var 0) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0)))))
    (e2 := .add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (by decide +kernel)

/-- **The zero count of the box below, from its top-right quarter**: on the symmetric rectangle `[x₁, x₂] × [−Y, Y]`
  with the right edge far out, `π n = 2(Im L₁(x₂ + iY) + arg ζ(2x₂ + 2iY)) − 2 Im T`, `T` the top side right of `¼`. -/
theorem bottom_count {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (c : Nat) (hlow : BdLowF r Xi c)
    (hc : Q.Le (Q.abs (invSucc 3)) (qn M)) (h1s : Q.Lt r.x1 (invSucc 3)) (h2 : Q.Lt (invSucc 3) r.x2)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hy : Q.Eqv (r.y1 + r.y2) 0) (hy1 : Q.Eqv r.y1 (-r.y2))
    (hy10 : Q.Lt r.y1 0) (hy0 : Q.Lt 0 r.y2) (h0 : Q.Le (Q.abs 0) (qn M))
    (hlowR : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (Xi (vp r.x2 0 r.y2 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZ : Q.Le (qn Z0) r.x2) (hσ : Q.Le (qn sig0) (r.x2 + r.x2)) :
    ∃ n : Z, Eqv (xiCount hM c) (c2pi * ofR (R.ofQ (Q.ofZ n))) ∧
      R.Eqv (R.ofQ (Q.ofZ n) * R.pi)
        ((((Lxi (ofR (R.ofQ 1)) (vp r.x2 0 r.y2 (R.ofQ r.y2))
              ⟨(vp_FD (r := topHalf r hy0) ⟨hM.x1, hM.x2, h0, hM.y2⟩ hM.x2 h14 hk (Q.le_of_lt' hy0) (Q.le_refl _)).1,
                (vp_FD (r := topHalf r hy0) ⟨hM.x1, hM.x2, h0, hM.y2⟩ hM.x2 h14 hk (Q.le_of_lt' hy0) (Q.le_refl _)).2.1⟩
              (vp_LD1 (r := topHalf r hy0) ⟨hM.x1, hM.x2, h0, hM.y2⟩ hM.x2 he (Q.le_of_lt' hy0) (Q.le_refl _)) (vp_Z hZ)).im +
            (zlogR (r := topHalf r hy0) ⟨hM.x1, hM.x2, h0, hM.y2⟩ h14 hk hσ r.y2 (Q.le_of_lt' hy0) (Q.le_refl _)).im) +
          ((Lxi (ofR (R.ofQ 1)) (vp r.x2 0 r.y2 (R.ofQ r.y2))
              ⟨(vp_FD (r := topHalf r hy0) ⟨hM.x1, hM.x2, h0, hM.y2⟩ hM.x2 h14 hk (Q.le_of_lt' hy0) (Q.le_refl _)).1,
                (vp_FD (r := topHalf r hy0) ⟨hM.x1, hM.x2, h0, hM.y2⟩ hM.x2 h14 hk (Q.le_of_lt' hy0) (Q.le_refl _)).2.1⟩
              (vp_LD1 (r := topHalf r hy0) ⟨hM.x1, hM.x2, h0, hM.y2⟩ hM.x2 he (Q.le_of_lt' hy0) (Q.le_refl _)) (vp_Z hZ)).im +
            (zlogR (r := topHalf r hy0) ⟨hM.x1, hM.x2, h0, hM.y2⟩ h14 hk hσ r.y2 (Q.le_of_lt' hy0) (Q.le_refl _)).im)) +
          -((rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc).im +
            (rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc).im)) := by
  have hMt : (topHalf r hy0).Bd M := ⟨hM.x1, hM.x2, h0, hM.y2⟩
  obtain ⟨n, hn, hcount⟩ := count_sym hM hM1 c hlow hc h1s h2 hx hy hy1
  refine ⟨n, hn, ?_⟩
  have hfold := rRgt_fold hM (2 * (2 * c + 1) + 1 + 1) hy1 hy10 hy0 h0
  have hI : Eqv (intI (fun t => wF Xi Xid (2 * (2 * c + 1) + 1 + 1) (vp r.x2 r.y1 r.y2 t) * I)
      (vp_uci ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 (Q.le_of_lt' r.hx) (Q.le_refl _) M) h0 hM.y2)
      (rRgt ((xiHolo hMt).ucs (2 * (2 * c + 1) + 1 + 1)).2 hMt) :=
    intI_congr_on _ _ h0 hM.y2 h0 hM.y2 (Q.le_of_lt' hy0) fun q hq1 hq2 => mul_respects (wXi_respects _
      ⟨R.eqv_refl _, R.eqv_trans (clamp_self (Q.le_trans (Q.le_of_lt' hy10) hq1) hq2) (R.eqv_symm (clamp_self hq1 hq2))⟩)
      (eqv_refl _)
  have hX := xi_rgt_far hMt hM1 (Nat.le_refl _) hlowR h14 hk he hZ hσ
  have h00 : R.Eqv (vp r.x2 0 r.y2 (R.ofQ 0)).im (R.ofQ 0) := clamp_self (Q.le_refl _) (Q.le_of_lt' hy0)
  have hLb := Lxi_real_im (j := 1) (S := M + M) (w := vp r.x2 0 r.y2 (R.ofQ 0))
    ⟨(vp_FD hMt hM.x2 h14 hk (Q.le_refl _) (Q.le_of_lt' hy0)).1, (vp_FD hMt hM.x2 h14 hk (Q.le_refl _) (Q.le_of_lt' hy0)).2.1⟩
    (vp_LD1 hMt hM.x2 he (Q.le_refl _) (Q.le_of_lt' hy0)) (vp_Z hZ) h00
  have hZb : R.Eqv (zlogR hMt h14 hk hσ 0 (Q.le_refl _) (Q.le_of_lt' hy0)).im (R.ofQ 0) :=
    arctan_zero_im _ (zetaC_im_real (FD_cdom (vp_FD hMt hM.x2 h14 hk (Q.le_refl _) (Q.le_of_lt' hy0)))
      (R.eqv_trans (R.add_respects h00 h00) (RE.eqvQ [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
        (by decide +kernel))))
  have hR : R.Eqv (rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM).im
      ((((dLR hMt h14 hk he hZ) + (zlogR hMt h14 hk hσ r.y2 (Q.le_of_lt' hy0) (Q.le_refl _) +
        -zlogR hMt h14 hk hσ 0 (Q.le_refl _) (Q.le_of_lt' hy0))).im) +
        ((dLR hMt h14 hk he hZ) + (zlogR hMt h14 hk hσ r.y2 (Q.le_of_lt' hy0) (Q.le_refl _) +
        -zlogR hMt h14 hk hσ 0 (Q.le_refl _) (Q.le_of_lt' hy0))).im) :=
    R.eqv_trans hfold (R.add_respects (eqv_trans hI hX).2 (eqv_trans hI hX).2)
  exact bc_alg _ _ _ _ _ _ _ hcount hR hLb hZb

end C

end TDLean.PureReal
