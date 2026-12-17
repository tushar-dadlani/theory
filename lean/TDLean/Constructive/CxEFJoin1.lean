/-
  TDLean.Constructive.CxEFJoin1 -- **EF7d-a: cutting a rectangle vertically, and the conjugate rectangle**.

  * `Cx.rint_hsplit`: `∮_{∂r} F = ∮_{∂r_L} F + ∮_{∂r_R} F` for a cut at `Re s = x` (the cut is traversed twice; the
    horizontal sides split by additivity after unclamping).
  * `Cx.rint_conj`: if `F(s̄) = conj F(s)` then **`∮_{∂r̄} F = −conj ∮_{∂r} F`** for the reflected rectangle
    `r̄ = [x₁, x₂] × [−y₂, −y₁]`: the horizontal sides are conjugated and exchanged, the vertical sides are reflected
    by `t ↦ −t` (`Cx.intI_refl`), and `conj(a)·i = −conj(a·i)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFLowBox
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem hsplit_alg (B1 B2 R Rm T1 T2 L : Cx) : Eqv ((B1 + B2) + R + -(T1 + T2) + -L) ((B1 + Rm + -T1 + -L) + (B2 + R + -T2 + -Rm)) :=
  ⟨RE.eqv [(B1).re, (B1).im, (B2).re, (B2).im, (R).re, (R).im, (T1).re, (T1).im, (T2).re, (T2).im, (L).re, (L).im, (Rm).re, (Rm).im]
      (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4)) (.neg (.add (.var 6) (.var 8)))) (.neg (.var 10))))
      (e2 := (.add (.add (.add (.add (.var 0) (.var 12)) (.neg (.var 6))) (.neg (.var 10))) (.add (.add (.add (.var 2) (.var 4)) (.neg (.var 8))) (.neg (.var 12)))))
      fun v => by qr2,
   RE.eqv [(B1).re, (B1).im, (B2).re, (B2).im, (R).re, (R).im, (T1).re, (T1).im, (T2).re, (T2).im, (L).re, (L).im, (Rm).re, (Rm).im]
      (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5)) (.neg (.add (.var 7) (.var 9)))) (.neg (.var 11))))
      (e2 := (.add (.add (.add (.add (.var 1) (.var 13)) (.neg (.var 7))) (.neg (.var 11))) (.add (.add (.add (.var 3) (.var 5)) (.neg (.var 9))) (.neg (.var 13)))))
      fun v => by qr2⟩


/-- The left part of `r`, cut at `x`. -/
def rcutL (r : Rct) (x : Q) (h : Q.Lt r.x1 x) : Rct := ⟨r.x1, x, r.y1, r.y2, h, r.hy⟩
/-- The right part of `r`, cut at `x`. -/
def rcutR (r : Rct) (x : Q) (h : Q.Lt x r.x2) : Rct := ⟨x, r.x2, r.y1, r.y2, h, r.hy⟩

theorem hp_clampq {y a b a' b' q : Q} (h1 : Q.Le a q) (h2 : Q.Le q b) (h1' : Q.Le a' q) (h2' : Q.Le q b') :
    Eqv (hp y a b (R.ofQ q)) (hp y a' b' (R.ofQ q)) :=
  ⟨R.eqv_trans (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)) (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h1') (R.ofQ_le h2'))),
    R.eqv_refl _⟩

theorem hsplit_comb {B Bl Br Ri Ri' Rm Lm T Tl Tr L L' : Cx} (eB : Eqv B (Bl + Br)) (eT : Eqv T (Tl + Tr))
    (eR : Eqv Ri Ri') (eL : Eqv L L') (eM : Eqv Lm Rm) :
    Eqv (B + Ri + -T + -L) ((Bl + Rm + -Tl + -L') + (Br + Ri' + -Tr + -Lm)) :=
  eqv_trans (add_respects (add_respects (add_respects eB eR) (neg_respects eT)) (neg_respects eL))
    (eqv_trans (hsplit_alg _ _ _ _ _ _ _) (add_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects (eqv_symm eM)))))

/-- **`∮_{∂r} F = ∮_{∂r_L} F + ∮_{∂r_R} F`** for a cut at `Re s = x`. -/
theorem rint_hsplit {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (r : Rct) {x : Q}
    (h1 : Q.Lt r.x1 x) (h2 : Q.Lt x r.x2) {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    (hxM : Q.Le (Q.abs x) (mq M)) :
    Eqv (rint F r hF hM)
      (rint F (rcutL r x h1) (UCS.mono (fun z hz => ⟨⟨hz.1.1, R.le_trans hz.1.2 (R.ofQ_le (Q.le_of_lt h2))⟩, hz.2⟩) hF)
          ⟨hM.x1, hxM, hM.y1, hM.y2⟩ +
        rint F (rcutR r x h2) (UCS.mono (fun z hz => ⟨⟨R.le_trans (R.ofQ_le (Q.le_of_lt h1)) hz.1.1, hz.1.2⟩, hz.2⟩) hF)
          ⟨hxM, hM.x2, hM.y1, hM.y2⟩) := by
  have hge : ∀ (y a b : Q), ∀ s t : R, R.Eqv s t → Eqv (F (hp y a b s)) (F (hp y a b t)) :=
    fun y a b s t h => hFe (hp_resp y a b h)
  unfold rint
  refine hsplit_comb ?_ ?_ (intI_congr _ _ _ _ _ _ fun t => eqv_refl _) (intI_congr _ _ _ _ _ _ fun t => eqv_refl _)
    (intI_congr _ _ _ _ _ _ fun t => eqv_refl _)
  · refine eqv_trans (intI_split (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) (hge r.y1 r.x1 r.x2) hM.x1 hxM hM.x2 h1 h2)
      (add_respects ?_ ?_)
    · exact intI_congr_on _ _ _ _ _ _ (Q.le_of_lt h1) fun q hq1 hq2 =>
        hFe (hp_clampq hq1 (Q.le_trans hq2 (Q.le_of_lt h2)) hq1 hq2)
    · exact intI_congr_on _ _ _ _ _ _ (Q.le_of_lt h2) fun q hq1 hq2 =>
        hFe (hp_clampq (Q.le_trans (Q.le_of_lt h1) hq1) hq2 hq1 hq2)
  · refine eqv_trans (intI_split (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) M) (hge r.y2 r.x1 r.x2) hM.x1 hxM hM.x2 h1 h2)
      (add_respects ?_ ?_)
    · exact intI_congr_on _ _ _ _ _ _ (Q.le_of_lt h1) fun q hq1 hq2 =>
        hFe (hp_clampq hq1 (Q.le_trans hq2 (Q.le_of_lt h2)) hq1 hq2)
    · exact intI_congr_on _ _ _ _ _ _ (Q.le_of_lt h2) fun q hq1 hq2 =>
        hFe (hp_clampq (Q.le_trans (Q.le_of_lt h1) hq1) hq2 hq1 hq2)


theorem q_neg_lt {a b : Q} (h : Q.Lt a b) : Q.Lt (-b) (-a) := by
  unfold Q.Lt at *; simp only [neg_num, neg_den]; rw [Int.neg_mul, Int.neg_mul]; exact Int.neg_lt_neg h

/-- **The reflected rectangle** `[x₁, x₂] × [−y₂, −y₁]`. -/
def rconj (r : Rct) : Rct := ⟨r.x1, r.x2, -r.y2, -r.y1, r.hx, q_neg_lt r.hy⟩

theorem uci_conj {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) : UCI (fun t => conj (g t)) M ω :=
  fun k x y hx hy h => R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eqv_symm (cj_sub (g x) (g y)))) (cj_norm _))
    (hg k x y hx hy h)

theorem uci_negc {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) : UCI (fun t => -conj (g t)) M ω :=
  fun k x y hx hy h => R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eqv_trans
    (show Eqv (-conj (g x) + -(-conj (g y))) (-(conj (g x) + -conj (g y))) from
      ⟨RE.eqv [(g x).re, (g y).re] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
        (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qrpr,
       RE.eqv [(g x).im, (g y).im] (e1 := .add (.neg (.neg (.var 0))) (.neg (.neg (.neg (.var 1)))))
        (e2 := .neg (.add (.neg (.var 0)) (.neg (.neg (.var 1))))) fun v => by qrpr⟩)
    (neg_respects (eqv_symm (cj_sub (g x) (g y)))))) (R.eqv_trans (norm_neg _) (cj_norm _)))
    (hg k x y hx hy h)

theorem abs0neg (x : R) : R.Eqv (R.abs (R.ofQ 0 + -x)) (R.abs x) :=
  R.eqv_trans (R.abs_respects (RE.eqv [x] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
    fun v => by qrpr)) (R.abs_neg_eqv x)

theorem uci_refl0 {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω) :
    UCI (fun x => g (R.ofQ 0 + -x)) M ω :=
  fun k x y hx hy h => hg k _ _ (R.le_of_eqv_of_le (abs0neg x) hx) (R.le_of_eqv_of_le (abs0neg y) hy)
    (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
      (e1 := .add (.add (.const 0) (.neg (.var 0))) (.neg (.add (.const 0) (.neg (.var 1)))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qrpr)) (R.abs_neg_eqv _)) h)

theorem intI_refl0 {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω)
    (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) {a b : Q} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (ha' : Q.Le (Q.abs (0 - b)) (mq M)) (hb' : Q.Le (Q.abs (0 - a)) (mq M)) :
    Eqv (intI (fun x => g (R.ofQ 0 + -x)) (uci_refl0 hg) ha hb) (intI g hg ha' hb') :=
  intI_refl 0 hg (uci_refl0 hg) hge hab ha hb ha' hb'

theorem intI_conj {g : R → Cx} {M : Nat} {ω ω' : Nat → Nat} (hg : UCI g M ω) (h : UCI (fun t => conj (g t)) M ω')
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    Eqv (intI (fun t => conj (g t)) h ha hb) (conj (intI g hg ha hb)) :=
  intI_of_spec h ha hb (R.integral_spec (reUCI hg) ha hb) (R.IsIntegralOn_neg (R.integral_spec (imUCI hg) ha hb))

theorem intI_negc {g : R → Cx} {M : Nat} {ω ω' : Nat → Nat} (hg : UCI g M ω) (h : UCI (fun t => -conj (g t)) M ω')
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    Eqv (intI (fun t => -conj (g t)) h ha hb) (-conj (intI g hg ha hb)) :=
  eqv_trans (intI_neg (uci_conj hg) h ha hb) (neg_respects (intI_conj hg (uci_conj hg) ha hb))

theorem cjI_alg (a : Cx) : Eqv (conj a * cI) (-conj (a * cI)) :=
  ⟨RE.eqv [a.re, a.im] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.neg (.var 1)) (.const 1))))
      (e2 := .neg (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 1))))) fun v => by qrpr,
    RE.eqv [a.re, a.im] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.neg (.var 1)) (.const 0)))
      (e2 := .neg (.neg (.add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))))) fun v => by qrpr⟩

theorem conj4_alg (B Ri T L : Cx) : Eqv (conj T + -conj Ri + -conj B + -(-conj L)) (-conj (B + Ri + -T + -L)) :=
  ⟨RE.eqv [B.re, Ri.re, T.re, L.re]
      (e1 := .add (.add (.add (.var 2) (.neg (.var 1))) (.neg (.var 0))) (.neg (.neg (.var 3))))
      (e2 := .neg (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))) fun v => by qrpr,
    RE.eqv [B.im, Ri.im, T.im, L.im]
      (e1 := .add (.add (.add (.neg (.var 2)) (.neg (.neg (.var 1)))) (.neg (.neg (.var 0)))) (.neg (.neg (.neg (.var 3)))))
      (e2 := .neg (.neg (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3))))) fun v => by qrpr⟩

theorem hp_conj (y a b : Q) (t : R) : Eqv (hp (-y) a b t) (conj (hp y a b t)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const (-y)) (e2 := .neg (.const y)) fun _ => Q.eqv_refl _⟩

theorem vp_conj_refl {x y1 y2 q : Q} (h1 : Q.Le y1 q) (h2 : Q.Le q y2) :
    Eqv (vp x (-y2) (-y1) (R.ofQ 0 + -R.ofQ q)) (conj (vp x y1 y2 (R.ofQ q))) := by
  refine ⟨R.eqv_refl _, ?_⟩
  have e0 : R.Eqv (R.ofQ 0 + -R.ofQ q) (R.ofQ (-q)) :=
    RE.eqv [] (e1 := .add (.const 0) (.neg (.const q))) (e2 := .const (-q)) fun v => by qrpr
  have l1 : R.Le (R.ofQ (-y2)) (R.ofQ 0 + -R.ofQ q) := R.le_trans (R.ofQ_le (Q.neg_le_neg' h2)) (R.le_of_eqv (R.eqv_symm e0))
  have l2 : R.Le (R.ofQ 0 + -R.ofQ q) (R.ofQ (-y1)) := R.le_trans (R.le_of_eqv e0) (R.ofQ_le (Q.neg_le_neg' h1))
  exact R.eqv_trans (R.clampQ_eqv l1 l2) (R.eqv_trans (RE.eqv [] (e1 := .add (.const 0) (.neg (.const q)))
    (e2 := .neg (.const q)) fun v => by qrpr) (R.neg_respects (R.eqv_symm (R.clampQ_eqv (R.ofQ_le h1) (R.ofQ_le h2)))))

/-- **`∮` over the reflected rectangle** of a function with `F(s̄) = conj F(s)`. -/
theorem rint_conj {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (r : Rct) (hFc : ∀ s, r.In s → Eqv (F (conj s)) (conj (F s))) {ω ω' : Nat → Nat} (hF : UCS r.In F ω)
    (hF' : UCS (rconj r).In F ω') {M : Nat} (hM : r.Bd M) (hM' : (rconj r).Bd M) :
    Eqv (rint F (rconj r) hF' hM') (-conj (rint F r hF hM)) := by
  have hge : ∀ (x a b : Q), ∀ s t : R, R.Eqv s t → Eqv (F (vp x a b s) * cI) (F (vp x a b t) * cI) :=
    fun x a b s t h => mul_respects (hFe (vp_resp x a b h)) (eqv_refl _)
  have hab : Q.Le r.y1 r.y2 := Q.le_of_lt r.hy
  have e2 : Q.Eqv (-r.y2) (0 - r.y2) := by unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  have e1 : Q.Eqv (-r.y1) (0 - r.y1) := by unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  have ha' : Q.Le (Q.abs (0 - r.y2)) (mq M) := Q.le_of_eqv_of_le (Q.abs_respects e2) hM'.y1
  have hb' : Q.Le (Q.abs (0 - r.y1)) (mq M) := Q.le_of_eqv_of_le (Q.abs_respects e1) hM'.y2
  have uR := vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M
  have uL := vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M
  have uB := hp_uci hF (Q.le_refl _) hab M
  have uT := hp_uci hF hab (Q.le_refl _) M
  have uR' := vp_uci hF' (Q.le_of_lt (rconj r).hx) (Q.le_refl _) M
  have uL' := vp_uci hF' (Q.le_refl _) (Q.le_of_lt (rconj r).hx) M
  have vert : ∀ (x : Q) (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2),
      Eqv (intI (fun t => F (vp x (-r.y2) (-r.y1) t) * cI) (vp_uci hF' (r := rconj r) hx1 hx2 M) hM'.y1 hM'.y2)
        (-conj (intI (fun t => F (vp x r.y1 r.y2 t) * cI) (vp_uci hF hx1 hx2 M) hM.y1 hM.y2)) := by
    intro x hx1 hx2
    have u := vp_uci hF hx1 hx2 M
    have u' := vp_uci hF' (r := rconj r) hx1 hx2 M
    refine eqv_trans (intI_endpoints u' u' (hge x (-r.y2) (-r.y1)) e2 e1 hM'.y1 hM'.y2 ha' hb') ?_
    refine eqv_trans (eqv_symm (intI_refl0 u' (hge x (-r.y2) (-r.y1)) hab hM.y1 hM.y2 ha' hb')) ?_
    refine eqv_trans (intI_congr_on _ (uci_negc u) _ _ hM.y1 hM.y2 hab fun q hq1 hq2 =>
      eqv_trans (mul_respects (eqv_trans (hFe (vp_conj_refl hq1 hq2)) (hFc _ (vp_in r hx1 hx2 (R.ofQ q))))
        (eqv_refl cI)) (cjI_alg _)) ?_
    exact intI_negc u (uci_negc u) hM.y1 hM.y2
  unfold rint
  refine eqv_trans (add_respects (add_respects (add_respects ?_ (vert r.x2 (Q.le_of_lt r.hx) (Q.le_refl _)))
    (neg_respects ?_)) (neg_respects (vert r.x1 (Q.le_refl _) (Q.le_of_lt r.hx)))) (conj4_alg _ _ _ _)
  · exact eqv_trans (intI_congr _ (uci_conj uT) _ _ hM.x1 hM.x2 fun t =>
      eqv_trans (hFe (hp_conj r.y2 r.x1 r.x2 t)) (hFc _ (hp_in r hab (Q.le_refl _) t))) (intI_conj uT (uci_conj uT) hM.x1 hM.x2)
  · exact eqv_trans (intI_congr _ (uci_conj uB) _ _ hM.x1 hM.x2 fun t =>
      eqv_trans (hFe (hp_conj r.y1 r.x1 r.x2 t)) (hFc _ (hp_in r (Q.le_refl _) hab t))) (intI_conj uB (uci_conj uB) hM.x1 hM.x2)

end Cx

end TDLean.Constructive
