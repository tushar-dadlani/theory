/-
  TDLean.PureReal.CWindVal308 -- **H171: the winding number of a rectangle around a point, `1` inside and `0`
  outside, with no axioms at all** (the parts of `TDLean.Constructive.CxWindVal` the height-308 chain uses):
  rational centres give `∮_{∂r} dz/(z − q) = 2πi` inside with a margin (`C.wint_ctr_in`, from the Cauchy integral
  formula with `F = 1`) and `0` outside (`C.wint_ctr_out`); for a real centre `w` away from `∂r` (`C.BdFar`) a
  rational approximant decides inside / outside with a margin, and integrality (`C.wint_int`, `C.int_close`) with the
  Lipschitz bound in the centre give **`∮_{∂r} dz/(z − w) = 2πik`, `k = 1` inside, `k = 0` outside** (`C.wpt`, a
  definition: `k` is computed). Integers are the tower's `Z`.

  Guards: `TDLean/Audit/PureRealWave211.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFactor308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem ucs_congr' {D : C → Prop} {F G : C → C} {ω : Nat → Nat} (h : UCS D F ω) (e : ∀ z, Eqv (F z) (G z)) :
    UCS D G ω :=
  fun k z w hz hw hzw => R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm (e z)) (neg_respects (eqv_symm (e w)))))
    (h k z w hz hw hzw)

theorem wv_re1 (a p : Q) : Q.Eqv (a + -p) ((a + -p) + -0) := by pring

theorem pbox_shift {px py : Q} {B : Nat} {z : C} (h : PBox 0 0 B (z + -ctr px py)) : PBox px py B z :=
  ⟨R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [z.re] (e1 := .add (.var 0) (.neg (.const px)))
      (e2 := .add (.add (.var 0) (.neg (.const px))) (.neg (.const 0))) fun v => wv_re1 (v 0) px))) h.1,
   R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.const py)))
      (e2 := .add (.add (.var 0) (.neg (.const py))) (.neg (.const 0))) fun v => wv_re1 (v 0) py))) h.2⟩

theorem kern1_ucs {r : Rct} {px py : Q} {B : Nat} (m : Nat) (hb : ∀ z, r.In z → PBox 0 0 B (z + -ctr px py)) :
    UCS r.In (fun z => ofR (R.ofQ 1) * kern px py m z) (fun k => kL m B * (k + 1)) :=
  ucs_congr' (fun k z w hz hw h => kern_ucs px py m B k z w (pbox_shift (hb z hz)) (pbox_shift (hb w hw)) h)
    fun z => eqv_symm (one_mul_eqv' _)

/-- **Inside**: `∮_{∂r} dz/(z − q) = 2πi` for a rational `q` with margin `1/(E₀+1)`. -/
theorem wint_ctr_in {r : Rct} {px py : Q} {E0 B Cb M : Nat} (hpx : Q.Le (Q.abs px) (qn Cb))
    (hpy : Q.Le (Q.abs py) (qn Cb)) (hM : r.Bd M) (hM1 : 1 ≤ M) (hb : ∀ z, r.In z → PBox 0 0 B (z + -ctr px py))
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2) :
    Eqv (rint (wkn (ctr px py) (E0 + 1)) r (wkn_ucs _ _ hb) hM) c2pi := by
  have e := rect_cif (F := fun _ => ofR (R.ofQ 1)) (fun _ => eqv_refl _) (ucs_const r.In _) (const_hasDerivOnD r.In _)
    (fun _ _ => one_le_mq1) (fun _ _ => zero_le_mq0) hM1 hpx hpy r (fun _ h => h) hM (fun z hz => pbox_shift (hb z hz))
    hx1 hx2 hy1 hy2 (kern1_ucs (E0 + 1) hb)
  exact eqv_trans (rint_congr _ _ _ _ fun z _ => eqv_trans (wkn_ctr px py _ z) (eqv_symm (one_mul_eqv' _)))
    (eqv_trans e (mul_one_eqv _))

/-- **Outside**: `∮_{∂r} dz/(z − q) = 0` for a rational `q` far from all of `r`. -/
theorem wint_ctr_out {r : Rct} {px py : Q} {E E0 B M : Nat} (hE : E ≤ E0) (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hb : ∀ z, r.In z → PBox 0 0 B (z + -ctr px py)) (hfar : ∀ z, r.In z → Far px py E z) :
    Eqv (rint (wkn (ctr px py) (E0 + 1)) r (wkn_ucs _ _ hb) hM) (ofR (R.ofQ 0)) := by
  have e := far_zero (F := fun _ => ofR (R.ofQ 1)) (r0 := r) (fun _ => eqv_refl _) (const_hasDerivOnD r.In _)
    (fun _ _ => one_le_mq1) (fun _ _ => zero_le_mq0) hM1 hE r (fun _ h => h) hfar (kern1_ucs (E0 + 1) hb) hM
  exact eqv_trans (rint_congr _ _ _ _ fun z _ => eqv_trans (wkn_ctr px py _ z) (eqv_symm (one_mul_eqv' _))) e

/-! ## Rational helpers -/

/-- The rational clamp of `q` to `[lo, hi]`. -/
def Q.clampR (lo hi q : Q) : Q := if Q.Le q lo then lo else if Q.Le hi q then hi else q

theorem wv_re2 (q ρ : Q) : Q.Eqv (q + -ρ + ρ) q := by pring

theorem Q.sub_le_nn {q ρ : Q} (h : Q.Le 0 ρ) : Q.Le (q + -ρ) q :=
  Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right h) (wv_re2 q ρ)

theorem Q.clampR_in {lo hi q : Q} (h : Q.Le lo hi) : Q.Le lo (Q.clampR lo hi q) ∧ Q.Le (Q.clampR lo hi q) hi := by
  unfold Q.clampR; split
  · exact ⟨Q.le_refl _, h⟩
  · split
    · exact ⟨h, Q.le_refl _⟩
    · rename_i h1 h2; exact ⟨Q.le_of_lt (Q.lt_of_not_le h1), Q.le_of_lt (Q.lt_of_not_le h2)⟩

theorem Q.clampR_near {lo hi q ρ : Q} (hρ : Q.Le 0 ρ) (h1 : Q.Le lo (q + ρ)) (h2 : Q.Le (q + -ρ) hi) :
    Q.Le (q + -ρ) (Q.clampR lo hi q) ∧ Q.Le (Q.clampR lo hi q) (q + ρ) := by
  unfold Q.clampR; split
  · rename_i h; exact ⟨Q.le_trans (Q.sub_le_nn hρ) h, h1⟩
  · split
    · rename_i _ h; exact ⟨h2, Q.le_trans h (Q.le_add_of_nonneg_right hρ)⟩
    · exact ⟨Q.sub_le_nn hρ, Q.le_add_of_nonneg_right hρ⟩

theorem wv_re3 (q ρ ε : Q) : Q.Eqv (q + ρ + -(q + -ε)) (ρ + ε) := by pring
theorem wv_re4 (e x : Q) : Q.Eqv (-(e + -x)) (x + -e) := by pring
theorem wv_re5 (q ε ρ : Q) : Q.Eqv (q + ε + -(q + -ρ)) (ρ + ε) := by pring

/-- A real `x` within `ε` of `q`, and `e` within `ρ` of `q`: `|e − x| ≤ ρ + ε`. -/
theorem edge_close {x : R} {q e ρ ε : Q} (h1 : Q.Le (q + -ρ) e) (h2 : Q.Le e (q + ρ))
    (hx1 : R.Le (R.ofQ q + -R.ofQ ε) x) (hx2 : R.Le x (R.ofQ q + R.ofQ ε)) :
    R.Le (R.abs (R.ofQ e + -x)) (R.ofQ (ρ + ε)) :=
  R.abs_le_of_both'
    (R.le_trans (R.add_le_add (R.ofQ_le h2) (R.neg_le_neg hx1)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (q + ρ)) (.neg (.add (.const q) (.neg (.const ε))))) (e2 := .const (ρ + ε)) fun _ => wv_re3 q ρ ε)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.const e) (.neg (.var 0)))) (e2 := .add (.var 0) (.neg (.const e)))
      fun v => wv_re4 e (v 0))) (R.le_trans (R.add_le_add hx2 (R.neg_le_neg (R.ofQ_le h1))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const q) (.const ε)) (.neg (.const (q + -ρ)))) (e2 := .const (ρ + ε)) fun _ => wv_re5 q ε ρ))))

theorem wv_re6 (a : Q) : Q.Eqv (a + -0) a := by pring

/-- A point within `e < 1/(E+1)` in both coordinates is not far. -/
theorem far_contra {u : C} {E : Nat} (hf : Far 0 0 E u) {e : Q} (hre : R.Le (R.abs u.re) (R.ofQ e))
    (him : R.Le (R.abs u.im) (R.ofQ e)) (he : Q.Lt e (invSucc E)) : False := by
  have k : ∀ a : R, R.Le (R.abs a) (R.ofQ e) → R.Le (R.ofQ (invSucc E)) (R.abs (a + -R.ofQ 0)) → False := fun a ha h =>
    Q.lt_irrefl _ (Q.lt_of_lt_of_le he (R.le_of_ofQ_le (R.le_trans h (R.le_trans (R.le_of_eqv (R.abs_respects
      (RE.eqv [a] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => wv_re6 (v 0)))) ha))))
  rcases hf with h | h
  · exact k _ hre h
  · exact k _ him h

/-! ## Approximation lemmas -/

theorem wv_re7 (q ε : Q) : Q.Eqv (q + ε + -q) ε := by pring
theorem wv_re8 (x q : Q) : Q.Eqv (-(x + -q)) (q + -x) := by pring
theorem wv_re9 (q ε : Q) : Q.Eqv (q + -(q + -ε)) ε := by pring

theorem near_abs {x : R} {q ε : Q} (h1 : R.Le (R.ofQ q + -R.ofQ ε) x) (h2 : R.Le x (R.ofQ q + R.ofQ ε)) :
    R.Le (R.abs (x + -R.ofQ q)) (R.ofQ ε) :=
  R.abs_le_of_both' (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const q) (.const ε)) (.neg (.const q))) (e2 := .const ε) fun _ => wv_re7 q ε)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const q)))) (e2 := .add (.const q) (.neg (.var 0)))
      fun v => wv_re8 (v 0) q)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const q) (.neg (.add (.const q) (.neg (.const ε))))) (e2 := .const ε) fun _ => wv_re9 q ε))))

theorem wv_re10 (z w q : Q) : Q.Eqv (z + -q + -0) (((z + -w) + -0) + (w + -q)) := by pring
theorem wv_re11 (B : Nat) : Q.Eqv (qn B + 1) (qn (B + 1)) := by pring

theorem pbox_q {z w : C} {B : Nat} {qx qy ε : Q} (hz : PBox 0 0 B (z + -w))
    (hre : R.Le (R.abs (w.re + -R.ofQ qx)) (R.ofQ ε)) (him : R.Le (R.abs (w.im + -R.ofQ qy)) (R.ofQ ε))
    (hε : Q.Le ε 1) : PBox 0 0 (B + 1) (z + -ctr qx qy) :=
  ⟨R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [z.re, w.re] (e1 := .add (.add (.var 0) (.neg (.const qx))) (.neg (.const 0)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const 0))) (.add (.var 1) (.neg (.const qx))))
        fun v => wv_re10 (v 0) (v 1) qx)))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hz.1 (R.le_trans hre (R.ofQ_le hε)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qn B)) (.const 1)) (e2 := .const (qn (B + 1))) fun _ => wv_re11 B)))),
   R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [z.im, w.im] (e1 := .add (.add (.var 0) (.neg (.const qy))) (.neg (.const 0)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const 0))) (.add (.var 1) (.neg (.const qy))))
        fun v => wv_re10 (v 0) (v 1) qy)))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hz.2 (R.le_trans him (R.ofQ_le hε)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qn B)) (.const 1)) (e2 := .const (qn (B + 1))) fun _ => wv_re11 B))))⟩

theorem pbox_succ {u : C} {B : Nat} (h : PBox 0 0 B u) : PBox 0 0 (B + 1) u :=
  ⟨R.le_trans h.1 (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_succ B)))),
   R.le_trans h.2 (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_succ B))))⟩

theorem ctr_near {w : C} {qx qy ε : Q} (hre : R.Le (R.abs (w.re + -R.ofQ qx)) (R.ofQ ε))
    (him : R.Le (R.abs (w.im + -R.ofQ qy)) (R.ofQ ε)) : R.Le (n1 (ctr qx qy + -w)) (R.ofQ (ε + ε)) := by
  change R.Le (R.abs (R.ofQ qx + -w.re) + R.abs (R.ofQ qy + -w.im)) _
  exact R.le_trans (R.add_le_add
    (R.le_trans (R.le_of_eqv (RE.eqv [w.re] (e1 := .abs (.add (.const qx) (.neg (.var 0))))
      (e2 := .abs (.add (.var 0) (.neg (.const qx)))) fun v => Q.abs_sub_commP qx (v 0))) hre)
    (R.le_trans (R.le_of_eqv (RE.eqv [w.im] (e1 := .abs (.add (.const qy) (.neg (.var 0))))
      (e2 := .abs (.add (.var 0) (.neg (.const qy)))) fun v => Q.abs_sub_commP qy (v 0))) him))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const ε) (.const ε)) (e2 := .const (ε + ε)) fun _ => Q.eqv_refl' _))

theorem eps2_nonneg (N : Nat) : Q.Le 0 (invSucc N + invSucc N) := Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)

theorem wv_lip_re (K M N : Nat) :
    Q.Eqv (qn (32 * K * M) * invSucc N) (qn 4 * (qn K * (invSucc N + invSucc N)) * ((qn M + qn M) + (qn M + qn M))) := by
  pring

/-- The Lipschitz bound is at most `1`. -/
theorem lip_le_one {r : Rct} {M K N : Nat} (hM : r.Bd M) (hN : 32 * K * M ≤ N) :
    Q.Le (qn 4 * (qn K * (invSucc N + invSucc N)) * (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1))) 1 := by
  have hx : Q.Le (Q.abs (r.x2 - r.x1)) (qn M + qn M) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hM.x2 (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_neg _)) hM.x1))
  have hy : Q.Le (Q.abs (r.y2 - r.y1)) (qn M + qn M) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hM.y2 (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_neg _)) hM.y1))
  have hC : Q.Le 0 (qn 4 * (qn K * (invSucc N + invSucc N))) :=
    qmul_nn (Q.ofNat_nonneg _) (qmul_nn (Q.ofNat_nonneg _) (eps2_nonneg N))
  have hP : Q.Le 0 (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)) := Q.add_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _)
  exact Q.le_trans (Q.mul_le_mul hC (Q.le_refl _) hP (Q.add_le_add hx hy)) (Q.le_of_eqv_of_le (wv_lip_re K M N) (wq_small hN))

theorem wv_re12 (q ρ : Q) : Q.Eqv (q + ρ) (q + ρ) := Q.eqv_refl' _

theorem in_of {x : R} {q a b ρ ε : Q} (ha : Q.Lt a (q + -ρ)) (hb : Q.Lt (q + ρ) b) (hερ : Q.Le ε ρ)
    (h1 : R.Le (R.ofQ q + -R.ofQ ε) x) (h2 : R.Le x (R.ofQ q + R.ofQ ε)) : R.Le (R.ofQ a) x ∧ R.Le x (R.ofQ b) :=
  ⟨R.le_trans (R.ofQ_le (Q.le_of_lt ha)) (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans
      (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hερ))) h1)),
   R.le_trans h2 (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le hερ)) (R.le_trans (R.le_of_eqv (RE.eqv []
     (e1 := .add (.const q) (.const ρ)) (e2 := .const (q + ρ)) fun _ => Q.eqv_refl' _)) (R.ofQ_le (Q.le_of_lt hb))))⟩

theorem out_lo {x : R} {q a ρ ε : Q} (h : Q.Lt (q + ρ) a) (hερ : Q.Le ε ρ) (h2 : R.Le x (R.ofQ q + R.ofQ ε))
    (hin : R.Le (R.ofQ a) x) : False :=
  Q.lt_irrefl _ (Q.lt_of_lt_of_le h (R.le_of_ofQ_le (R.le_trans hin (R.le_trans h2 (R.le_trans
    (R.add_le_add (R.le_refl _) (R.ofQ_le hερ)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const q) (.const ρ))
      (e2 := .const (q + ρ)) fun _ => Q.eqv_refl' _)))))))

theorem out_hi {x : R} {q b ρ ε : Q} (h : Q.Lt b (q + -ρ)) (hερ : Q.Le ε ρ) (h1 : R.Le (R.ofQ q + -R.ofQ ε) x)
    (hin : R.Le x (R.ofQ b)) : False :=
  Q.lt_irrefl _ (Q.lt_of_lt_of_le h (R.le_of_ofQ_le (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans
    (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hερ))) (R.le_trans h1 hin)))))

theorem wv_re13 (q ρ : Q) : Q.Eqv ρ (q + ρ + -q) := by pring
theorem wv_re14 (q ρ : Q) : Q.Eqv ρ (q + -(q + -ρ)) := by pring
theorem wv_re15 (q x : Q) : Q.Eqv (q + -x) (-(x + -q)) := by pring

theorem far_lo {x : R} {q a ρ : Q} (h : Q.Le (q + ρ) a) (hx : R.Le (R.ofQ a) x) :
    R.Le (R.ofQ ρ) (R.abs (x + -R.ofQ q)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ρ) (e2 := .add (.const (q + ρ)) (.neg (.const q))) fun _ => wv_re13 q ρ))
    (R.le_trans (R.add_le_add (R.le_trans (R.ofQ_le h) hx) (R.le_refl _)) (R.le_abs_self' _))

theorem far_hi {x : R} {q a ρ : Q} (h : Q.Le a (q + -ρ)) (hx : R.Le x (R.ofQ a)) :
    R.Le (R.ofQ ρ) (R.abs (x + -R.ofQ q)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ρ) (e2 := .add (.const q) (.neg (.const (q + -ρ)))) fun _ => wv_re14 q ρ))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans hx (R.ofQ_le h))))
      (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .add (.const q) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.const q))))
        fun v => wv_re15 q (v 0))) (R.neg_le_abs _)))

/-- A vertical side near the approximant contradicts `BdFar`. -/
theorem edge_v {w : C} {E : Nat} {x lo hi qx qy ρ ε : Q} (hlh : Q.Le lo hi) (hρ : Q.Le 0 ρ)
    (hf : ∀ t, Far 0 0 E (vp x lo hi t + -w)) (h1 : Q.Le (qx + -ρ) x) (h2 : Q.Le x (qx + ρ))
    (k1 : Q.Le lo (qy + ρ)) (k2 : Q.Le (qy + -ρ) hi)
    (hx1 : R.Le (R.ofQ qx + -R.ofQ ε) w.re) (hx2 : R.Le w.re (R.ofQ qx + R.ofQ ε))
    (hy1 : R.Le (R.ofQ qy + -R.ofQ ε) w.im) (hy2 : R.Le w.im (R.ofQ qy + R.ofQ ε))
    (he : Q.Lt (ρ + ε) (invSucc E)) : False :=
  have cin := Q.clampR_in (q := qy) hlh
  have cn := Q.clampR_near hρ k1 k2
  far_contra (hf (R.ofQ (Q.clampR lo hi qy))) (edge_close h1 h2 hx1 hx2)
    (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (clamp_self cin.1 cin.2) (R.eqv_refl _))))
      (edge_close cn.1 cn.2 hy1 hy2)) he

/-- A horizontal side near the approximant contradicts `BdFar`. -/
theorem edge_h {w : C} {E : Nat} {y lo hi qx qy ρ ε : Q} (hlh : Q.Le lo hi) (hρ : Q.Le 0 ρ)
    (hf : ∀ t, Far 0 0 E (hp y lo hi t + -w)) (h1 : Q.Le (qy + -ρ) y) (h2 : Q.Le y (qy + ρ))
    (k1 : Q.Le lo (qx + ρ)) (k2 : Q.Le (qx + -ρ) hi)
    (hx1 : R.Le (R.ofQ qx + -R.ofQ ε) w.re) (hx2 : R.Le w.re (R.ofQ qx + R.ofQ ε))
    (hy1 : R.Le (R.ofQ qy + -R.ofQ ε) w.im) (hy2 : R.Le w.im (R.ofQ qy + R.ofQ ε))
    (he : Q.Lt (ρ + ε) (invSucc E)) : False :=
  have cin := Q.clampR_in (q := qx) hlh
  have cn := Q.clampR_near hρ k1 k2
  far_contra (hf (R.ofQ (Q.clampR lo hi qx)))
    (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects (clamp_self cin.1 cin.2) (R.eqv_refl _))))
      (edge_close cn.1 cn.2 hx1 hx2)) (edge_close h1 h2 hy1 hy2) he

theorem ofR_mq1 : Eqv (ofR (R.ofQ (qn 1))) (ofR (R.ofQ 1)) :=
  ⟨R.ofQ_eqv (by decide), R.eqv_refl (R.ofQ 0)⟩

theorem ofR_mq0 : Eqv (ofR (R.ofQ (qn 0))) (ofR (R.ofQ 0)) :=
  ⟨R.ofQ_eqv (by decide), R.eqv_refl (R.ofQ 0)⟩

theorem c2pi_one : Eqv c2pi (c2pi * ofR (R.ofQ (qn 1))) :=
  eqv_symm (eqv_trans (mul_respects (eqv_refl c2pi) ofR_mq1) (mul_one_eqv c2pi))

theorem c2pi_zero : Eqv (ofR (R.ofQ 0)) (c2pi * ofR (R.ofQ (qn 0))) :=
  eqv_symm (eqv_trans (mul_respects (eqv_refl c2pi) ofR_mq0) (fc6 c2pi))

/-! ## The winding number around a real point -/

/-- The kernel index `E' = 4E + 3`; the margin `ρ = 1/(E'+1)`. -/
abbrev wE (E : Nat) : Nat := 2 * (2 * E + 1) + 1
/-- The approximation index. -/
def wNN (E B M : Nat) : Nat := 32 * kL (wE E + 1) (B + 1) * M + wE E

theorem wNN_ge (E B M : Nat) : wE E ≤ wNN E B M := by unfold wNN; exact Nat.le_add_left _ _
theorem wNN_lip (E B M : Nat) : 32 * kL (wE E + 1) (B + 1) * M ≤ wNN E B M := by unfold wNN; exact Nat.le_add_right _ _

theorem le_two_mul : ∀ E : Nat, E ≤ 2 * E
  | 0 => Nat.le_refl 0
  | E + 1 => Nat.succ_le_succ (Nat.le_trans (le_two_mul E) (Nat.le_succ _))

theorem wE_ge (E : Nat) : E ≤ wE E :=
  Nat.le_succ_of_le (Nat.le_trans (Nat.le_succ_of_le (le_two_mul E)) (le_two_mul (2 * E + 1)))

theorem wbw {r : Rct} {w : C} {B : Nat} (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) :
    ∀ z, r.In z → PBox 0 0 (B + 1) (z + -w) := fun z hz => pbox_succ (hb z hz)

theorem w_ερ (E B M : Nat) : Q.Le (invSucc (wNN E B M)) (invSucc (wE E)) := Q.invSucc_anti (wNN_ge E B M)

theorem w_he (E B M : Nat) : Q.Lt (invSucc (wE E) + invSucc (wNN E B M)) (invSucc E) := by
  have h1 : Q.Le (invSucc (wE E) + invSucc (wNN E B M)) (invSucc (2 * E + 1)) :=
    Q.le_trans (Q.add_le_add (Q.le_refl _) (w_ερ E B M))
      (Q.le_of_eqv' (Q.invSucc_double (2 * E + 1)))
  have h2 : Q.Lt (invSucc (2 * E + 1)) (invSucc E) :=
    Q.lt_of_lt_of_le (Q.invSucc_lt_double (2 * E + 1)) (Q.le_of_eqv' (Q.invSucc_double E))
  exact Q.lt_of_le_of_lt h1 h2

theorem wbq {r : Rct} {w : C} {E B : Nat} (M : Nat) (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) :
    ∀ z, r.In z → PBox 0 0 (B + 1) (z + -ctr (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M))) :=
  fun z hz => pbox_q (hb z hz) (near_abs (R.lower_seq _ _) (R.upper_seq _ _)) (near_abs (R.lower_seq _ _) (R.upper_seq _ _))
    (Q.invSucc_le_one _)

/-- Comparison with the rational centre: equal values `2πij`. -/
theorem wpt_close {r : Rct} {w : C} {E B M : Nat} (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) (hM : r.Bd M)
    (hM1 : 1 ≤ M) (hfar : BdFar r E w) {j : Z}
    (hq : Eqv (rint (wkn (ctr (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M))) (wE E + 1)) r
      (wkn_ucs _ _ (wbq (E := E) M hb)) hM) (c2pi * ofR (R.ofQ (Q.ofZ j)))) :
    Eqv (rint (wkn w (wE E + 1)) r (wkn_ucs w (wE E + 1) (wbw hb)) hM) (c2pi * ofR (R.ofQ (Q.ofZ j))) := by
  obtain ⟨n, hn⟩ := wint_int (E := E) (E' := wE E) (wE_ge E) (wbw hb) hM hM1 hfar
  have hlip := wint_lip (m := wE E + 1) (wbw hb) (wbq (E := E) M hb) hM (eps2_nonneg (wNN E B M))
    (ctr_near (near_abs (R.lower_seq _ _) (R.upper_seq _ _)) (near_abs (R.lower_seq _ _) (R.upper_seq _ _)))
  have h1 := R.le_trans hlip (R.ofQ_le (lip_le_one (K := kL (wE E + 1) (B + 1)) hM (wNN_lip E B M)))
  have e := int_close (R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm hn) (neg_respects (eqv_symm hq)))) h1)
  exact eqv_trans hn (wint_eqv e)

theorem abs_between {a q b : Q} {M : Nat} (h1 : Q.Le a q) (h2 : Q.Le q b) (ha : Q.Le (Q.abs a) (qn M))
    (hb : Q.Le (Q.abs b) (qn M)) : Q.Le (Q.abs q) (qn M) :=
  R.le_of_ofQ_le (R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv q))) (R.abs_le_of_both'
    (R.le_trans (R.ofQ_le h2) (R.le_trans (R.le_abs_self' _) (R.abs_ofQ_le hb)))
    (R.le_trans (R.neg_le_neg (R.ofQ_le h1)) (R.le_trans (R.neg_le_abs _) (R.abs_ofQ_le ha)))))

/-- The approximant is inside with margin `ρ`. -/
abbrev WIn (r : Rct) (qx qy ρ : Q) : Prop :=
  (Q.Lt r.x1 (qx + -ρ) ∧ Q.Lt (qx + ρ) r.x2) ∧ (Q.Lt r.y1 (qy + -ρ) ∧ Q.Lt (qy + ρ) r.y2)
/-- The approximant is outside with margin `ρ`. -/
abbrev WOut (r : Rct) (qx qy ρ : Q) : Prop :=
  Q.Lt (qx + ρ) r.x1 ∨ Q.Lt r.x2 (qx + -ρ) ∨ Q.Lt (qy + ρ) r.y1 ∨ Q.Lt r.y2 (qy + -ρ)

section Pt
variable {r : Rct} {w : C} {E B M : Nat} (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) (hM : r.Bd M) (hM1 : 1 ≤ M)
  (hfar : BdFar r E w)
include hb hM1 hfar

theorem wpt_in (hI : WIn r (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (invSucc (wE E))) :
    Eqv (rint (wkn w (wE E + 1)) r (wkn_ucs w (wE E + 1) (wbw hb)) hM) (c2pi * ofR (R.ofQ (qn 1))) ∧ r.In w := by
  have hρ0 := Q.invSucc_nonneg (wE E)
  have hqx := abs_between (Q.le_of_lt (Q.lt_of_lt_of_le hI.1.1 (Q.sub_le_nn hρ0)))
    (Q.le_of_lt (Q.lt_of_le_of_lt (Q.le_add_of_nonneg_right hρ0) hI.1.2)) hM.x1 hM.x2
  have hqy := abs_between (Q.le_of_lt (Q.lt_of_lt_of_le hI.2.1 (Q.sub_le_nn hρ0)))
    (Q.le_of_lt (Q.lt_of_le_of_lt (Q.le_add_of_nonneg_right hρ0) hI.2.2)) hM.y1 hM.y2
  have hq := eqv_trans (wint_ctr_in (E0 := wE E) hqx hqy hM hM1 (wbq (E := E) M hb) hI.1.1 hI.1.2 hI.2.1 hI.2.2) c2pi_one
  exact ⟨wpt_close hb hM hM1 hfar (j := Z.ofNat 1) hq,
    in_of hI.1.1 hI.1.2 (w_ερ E B M) (R.lower_seq _ _) (R.upper_seq _ _),
    in_of hI.2.1 hI.2.2 (w_ερ E B M) (R.lower_seq _ _) (R.upper_seq _ _)⟩

theorem wpt_out (hO : WOut r (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (invSucc (wE E))) :
    Eqv (rint (wkn w (wE E + 1)) r (wkn_ucs w (wE E + 1) (wbw hb)) hM) (c2pi * ofR (R.ofQ (qn 0))) ∧ ¬ r.In w := by
  have hfq : ∀ z, r.In z → Far (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (wE E) z := fun z hz => by
    rcases hO with h | h | h | h
    · exact Or.inl (far_lo (Q.le_of_lt h) hz.1.1)
    · exact Or.inl (far_hi (Q.le_of_lt h) hz.1.2)
    · exact Or.inr (far_lo (Q.le_of_lt h) hz.2.1)
    · exact Or.inr (far_hi (Q.le_of_lt h) hz.2.2)
  have hq := eqv_trans (wint_ctr_out (E := wE E) (E0 := wE E) (Nat.le_refl _) hM hM1 (wbq (E := E) M hb) hfq) c2pi_zero
  refine ⟨wpt_close hb hM hM1 hfar (j := Z.ofNat 0) hq, fun hin => ?_⟩
  rcases hO with h | h | h | h
  · exact out_lo h (w_ερ E B M) (R.upper_seq _ _) hin.1.1
  · exact out_hi h (w_ερ E B M) (R.lower_seq _ _) hin.1.2
  · exact out_lo h (w_ερ E B M) (R.upper_seq _ _) hin.2.1
  · exact out_hi h (w_ερ E B M) (R.lower_seq _ _) hin.2.2

omit hb hM1 in
theorem wpt_edge (hI : ¬ WIn r (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (invSucc (wE E)))
    (hO : ¬ WOut r (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (invSucc (wE E))) : False := by
  have hρ0 := Q.invSucc_nonneg (wE E)
  have o1 : Q.Le r.x1 (w.re.seq (wNN E B M) + invSucc (wE E)) := Q.le_of_not_lt fun h => hO (Or.inl h)
  have o2 : Q.Le (w.re.seq (wNN E B M) + -invSucc (wE E)) r.x2 := Q.le_of_not_lt fun h => hO (Or.inr (Or.inl h))
  have o3 : Q.Le r.y1 (w.im.seq (wNN E B M) + invSucc (wE E)) :=
    Q.le_of_not_lt fun h => hO (Or.inr (Or.inr (Or.inl h)))
  have o4 : Q.Le (w.im.seq (wNN E B M) + -invSucc (wE E)) r.y2 :=
    Q.le_of_not_lt fun h => hO (Or.inr (Or.inr (Or.inr h)))
  have hx1 := R.lower_seq w.re (wNN E B M)
  have hx2 := R.upper_seq w.re (wNN E B M)
  have hy1 := R.lower_seq w.im (wNN E B M)
  have hy2 := R.upper_seq w.im (wNN E B M)
  match Q.decLt r.x1 (w.re.seq (wNN E B M) + -invSucc (wE E)) with
  | isFalse a1 => exact (edge_v (Q.le_of_lt r.hy) hρ0 (fun t => (hfar t).2.2.1) (Q.le_of_not_lt a1) o1 o3 o4
      hx1 hx2 hy1 hy2 (w_he E B M))
  | isTrue a1 =>
    match Q.decLt (w.re.seq (wNN E B M) + invSucc (wE E)) r.x2 with
    | isFalse a2 => exact (edge_v (Q.le_of_lt r.hy) hρ0 (fun t => (hfar t).2.2.2) o2 (Q.le_of_not_lt a2) o3 o4
        hx1 hx2 hy1 hy2 (w_he E B M))
    | isTrue a2 =>
      match Q.decLt r.y1 (w.im.seq (wNN E B M) + -invSucc (wE E)) with
      | isFalse a3 => exact (edge_h (Q.le_of_lt r.hx) hρ0 (fun t => (hfar t).1) (Q.le_of_not_lt a3) o3 o1 o2
          hx1 hx2 hy1 hy2 (w_he E B M))
      | isTrue a3 =>
        match Q.decLt (w.im.seq (wNN E B M) + invSucc (wE E)) r.y2 with
        | isFalse a4 => exact (edge_h (Q.le_of_lt r.hx) hρ0 (fun t => (hfar t).2.1) o4 (Q.le_of_not_lt a4) o1 o2
            hx1 hx2 hy1 hy2 (w_he E B M))
        | isTrue a4 => exact hI ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩

/-- **The winding number of `∂r` around `w`**: `k ∈ {0, 1}` with `∮_{∂r} dz/(z − w) = 2πik`, `k = 1`
  exactly when `w` is inside. -/
def wpt : {k : Nat // Eqv (rint (wkn w (wE E + 1)) r (wkn_ucs w (wE E + 1) (wbw hb)) hM) (c2pi * ofR (R.ofQ (qn k))) ∧
    (k = 0 ∨ k = 1) ∧ (k = 1 → r.In w) ∧ (k = 0 → ¬ r.In w)} :=
  match (inferInstance : Decidable (WIn r (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (invSucc (wE E)))) with
  | isTrue hI => ⟨1, (wpt_in hb hM hM1 hfar hI).1, Or.inr rfl, fun _ => (wpt_in hb hM hM1 hfar hI).2,
      fun h => Nat.noConfusion h⟩
  | isFalse hI =>
    match (inferInstance : Decidable (WOut r (w.re.seq (wNN E B M)) (w.im.seq (wNN E B M)) (invSucc (wE E)))) with
    | isTrue hO => ⟨0, (wpt_out hb hM hM1 hfar hO).1, Or.inl rfl, fun h => Nat.noConfusion h,
        fun _ => (wpt_out hb hM hM1 hfar hO).2⟩
    | isFalse hO => False.elim (wpt_edge hfar hI hO)

end Pt

end C

end TDLean.PureReal
