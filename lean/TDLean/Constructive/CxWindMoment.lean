/-
  TDLean.Constructive.CxWindMoment -- **the weighted winding integral `∮ (z − c₀) F′/F` and one zero peeled off**
  (W596, Turing's bound TB1).

  Littlewood's lemma in contour form is the first moment of the zeros: `(1/2πi) ∮_{∂r} (z − c₀) F′(z)/F(z) dz = Σ_ρ (ρ − c₀)`.
  Here the weighted integrand `wF1 F F′ m c₀ z = (z − c₀) · F′(z) · kern(F z)` (the clamped kernel of `CxWindF`, equal to
  `F′/F` where `|F| ≥ 1/m`) is integrated along `∂r` (`Cx.wind1`), and the step of `CxWindLin.wind_div` is repeated with the
  weight: for a zero `z*` of `F` in `r`, `F = (z − z*) · G` with `G` the Cauchy-type quotient of `CxDivZero`, the integrand
  splits (`Cx.wind1_mul`, from `wF_mul`), the linear factor contributes `∮ (z − c₀)/(z − z*) dz = 2πi (z* − c₀)`
  (`Cx.wind1_lin`: `(z − c₀)/(z − z*) = 1 + (z* − c₀)/(z − z*)`, the constant integrates to `0` and the rest is `wind_lin`),
  and **`∮ (z − c₀) F′/F = 2πi (z* − c₀) + ∮ (z − c₀) G′/G`** (`Cx.wind1_div`). Iterating (TB1c, next) gives the first moment
  of all the zeros found; its imaginary part `Σ (Im c₀ − γ)` is the quantity Turing's method integrates.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindIter
import TDLean.Constructive.CxCE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- Rational identities among `mq`-constants. -/
macro "qmq" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
    Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring))

namespace Cx

/-! ## The weighted integrand -/

theorem lin_sub_alg0 (z w c : Cx) : Eqv ((z + -c) + -(w + -c)) (z + -w) :=
  CE.eqv [z, w, c] (e1 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
    (e2 := .add (.var 0) (.neg (.var 1))) (fun v => by cering) (fun v => by cering)

/-- `z ↦ z − c₀` is uniformly continuous with the identity modulus. -/
theorem ucs_lin0 (D : Cx → Prop) (c0 : Cx) : UCS D (fun z => z + -c0) (fun k => k) :=
  fun k z w _ _ h => R.le_of_eqv_of_le (norm_respects (lin_sub_alg0 z w c0)) h

theorem neg_ofQ_neg (q : Q) : R.Eqv (-R.ofQ (-q)) (R.ofQ q) :=
  RE.eqv [] (e1 := .neg (.const (-q))) (e2 := .const q) fun _ => by simp only [RE.ev]; qmq

/-- Points of a rectangle bounded by `M` have `‖z‖ ≤ 2M`. -/
theorem in_norm_le {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) : R.Le (norm z) (R.ofQ (mq (M + M))) := by
  have hre : R.Le (R.abs z.re) (R.ofQ (mq M)) := by
    refine R.abs_le_of_both (R.le_trans hz.1.2 (R.le_trans (R.ofQ_le (le_abs_self _)) (R.ofQ_le hM.x2))) ?_
    refine R.le_trans (R.neg_le_neg hz.1.1) (R.le_of_le_of_eqv (R.neg_le_neg (R.neg_le_of_abs_le (R.abs_ofQ_le hM.x1))) ?_)
    exact neg_ofQ_neg _
  have him : R.Le (R.abs z.im) (R.ofQ (mq M)) := by
    refine R.abs_le_of_both (R.le_trans hz.2.2 (R.le_trans (R.ofQ_le (le_abs_self _)) (R.ofQ_le hM.y2))) ?_
    refine R.le_trans (R.neg_le_neg hz.2.1) (R.le_of_le_of_eqv (R.neg_le_neg (R.neg_le_of_abs_le (R.abs_ofQ_le hM.y1))) ?_)
    exact neg_ofQ_neg _
  exact R.le_of_le_of_eqv (R.add_le_add hre him) (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by qmq)))

theorem norm_sub_le_add (z c : Cx) : R.Le (norm (z + -c)) (norm z + norm c) :=
  R.le_trans (norm_add_le z (-c)) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg c)))

/-- `‖z − c₀‖ ≤ 2M + Bc` on the rectangle. -/
theorem lin0_bd {r : Rct} {M : Nat} (hM : r.Bd M) {c0 : Cx} {Bc : Nat} (hc : R.Le (norm c0) (R.ofQ (mq Bc))) {z : Cx}
    (hz : r.In z) : R.Le (norm (z + -c0)) (R.ofQ (mq (M + M + Bc))) :=
  R.le_trans (norm_sub_le_add z c0) (R.le_of_le_of_eqv (R.add_le_add (in_norm_le hM hz) hc)
    (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by qmq))))

/-- `‖F′ · kern F‖ ≤ B′ · 2B m²` on the rectangle. -/
theorem wF_bd_r {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') (m : Nat) {z : Cx} (hz : r.In z) :
    R.Le (norm (wF F F' m z)) (R.ofQ (mq (h.B' * (2 * h.B * (m * m))))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (h.bF' z hz) (kern_bd_box (pbox_of_norm (h.bF z hz)))
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by qmq)))))

/-- **The weighted integrand** `(z − c₀) · F′(z) · kern(F z)`. -/
def wF1 (F F' : Cx → Cx) (m : Nat) (c0 z : Cx) : Cx := (z + -c0) * wF F F' m z

/-- Its uniform continuity on the rectangle. -/
def ucs_wF1 {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') (m : Nat) {M : Nat} (hM : r.Bd M) (c0 : Cx) {Bc : Nat}
    (hc : R.Le (norm c0) (R.ofQ (mq Bc))) : {ω : Nat → Nat // UCS r.In (wF1 F F' m c0) ω} :=
  ⟨_, ucs_mul (ucs_lin0 r.In c0) (h.ucs m).2 (fun z hz => lin0_bd hM hc hz) (fun z hz => wF_bd_r h m hz)⟩

/-- **The weighted winding integral** `∮_{∂r} (z − c₀) F′/F`. -/
abbrev wind1 {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') (m : Nat) {M : Nat} (hM : r.Bd M) (c0 : Cx) {Bc : Nat}
    (hc : R.Le (norm c0) (R.ofQ (mq Bc))) : Cx :=
  rint (wF1 F F' m c0) r (ucs_wF1 h m hM c0 hc).2 hM

/-! ## Splitting under a product -/

/-- `F = A·B` with all three bounded below on `∂r`: the weighted integral splits. -/
theorem wind1_mul {r : Rct} {F F' A A' B B' : Cx → Cx} (hF : HoloR r F F') (hA : HoloR r A A') (hB : HoloR r B B')
    {cA cB cF M : Nat} (hM : r.Bd M) (e : ∀ z, r.In z → Eqv (F z) (A z * B z))
    (e' : ∀ z, r.In z → Eqv (F' z) (A' z * B z + A z * B' z))
    (lA : BdLowF r A cA) (lB : BdLowF r B cB) (lF : BdLowF r F cF) (c0 : Cx) {Bc : Nat} (hc : R.Le (norm c0) (R.ofQ (mq Bc))) :
    Eqv (wind1 hF (2 * (2 * cF + 1) + 1 + 1) hM c0 hc)
      (wind1 hA (2 * (2 * cA + 1) + 1 + 1) hM c0 hc + wind1 hB (2 * (2 * cB + 1) + 1 + 1) hM c0 hc) := by
  have hS := ucs_add (ucs_wF1 hA (2 * (2 * cA + 1) + 1 + 1) hM c0 hc).2 (ucs_wF1 hB (2 * (2 * cB + 1) + 1 + 1) hM c0 hc).2
  have pt : ∀ z, r.In z → (R.Le (R.ofQ (invSucc cA)) (norm (A z)) ∧ R.Le (R.ofQ (invSucc cB)) (norm (B z)) ∧
      R.Le (R.ofQ (invSucc cF)) (norm (F z))) →
      Eqv (wF1 F F' (2 * (2 * cF + 1) + 1 + 1) c0 z)
        (wF1 A A' (2 * (2 * cA + 1) + 1 + 1) c0 z + wF1 B B' (2 * (2 * cB + 1) + 1 + 1) c0 z) :=
    fun z hz h => eqv_trans (mul_respects (eqv_refl _)
      (wF_mul (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (e z hz) (e' z hz) h.1 h.2.1 h.2.2)) (mul_add _ _ _)
  refine eqv_trans (rint_congr_bd _ hS hM hM ?_ ?_) (rint_add _ _ hS hM)
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) ⟨(lA t).1, (lB t).1, (lF t).1⟩
    · exact pt _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) ⟨(lA t).2.1, (lB t).2.1, (lF t).2.1⟩
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) ⟨(lA t).2.2.1, (lB t).2.2.1, (lF t).2.2.1⟩
    · exact pt _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) ⟨(lA t).2.2.2, (lB t).2.2.2, (lF t).2.2.2⟩

/-! ## The constant integrates to zero -/

theorem four_cancel_alg (A B : Cx) : Eqv (A + B + -A + -B) (ofR (R.ofQ 0)) :=
  CE.eqv [A, B] (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.var 1))) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)

/-- `∮_{∂r} c dz = 0`. -/
theorem rint_const {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (c : Cx) {ω : Nat → Nat}
    (h : UCS r.In (fun _ => c) ω) : Eqv (rint (fun _ => c) r h hM) (ofR (R.ofQ 0)) := by
  have hx := Q.le_of_lt r.hx
  have hy := Q.le_of_lt r.hy
  have e1 : ∀ (y : Q) (hyl : Q.Le r.y1 y) (hyu : Q.Le y r.y2),
      Eqv (intI (fun t => (fun _ : Cx => c) (hp y r.x1 r.x2 t)) (hp_uci h hyl hyu M) hM.x1 hM.x2)
        (c * ofR (R.ofQ r.x2 + -R.ofQ r.x1)) := fun y hyl hyu =>
    eqv_trans (intI_congr (hp_uci h hyl hyu M) (uciC c M) hM.x1 hM.x2 hM.x1 hM.x2 fun _ => eqv_refl _)
      (intI_const c hM1 hM.x1 hM.x2)
  have e2 : ∀ (x : Q) (hxl : Q.Le r.x1 x) (hxu : Q.Le x r.x2),
      Eqv (intI (fun t => (fun _ : Cx => c) (vp x r.y1 r.y2 t) * cI) (vp_uci h hxl hxu M) hM.y1 hM.y2)
        ((c * cI) * ofR (R.ofQ r.y2 + -R.ofQ r.y1)) := fun x hxl hxu =>
    eqv_trans (intI_congr (vp_uci h hxl hxu M) (uciC (c * cI) M) hM.y1 hM.y2 hM.y1 hM.y2 fun _ => eqv_refl _)
      (intI_const (c * cI) hM1 hM.y1 hM.y2)
  show Eqv (_ + _ + -_ + -_) _
  refine eqv_trans (add_respects (add_respects (add_respects (e1 _ (Q.le_refl _) hy) (e2 _ hx (Q.le_refl _)))
    (neg_respects (e1 _ hy (Q.le_refl _)))) (neg_respects (e2 _ (Q.le_refl _) hx))) ?_
  exact four_cancel_alg _ _

/-! ## The linear factor -/

/-- `(z − c₀) · I = 1 + (z* − c₀) · I` when `(z − z*) · I = 1`. -/
theorem lin_split_alg (z zs c0 I : Cx) :
    Eqv ((z + -c0) * (ofR (R.ofQ 1) * I)) ((z + -zs) * I + (zs + -c0) * (ofR (R.ofQ 1) * I)) :=
  CE.eqv [z, zs, c0, I] (e1 := .mul (.add (.var 0) (.neg (.var 2))) (.mul (.const 1) (.var 3)))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 3)) (.mul (.add (.var 1) (.neg (.var 2))) (.mul (.const 1) (.var 3))))
    (fun v => by cering) (fun v => by cering)

section Lin
variable {r : Rct} {M : Nat} (hM : r.Bd M) {zs : Cx} (hzs : r.In zs) {px py : Q} {E0 : Nat}
  (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
  {δ : Q} {c' : Nat} (hδ : R.Le (norm (zs + -ctr px py)) (R.ofQ δ)) (hdc : Q.Le (δ + invSucc c') (invSucc E0))

include hM hzs hx1 hx2 hy1 hy2 hδ hdc in
/-- On the boundary, `(z − c₀) · kern(z − z*) = 1 + (z* − c₀) · (1 · kern(z − z*))`. -/
theorem wF1_lin_pt (c0 : Cx) {z : Cx} (hl : R.Le (R.ofQ (invSucc c')) (norm (z + -zs))) :
    Eqv (wF1 (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) c0 z)
      (ofR (R.ofQ 1) + (zs + -c0) * wF (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) z) := by
  have a : Apart0 ((z + -zs) + -ctr 0 0) := ⟨c', R.le_trans hl (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩
  have hk := kern_eq_inv (dsq_of_far (invSucc_nonneg c') hl (hmG_mono (kg := c') (m := 2 * (2 * c' + 1) + 1 + 1) (by omega))) a
  have hone : Eqv ((z + -zs) * inv ((z + -zs) + -ctr 0 0) a) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_symm (wsub0 _)) (eqv_refl _)) (mul_inv _ a)
  show Eqv ((z + -c0) * (ofR (R.ofQ 1) * kern 0 0 _ (z + -zs))) _
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) hk)) ?_
  refine eqv_trans (lin_split_alg z zs c0 _) ?_
  exact add_respects hone (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm hk)))

include hM hzs hx1 hx2 hy1 hy2 hδ hdc in
/-- **`∮ (z − c₀)/(z − z*) dz = 2πi (z* − c₀)`.** -/
theorem wind1_lin (hM1 : 1 ≤ M) (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M)) (c0 : Cx) {Bc : Nat}
    (hc : R.Le (norm c0) (R.ofQ (mq Bc))) :
    Eqv (wind1 (linHolo hM hzs) (2 * (2 * c' + 1) + 1 + 1) hM c0 hc) (c2pi * (zs + -c0)) := by
  have lowA : BdLowF r (fun z => z + -zs) c' := lin_low hx1 hx2 hy1 hy2 hδ hdc
  have hU := ((linHolo hM hzs).ucs (2 * (2 * c' + 1) + 1 + 1)).2
  have hBw : ∀ z, r.In z → R.Le (norm (wF (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) z))
      (R.ofQ (mq ((linHolo hM hzs).B' * (2 * (linHolo hM hzs).B * ((2 * (2 * c' + 1) + 1 + 1) * (2 * (2 * c' + 1) + 1 + 1)))))) :=
    fun z hz => wF_bd_r (linHolo hM hzs) _ hz
  have hS2 := ucs_mul (ucs_const r.In (zs + -c0)) hU (fun z _ => lin0_bd hM hc hzs) hBw
  have hS := ucs_add (ucs_const r.In (ofR (R.ofQ 1))) hS2
  have pt : ∀ z, r.In z → R.Le (R.ofQ (invSucc c')) (norm (z + -zs)) →
      Eqv (wF1 (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) c0 z)
        (ofR (R.ofQ 1) + (zs + -c0) * wF (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) z) :=
    fun z _ hl => wF1_lin_pt hM hzs hx1 hx2 hy1 hy2 hδ hdc c0 hl
  refine eqv_trans (rint_congr_bd _ hS hM hM ?_ ?_) ?_
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (lowA t).1
    · exact pt _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (lowA t).2.1
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) (lowA t).2.2.1
    · exact pt _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) (lowA t).2.2.2
  refine eqv_trans (rint_add (ucs_const r.In (ofR (R.ofQ 1))) hS2 hS hM) ?_
  refine eqv_trans (add_respects (rint_const hM hM1 _ _) (rint_cmul _ hU hS2 hM)) ?_
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (wind_lin hM hzs hx1 hx2 hy1 hy2 hδ hdc hM1 hpx hpy (Nat.le_refl _)))) ?_
  exact eqv_trans (zero_add' _) (mul_comm _ _)

end Lin

/-! ## One zero peeled off -/

/-- **`∮ (z − c₀) F′/F = 2πi (z* − c₀) + ∮ (z − c₀) G′/G`** for a zero `z*` of `F` and the quotient `G = F/(z − z*)`. -/
theorem wind1_div {r rB : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') (hB : HoloR rB F F') {z0 : Cx} {L' : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))
    (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)
    {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {zs : Cx} (hzs : r.In zs) (h0 : Eqv (F zs) (ofR (R.ofQ 0)))
    {px py : Q} {E0 : Nat} (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M))
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
    {δ : Q} {c' : Nat} (hδ : R.Le (norm (zs + -ctr px py)) (R.ofQ δ))
    (hdc : Q.Le (δ + invSucc c') (invSucc E0)) {c : Nat} (hlow : BdLowF r F c) (c0 : Cx) {Bc : Nat}
    (hc : R.Le (norm c0) (R.ofQ (mq Bc))) :
    Eqv (wind1 hF (2 * (2 * c + 1) + 1 + 1) hM c0 hc)
      (c2pi * (zs + -c0) + wind1 (Gq_holo hB z0 L' hsub (hin zs hzs) hin) (2 * (2 * ((2 * M + 2 * M) * (c + 1) + c) + 1) + 1 + 1) hM c0 hc) :=
  eqv_trans (wind1_mul hF (linHolo hM hzs) (Gq_holo hB z0 L' hsub (hin zs hzs) hin) hM
    (fun z hz => Gq_eq hB z0 L' hsub (hin zs hzs) h0 (hin z hz))
    (fun z hz => Gq_eq' hB z0 L' hsub (hin zs hzs) hin hM hzs h0 hF hz)
    (lin_low hx1 hx2 hy1 hy2 hδ hdc) (Gq_low hB z0 L' hsub (hin zs hzs) hin hM hzs h0 hM1 hlow) hlow c0 hc)
    (add_respects (wind1_lin hM hzs hx1 hx2 hy1 hy2 hδ hdc hM1 hpx hpy c0 hc) (eqv_refl _))

/-! ## Iterating: the first moment of `n` zeros -/

/-- `Σ_{i<n} ((zs i).z − c₀)`, in the order the zeros are peeled. -/
def sumZ {r : Rct} {M : Nat} (c0 : Cx) : (Nat → ZPt r M) → Nat → Cx
  | _, 0 => ofR (R.ofQ 0)
  | zs, n + 1 => ((zs 0).z + -c0) + sumZ c0 (fun i => zs (i + 1)) n

theorem sum_split_alg (A S W : Cx) : Eqv (c2pi * A + (c2pi * S + W)) (c2pi * (A + S) + W) :=
  CE.eqv [A, S, W, c2pi] (e1 := .add (.mul (.var 3) (.var 0)) (.add (.mul (.var 3) (.var 1)) (.var 2)))
    (e2 := .add (.mul (.var 3) (.add (.var 0) (.var 1))) (.var 2)) (fun v => by cering) (fun v => by cering)

theorem zero_sum_alg (W : Cx) : Eqv W (c2pi * ofR (R.ofQ 0) + W) :=
  CE.eqv [W, c2pi] (e1 := .var 0) (e2 := .add (.mul (.var 1) (.const 0)) (.var 0)) (fun v => by cering) (fun v => by cering)

/-- **The first moment of `n` apart zeros**: `∮ (z − c₀) F′/F = 2πi Σ_{i<n} (zᵢ − c₀) + ∮ (z − c₀) G′/G` for the quotient `G`
  of `F` by the `n` linear factors, whose own winding number is a natural number `m`. The setting is that of `wind_ge`. -/
theorem wind1_iter {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat}
    (c0 : Cx) {Bc : Nat} (hc : R.Le (norm c0) (R.ofQ (mq Bc))) :
    ∀ (n : Nat) {F F' : Cx → Cx} (hF : HoloR r F F') (_hB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) F F')
      (zs : Nat → ZPt r M) (_h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
      (_hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
      {c : Nat} (hlow : BdLowF r F c),
      ∃ (G G' : Cx → Cx) (hG : HoloR r G G') (cG m : Nat) (_lG : BdLowF r G cG),
        Eqv (windI hG (2 * (2 * cG + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq m))) ∧
        Eqv (wind1 hF (2 * (2 * c + 1) + 1 + 1) hM c0 hc)
          (c2pi * sumZ c0 zs n + wind1 hG (2 * (2 * cG + 1) + 1 + 1) hM c0 hc)
  | 0, F, F', hF, hB, _, _, _, c, hlow => by
    obtain ⟨m, hm⟩ := wind_nonneg hF hB (z0 := ctr x0 y0) (L' := Lv 0 K) (hin_lift hin 0) (hsub_sq x0 y0 0 K)
      (E' := 2 * (2 * (2 * c + 1) + 1) + 1) (Nat.le_refl _) hM hM1 hlow
    exact ⟨F, F', hF, c, m, hlow, eqv_trans (windI_mod hF (Nat.le_refl _) (by omega) hM hlow) hm, zero_sum_alg _⟩
  | n + 1, F, F', hF, hB, zs, h0s, hap, c, hlow => by
    have hin' := hin_lift hin (n + 1)
    have hsub' := hsub_sq x0 y0 (n + 1) K
    have h00 := h0s 0 (Nat.succ_pos n)
    have e1 := wind1_div hF hB hin' hsub' hM hM1 (zs 0).hz h00 (zs 0).hpx (zs 0).hpy (zs 0).hx1 (zs 0).hx2 (zs 0).hy1 (zs 0).hy2
      (zs 0).hδ (zs 0).hdc hlow c0 hc
    have hG := Gq_holo hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) (hin_sq x0 y0 n K)
    have h0s' : ∀ i, i < n → Eqv (Gq hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) (zs (i + 1)).z) (ofR (R.ofQ 0)) :=
      fun i hi => zero_of_mul_apart ⟨A, hap (i + 1) 0 (by omega) (Nat.succ_pos n) (Nat.succ_ne_zero i)⟩
        (eqv_trans (eqv_symm (Gq_eq hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) h00 (hin' _ (zs (i + 1)).hz)))
          (h0s (i + 1) (by omega)))
    have hap' : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs (i + 1)).z + -(zs (j + 1)).z)) :=
      fun i j hi hj hij => hap (i + 1) (j + 1) (by omega) (by omega) (by omega)
    have hlow' := Gq_low hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) hin' hM (zs 0).hz h00 hM1 hlow
    obtain ⟨G, G', hG2, cG, m, lG, hm, hw⟩ := wind1_iter hM hM1 hin c0 hc n
      (Gq_holo hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) hin') hG (fun i => zs (i + 1)) h0s' hap' hlow'
    refine ⟨G, G', hG2, cG, m, lG, hm, ?_⟩
    exact eqv_trans e1 (eqv_trans (add_respects (eqv_refl _) hw) (sum_split_alg _ _ _))

end Cx

end TDLean.Constructive
