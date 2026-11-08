/-
  TDLean.PureReal.CWindMoment308 -- **H201: the weighted winding integral `∮ (z − c₀) F′/F` and one zero peeled off,
  with no axioms at all** (the parts of `TDLean.Constructive.CxWindMoment` the height-308 chain uses).

  The weighted integrand `wF1 F F′ m c₀ z = (z − c₀) · F′(z) · kern(F z)` is integrated along `∂r` (`C.wind1`); it
  splits under a product (`C.wind1_mul`); a constant integrates to `0` (`C.rint_const`); the linear factor gives
  `∮ (z − c₀)/(z − z*) dz = 2πi (z* − c₀)` (`C.wind1_lin`); and for a zero `z*` of `F`,
  **`∮ (z − c₀) F′/F = 2πi (z* − c₀) + ∮ (z − c₀) G′/G`** (`C.wind1_div`), `G` the quotient of `C.Gq_eq`.

  Guards: `TDLean/Audit/PureRealWave241.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CMomPrep308
import TDLean.PureReal.CWindIter308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## The weighted integrand -/

def lin_sub_alg0L : CE := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2))))
def lin_sub_alg0R : CE := .add (.var 0) (.neg (.var 1))

theorem lin_sub_alg0 (z w c : C) : Eqv ((z + -c) + -(w + -c)) (z + -w) := by
  have e : Eqv (lin_sub_alg0L.toC [z, w, c]) (lin_sub_alg0R.toC [z, w, c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `z ↦ z − c₀` is uniformly continuous with the identity modulus. -/
theorem ucs_lin0 (D : C → Prop) (c0 : C) : UCS D (fun z => z + -c0) (fun k => k) :=
  fun _ z w _ _ h => R.le_of_eqv_of_le (n1_respects (lin_sub_alg0 z w c0)) h

theorem nq_re (q : Q) : Q.Eqv (-(-q)) q := by pring

theorem neg_ofQ_neg (q : Q) : R.Eqv (-R.ofQ (-q)) (R.ofQ q) :=
  RE.eqv [] (e1 := .neg (.const (-q))) (e2 := .const q) fun _ => nq_re q

/-- Points of a rectangle bounded by `M` have `n1 z ≤ 2M`. -/
theorem in_norm_le {r : Rct} {M : Nat} (hM : r.Bd M) {z : C} (hz : r.In z) : R.Le (n1 z) (R.ofQ (qn (M + M))) :=
  R.le_trans (in_ballR hM hz) (R.ofQ_le (Q.le_of_eqv (show Q.Eqv (qn (2 * M)) (qn (M + M)) by pring)))

theorem norm_sub_le_add (z c : C) : R.Le (n1 (z + -c)) (n1 z + n1 c) :=
  R.le_trans (n1_add_le z (-c)) (R.add_le_add (R.le_refl _) (R.le_of_eqv (n1_neg c)))

/-- `n1 (z − c₀) ≤ 2M + Bc` on the rectangle. -/
theorem lin0_bd {r : Rct} {M : Nat} (hM : r.Bd M) {c0 : C} {Bc : Nat} (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) {z : C}
    (hz : r.In z) : R.Le (n1 (z + -c0)) (R.ofQ (qn (M + M + Bc))) :=
  R.le_trans (norm_sub_le_add z c0) (R.le_of_le_of_eqv (R.add_le_add (in_norm_le hM hz) hc)
    (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn (M + M) + qn Bc) (qn (M + M + Bc)) by pring))))

/-- `n1 (F′ · kern F) ≤ B′ · 2B m²` on the rectangle. -/
theorem wF_bd_r {r : Rct} {F F' : C → C} (h : HoloR r F F') (m : Nat) {z : C} (hz : r.In z) :
    R.Le (n1 (wF F F' m z)) (R.ofQ (qn (h.B' * (2 * h.B * (m * m))))) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (h.bF' z hz) (kern_bd_box (pbox_of_norm (h.bF z hz)))
    (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _))
      (R.ofQ_eqv (show Q.Eqv (qn h.B' * qn (2 * h.B * (m * m))) (qn (h.B' * (2 * h.B * (m * m)))) by pring)))))

/-- **The weighted integrand** `(z − c₀) · F′(z) · kern(F z)`. -/
def wF1 (F F' : C → C) (m : Nat) (c0 z : C) : C := (z + -c0) * wF F F' m z

/-- Its uniform continuity on the rectangle. -/
def ucs_wF1 {r : Rct} {F F' : C → C} (h : HoloR r F F') (m : Nat) {M : Nat} (hM : r.Bd M) (c0 : C) {Bc : Nat}
    (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) : {ω : Nat → Nat // UCS r.In (wF1 F F' m c0) ω} :=
  ⟨_, ucs_mul (ucs_lin0 r.In c0) (h.ucs m).2 (fun _ hz => lin0_bd hM hc hz) (fun _ hz => wF_bd_r h m hz)⟩

/-- **The weighted winding integral** `∮_{∂r} (z − c₀) F′/F`. -/
abbrev wind1 {r : Rct} {F F' : C → C} (h : HoloR r F F') (m : Nat) {M : Nat} (hM : r.Bd M) (c0 : C) {Bc : Nat}
    (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) : C :=
  rint (wF1 F F' m c0) r (ucs_wF1 h m hM c0 hc).2 hM

/-! ## Splitting under a product -/

/-- `F = A·B` with all three bounded below on `∂r`: the weighted integral splits. -/
theorem wind1_mul {r : Rct} {F F' A A' B B' : C → C} (hF : HoloR r F F') (hA : HoloR r A A') (hB : HoloR r B B')
    {cA cB cF M : Nat} (hM : r.Bd M) (e : ∀ z, r.In z → Eqv (F z) (A z * B z))
    (e' : ∀ z, r.In z → Eqv (F' z) (A' z * B z + A z * B' z))
    (lA : BdLowF r A cA) (lB : BdLowF r B cB) (lF : BdLowF r F cF) (c0 : C) {Bc : Nat} (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) :
    Eqv (wind1 hF (2 * (2 * cF + 1) + 1 + 1) hM c0 hc)
      (wind1 hA (2 * (2 * cA + 1) + 1 + 1) hM c0 hc + wind1 hB (2 * (2 * cB + 1) + 1 + 1) hM c0 hc) := by
  have hS := ucs_add (ucs_wF1 hA (2 * (2 * cA + 1) + 1 + 1) hM c0 hc).2 (ucs_wF1 hB (2 * (2 * cB + 1) + 1 + 1) hM c0 hc).2
  have pt : ∀ z, r.In z → (R.Le (R.ofQ (invSucc cA)) (n1 (A z)) ∧ R.Le (R.ofQ (invSucc cB)) (n1 (B z)) ∧
      R.Le (R.ofQ (invSucc cF)) (n1 (F z))) →
      Eqv (wF1 F F' (2 * (2 * cF + 1) + 1 + 1) c0 z)
        (wF1 A A' (2 * (2 * cA + 1) + 1 + 1) c0 z + wF1 B B' (2 * (2 * cB + 1) + 1 + 1) c0 z) :=
    fun z hz h => eqv_trans (mul_respects (eqv_refl _)
      (wF_mul (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (e z hz) (e' z hz) h.1 h.2.1 h.2.2)) (mul_add _ _ _)
  refine eqv_trans (rint_congr_bd _ hS hM hM ?_ ?_) (rint_add _ _ hS hM)
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (hp_in r (Q.le_refl _) (Q.le_of_lt' r.hy) t) ⟨(lA t).1, (lB t).1, (lF t).1⟩
    · exact pt _ (hp_in r (Q.le_of_lt' r.hy) (Q.le_refl _) t) ⟨(lA t).2.1, (lB t).2.1, (lF t).2.1⟩
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (vp_in r (Q.le_refl _) (Q.le_of_lt' r.hx) t) ⟨(lA t).2.2.1, (lB t).2.2.1, (lF t).2.2.1⟩
    · exact pt _ (vp_in r (Q.le_of_lt' r.hx) (Q.le_refl _) t) ⟨(lA t).2.2.2, (lB t).2.2.2, (lF t).2.2.2⟩

/-! ## The constant integrates to zero -/

def four_cancel_algL : CE := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.var 1))

theorem four_cancel_alg (A B : C) : Eqv (A + B + -A + -B) (ofR (R.ofQ 0)) := by
  have e : Eqv (four_cancel_algL.toC [A, B]) ((CE.ofQ 0).toC [A, B]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `∮_{∂r} c dz = 0`. -/
theorem rint_const {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (c : C) {ω : Nat → Nat}
    (h : UCS r.In (fun _ => c) ω) : Eqv (rint (fun _ => c) r h hM) (ofR (R.ofQ 0)) := by
  have hx := Q.le_of_lt' r.hx
  have hy := Q.le_of_lt' r.hy
  have e1 : ∀ (y : Q) (hyl : Q.Le r.y1 y) (hyu : Q.Le y r.y2),
      Eqv (intI (fun t => (fun _ : C => c) (hp y r.x1 r.x2 t)) (hp_uci h hyl hyu M) hM.x1 hM.x2)
        (c * ofR (R.ofQ r.x2 + -R.ofQ r.x1)) := fun y hyl hyu =>
    eqv_trans (intI_congr (hp_uci h hyl hyu M) (uciC c M) hM.x1 hM.x2 hM.x1 hM.x2 fun _ => eqv_refl _)
      (intI_const c hM1 hM.x1 hM.x2)
  have e2 : ∀ (x : Q) (hxl : Q.Le r.x1 x) (hxu : Q.Le x r.x2),
      Eqv (intI (fun t => (fun _ : C => c) (vp x r.y1 r.y2 t) * I) (vp_uci h hxl hxu M) hM.y1 hM.y2)
        ((c * I) * ofR (R.ofQ r.y2 + -R.ofQ r.y1)) := fun x hxl hxu =>
    eqv_trans (intI_congr (vp_uci h hxl hxu M) (uciC (c * I) M) hM.y1 hM.y2 hM.y1 hM.y2 fun _ => eqv_refl _)
      (intI_const (c * I) hM1 hM.y1 hM.y2)
  show Eqv (_ + _ + -_ + -_) _
  refine eqv_trans (add_respects (add_respects (add_respects (e1 _ (Q.le_refl _) hy) (e2 _ hx (Q.le_refl _)))
    (neg_respects (e1 _ hy (Q.le_refl _)))) (neg_respects (e2 _ (Q.le_refl _) hx))) ?_
  exact four_cancel_alg _ _

/-! ## The linear factor -/

def lin_split_algL : CE := .mul (.add (.var 0) (.neg (.var 2))) (.mul (.ofQ 1) (.var 3))
def lin_split_algR : CE := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 3)) (.mul (.add (.var 1) (.neg (.var 2))) (.mul (.ofQ 1) (.var 3)))

/-- `(z − c₀) · I = 1 + (z* − c₀) · I` when `(z − z*) · I = 1`. -/
theorem lin_split_alg (z zs c0 I : C) :
    Eqv ((z + -c0) * (ofR (R.ofQ 1) * I)) ((z + -zs) * I + (zs + -c0) * (ofR (R.ofQ 1) * I)) := by
  have e : Eqv (lin_split_algL.toC [z, zs, c0, I]) (lin_split_algR.toC [z, zs, c0, I]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem nat_hm (c' : Nat) : 2 * c' + 2 ≤ 2 * (2 * c' + 1) + 1 + 1 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_mul_of_pos_left c' (by decide : 0 < 2)) (Nat.le_succ _))) 2

section Lin
variable {r : Rct} {M : Nat} (hM : r.Bd M) {zs : C} (hzs : r.In zs) {px py : Q} {E0 : Nat}
  (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
  {δ : Q} {c' : Nat} (hδ : R.Le (n1 (zs + -ctr px py)) (R.ofQ δ)) (hdc : Q.Le (δ + invSucc c') (invSucc E0))

include hM hzs hx1 hx2 hy1 hy2 hδ hdc in
/-- On the boundary, `(z − c₀) · kern(z − z*) = 1 + (z* − c₀) · (1 · kern(z − z*))`. -/
theorem wF1_lin_pt (c0 : C) {z : C} (hl : R.Le (R.ofQ (invSucc c')) (n1 (z + -zs))) :
    Eqv (wF1 (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) c0 z)
      (ofR (R.ofQ 1) + (zs + -c0) * wF (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) z) := by
  have a : Apart0 ((z + -zs) + -ctr 0 0) := ⟨c', R.le_trans hl (R.le_of_eqv (n1_respects (eqv_symm (wsub0 _))))⟩
  have hk := kern_eq_inv (dsq_of_far (Q.invSucc_nonneg c') hl (hmG_mono (kg := c') (m := 2 * (2 * c' + 1) + 1 + 1) (nat_hm c'))) a
  have hone : Eqv ((z + -zs) * invA ((z + -zs) + -ctr 0 0) a) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_symm (wsub0 _)) (eqv_refl _)) (mul_invA _ a)
  show Eqv ((z + -c0) * (ofR (R.ofQ 1) * kern 0 0 _ (z + -zs))) _
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) hk)) ?_
  refine eqv_trans (lin_split_alg z zs c0 _) ?_
  exact add_respects hone (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm hk)))

include hM hzs hx1 hx2 hy1 hy2 hδ hdc in
/-- **`∮ (z − c₀)/(z − z*) dz = 2πi (z* − c₀)`.** -/
theorem wind1_lin (hM1 : 1 ≤ M) (hpx : Q.Le (Q.abs px) (qn M)) (hpy : Q.Le (Q.abs py) (qn M)) (c0 : C) {Bc : Nat}
    (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) :
    Eqv (wind1 (linHolo hM hzs) (2 * (2 * c' + 1) + 1 + 1) hM c0 hc) (c2pi * (zs + -c0)) := by
  have lowA : BdLowF r (fun z => z + -zs) c' := lin_low hx1 hx2 hy1 hy2 hδ hdc
  have hU := ((linHolo hM hzs).ucs (2 * (2 * c' + 1) + 1 + 1)).2
  have hBw : ∀ z, r.In z → R.Le (n1 (wF (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) z))
      (R.ofQ (qn ((linHolo hM hzs).B' * (2 * (linHolo hM hzs).B * ((2 * (2 * c' + 1) + 1 + 1) * (2 * (2 * c' + 1) + 1 + 1)))))) :=
    fun z hz => wF_bd_r (linHolo hM hzs) _ hz
  have hS2 := ucs_mul (ucs_const r.In (zs + -c0)) hU (fun _ _ => lin0_bd hM hc hzs) hBw
  have hS := ucs_add (ucs_const r.In (ofR (R.ofQ 1))) hS2
  have pt : ∀ z, r.In z → R.Le (R.ofQ (invSucc c')) (n1 (z + -zs)) →
      Eqv (wF1 (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) c0 z)
        (ofR (R.ofQ 1) + (zs + -c0) * wF (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) z) :=
    fun z _ hl => wF1_lin_pt hM hzs hx1 hx2 hy1 hy2 hδ hdc c0 hl
  refine eqv_trans (rint_congr_bd _ hS hM hM ?_ ?_) ?_
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (hp_in r (Q.le_refl _) (Q.le_of_lt' r.hy) t) (lowA t).1
    · exact pt _ (hp_in r (Q.le_of_lt' r.hy) (Q.le_refl _) t) (lowA t).2.1
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (vp_in r (Q.le_refl _) (Q.le_of_lt' r.hx) t) (lowA t).2.2.1
    · exact pt _ (vp_in r (Q.le_of_lt' r.hx) (Q.le_refl _) t) (lowA t).2.2.2
  refine eqv_trans (rint_add (ucs_const r.In (ofR (R.ofQ 1))) hS2 hS hM) ?_
  refine eqv_trans (add_respects (rint_const hM hM1 _ _) (rint_cmul _ hU hS2 hM)) ?_
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (wind_lin hM hzs hx1 hx2 hy1 hy2 hδ hdc hM1 hpx hpy (Nat.le_refl _)))) ?_
  exact eqv_trans (zero_add' _) (mul_comm _ _)

end Lin

/-! ## One zero peeled off -/

/-- **`∮ (z − c₀) F′/F = 2πi (z* − c₀) + ∮ (z − c₀) G′/G`** for a zero `z*` of `F` and the quotient `G = F/(z − z*)`. -/
theorem wind1_div {r rB : Rct} {F F' : C → C} (hF : HoloR r F F') (hB : HoloR rB F F') {z0 : C} {L' : Nat}
    (hin : ∀ z, r.In z → R.Le (n1 (z + -z0)) (R.ofQ (qn (L' + 1) * invSucc 3)))
    (hsub : ∀ z, R.Le (n1 (z + -z0)) (R.ofQ (qn (4 * (L' + 1)))) → rB.In z)
    {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {zs : C} (hzs : r.In zs) (h0 : Eqv (F zs) (ofR (R.ofQ 0)))
    {px py : Q} {E0 : Nat} (hpx : Q.Le (Q.abs px) (qn M)) (hpy : Q.Le (Q.abs py) (qn M))
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
    {δ : Q} {c' : Nat} (hδ : R.Le (n1 (zs + -ctr px py)) (R.ofQ δ))
    (hdc : Q.Le (δ + invSucc c') (invSucc E0)) {c : Nat} (hlow : BdLowF r F c) (c0 : C) {Bc : Nat}
    (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) :
    Eqv (wind1 hF (2 * (2 * c + 1) + 1 + 1) hM c0 hc)
      (c2pi * (zs + -c0) + wind1 (Gq_holo hB z0 L' hsub (hin zs hzs) hin) (2 * (2 * ((2 * M + 2 * M) * (c + 1) + c) + 1) + 1 + 1) hM c0 hc) :=
  eqv_trans (wind1_mul hF (linHolo hM hzs) (Gq_holo hB z0 L' hsub (hin zs hzs) hin) hM
    (fun z hz => Gq_eq hB z0 L' hsub (hin zs hzs) h0 (hin z hz))
    (fun z hz => Gq_eq' hB z0 L' hsub (hin zs hzs) hin hM hzs h0 hF hz)
    (lin_low hx1 hx2 hy1 hy2 hδ hdc) (Gq_low hB z0 L' hsub (hin zs hzs) hin hM hzs h0 hM1 hlow) hlow c0 hc)
    (add_respects (wind1_lin hM hzs hx1 hx2 hy1 hy2 hδ hdc hM1 hpx hpy c0 hc) (eqv_refl _))

/-! ## Sums of the peeled zeros -/

/-- `Σ_{i<n} ((zs i).z − c₀)`, in the order the zeros are peeled. -/
def sumZ {r : Rct} {M : Nat} (c0 : C) : (Nat → ZPt r M) → Nat → C
  | _, 0 => ofR (R.ofQ 0)
  | zs, n + 1 => ((zs 0).z + -c0) + sumZ c0 (fun i => zs (i + 1)) n

def sum_split_algL : CE := .add (.mul (.var 3) (.var 0)) (.add (.mul (.var 3) (.var 1)) (.var 2))
def sum_split_algR : CE := .add (.mul (.var 3) (.add (.var 0) (.var 1))) (.var 2)

theorem sum_split_alg (A S W : C) : Eqv (c2pi * A + (c2pi * S + W)) (c2pi * (A + S) + W) := by
  have e : Eqv (sum_split_algL.toC [A, S, W, c2pi]) (sum_split_algR.toC [A, S, W, c2pi]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def zero_sum_algL : CE := .var 0
def zero_sum_algR : CE := .add (.mul (.var 1) (CE.ofQ 0)) (.var 0)

theorem zero_sum_alg (W : C) : Eqv W (c2pi * ofR (R.ofQ 0) + W) := by
  have e : Eqv (zero_sum_algL.toC [W, c2pi]) (zero_sum_algR.toC [W, c2pi]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

end C

end TDLean.PureReal
