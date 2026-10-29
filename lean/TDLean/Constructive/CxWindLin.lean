/-
  TDLean.Constructive.CxWindLin -- **the winding number of a linear factor is `2πi`** (W579a).

  For `z*` inside the rectangle `r`, with a rational point `p` within `1/(d+1)` of `z*` whose distance to
  each side is more than `1/(E₀+1)`, and `1/(d+1) + 1/(c'+1) ≤ 1/(E₀+1)`: `∮_{∂r} dz/(z − z*) = 2πi`
  (`Cx.wind_lin`), by Rouché from `z − z*` to `z − p` (`Cx.rouche`, constant `c'`) and the rectangle Cauchy
  integral formula for `F ≡ 1` at the rational point `p` (`Cx.rect_cif`); and `|z − z*| ≥ 1/(c'+1)` on `∂r`
  (`Cx.lin_low`). The linear factor as `HoloR`:
  `Cx.linHolo`.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDivZero
import TDLean.Constructive.CxCauchyEst

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false

theorem lin_der_alg (z h zs : Cx) :
    Eqv (((z + h) + -zs) + -(z + -zs) + -(ofR (R.ofQ 1) * h)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [(z).re, (z).im, (h).re, (h).im, (zs).re, (zs).im]
      (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.add (.var 0) (.neg (.var 4))))) (.neg (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))))
      (e2 := (.const 0)) fun v => by qringc,
    RE.eqv [(z).re, (z).im, (h).re, (h).im, (zs).re, (zs).im]
      (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.neg (.add (.var 1) (.neg (.var 5))))) (.neg (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))))))
      (e2 := (.const 0)) fun v => by qringc⟩

theorem lin_sub_alg (z w zs : Cx) :
    Eqv ((z + -zs) + -(w + -zs)) (z + -w) :=
  ⟨RE.eqv [(z).re, (z).im, (w).re, (w).im, (zs).re, (zs).im]
      (e1 := (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.var 2) (.neg (.var 4))))))
      (e2 := (.add (.var 0) (.neg (.var 2)))) fun v => by qringc,
    RE.eqv [(z).re, (z).im, (w).re, (w).im, (zs).re, (zs).im]
      (e1 := (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.var 3) (.neg (.var 5))))))
      (e2 := (.add (.var 1) (.neg (.var 3)))) fun v => by qringc⟩

theorem lin_diff_alg (z zs p : Cx) :
    Eqv ((z + -zs) + -(z + -p)) (p + -zs) :=
  ⟨RE.eqv [(z).re, (z).im, (zs).re, (zs).im, (p).re, (p).im]
      (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 0) (.neg (.var 4))))))
      (e2 := (.add (.var 4) (.neg (.var 2)))) fun v => by qringc,
    RE.eqv [(z).re, (z).im, (zs).re, (zs).im, (p).re, (p).im]
      (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 1) (.neg (.var 5))))))
      (e2 := (.add (.var 5) (.neg (.var 3)))) fun v => by qringc⟩

theorem one_sub_one_alg :
    Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv []
      (e1 := (.add (.const 1) (.neg (.const 1))))
      (e2 := (.const 0)) fun _ => by simp only [RE.ev]; decide,
    RE.eqv []
      (e1 := (.add (.const 0) (.neg (.const 0))))
      (e2 := (.const 0)) fun _ => by simp only [RE.ev]; decide⟩

theorem negq (q : Q) : R.Eqv (-R.ofQ q) (R.ofQ (-q)) :=
  RE.eqv [] (e1 := .neg (.const q)) (e2 := .const (-q)) fun _ => by simp only [RE.ev]; exact Q.eqv_refl _

theorem norm_one_le1 : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) := norm_one_mq1

/-! ## The linear factor as `HoloR` -/

/-- `z ↦ z − z*` with derivative `1`, on a rectangle containing `z*`. -/
def linHolo {r : Rct} {M : Nat} (hM : r.Bd M) {zs : Cx} (hzs : r.In zs) :
    HoloR r (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) :=
  ⟨fun k => k, fun k => k, fun k => k, 2 * M + 2 * M, 1,
    fun k z h _ _ _ => R.le_of_eqv_of_le (norm_zero_eqv (lin_der_alg z h zs))
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg k)) (norm_nonneg h)),
    fun _ z w _ _ hle => R.le_of_eqv_of_le (norm_respects (lin_sub_alg z w zs)) hle,
    fun k _ _ _ _ _ => R.le_of_eqv_of_le (norm_zero_eqv one_sub_one_alg) (R.ofQ_le (invSucc_nonneg k)),
    fun z hz => norm_sub_ball hM hz hzs, fun _ _ => norm_one_le1,
    fun e => add_respects e (eqv_refl _), fun _ => eqv_refl _⟩

/-! ## The boundary is far from the rational point -/

section Lin
variable {r : Rct} {M : Nat} (hM : r.Bd M) {px py : Q} {E0 : Nat}
  (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)

theorem Q.eqv_ring1 (b e : Q) : Q.Eqv ((b + -e) + e) b := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; (try push_cast); (try ring)
theorem Q.eqv_ring2 (a e : Q) : Q.Eqv ((a + e) + -a) e := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; (try push_cast); (try ring)
theorem Q.eqv_ring3 (p : Q) : Q.Eqv (p + 0) p := by
  unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring
theorem Q.neg_nonpos {e : Q} (he : Q.Le 0 e) : Q.Le (-e) 0 := by
  unfold Q.Le at *; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega

theorem Q.sub_ge_of_lt_sub {a b e : Q} (h : Q.Lt a (b + -e)) : Q.Le e (b + -a) :=
  Q.le_of_eqv_of_le (Q.eqv_ring2 a e) (Q.add_le_add (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_of_lt h) (Q.le_refl e))
    (Q.eqv_ring1 b e)) (Q.le_refl (-a)))

theorem Q.sub_ge_of_lt_add {a b e : Q} (h : Q.Lt (b + e) a) : Q.Le e (a + -b) :=
  Q.le_of_eqv_of_le (Q.eqv_ring2 b e) (Q.add_le_add (Q.le_of_lt h) (Q.le_refl (-b)))

theorem q_subw_le (p e : Q) (he : Q.Le 0 e) : Q.Le (p + -e) p :=
  Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl p) (Q.neg_nonpos he)) (Q.eqv_ring3 p)
theorem q_le_add (p e : Q) (he : Q.Le 0 e) : Q.Le p (p + e) :=
  Q.le_of_eqv_of_le (Q.eqv_ring3 p) (Q.add_le_add (Q.le_refl p) he)

/-- The rational point `p` lies in the rectangle. -/
theorem ctr_in {r : Rct} {px py : Q} {E0 : Nat} (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2) : r.In (ctr px py) :=
  ⟨⟨R.ofQ_le (Q.le_trans (Q.le_of_lt hx1) (q_subw_le _ _ (invSucc_nonneg _))), R.ofQ_le (Q.le_trans (q_le_add _ _ (invSucc_nonneg _)) (Q.le_of_lt hx2))⟩,
   ⟨R.ofQ_le (Q.le_trans (Q.le_of_lt hy1) (q_subw_le _ _ (invSucc_nonneg _))), R.ofQ_le (Q.le_trans (q_le_add _ _ (invSucc_nonneg _)) (Q.le_of_lt hy2))⟩⟩

/-- `|q − p| ≥ e` from `e ≤ p − q` or `e ≤ q − p`, in `R`. -/
theorem abs_ofQ_sub_ge {q p e : Q} (h : Q.Le e (p + -q)) : R.Le (R.ofQ e) (R.abs (R.ofQ q + -R.ofQ p)) :=
  R.le_trans (R.ofQ_le (Q.le_trans h (Q.le_trans (Q.le_abs_self _) (Q.le_of_eqv (Q.eqv_trans (Q.eqv_symm (Q.abs_neg _))
    (Q.abs_respects (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; ring)))))))
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq p)) R.ofQ_add))
      (R.abs_ofQ_eqv _))))

theorem abs_ofQ_sub_ge' {q p e : Q} (h : Q.Le e (q + -p)) : R.Le (R.ofQ e) (R.abs (R.ofQ q + -R.ofQ p)) :=
  R.le_trans (R.ofQ_le (Q.le_trans h (Q.le_abs_self _)))
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq p)) R.ofQ_add))
      (R.abs_ofQ_eqv _))))

include hx1 hx2 hy1 hy2 in
/-- Every boundary point is `Far px py E0`. -/
theorem bd_far (t : R) :
    Far px py E0 (hp r.y1 r.x1 r.x2 t) ∧ Far px py E0 (hp r.y2 r.x1 r.x2 t) ∧
    Far px py E0 (vp r.x1 r.y1 r.y2 t) ∧ Far px py E0 (vp r.x2 r.y1 r.y2 t) :=
  ⟨Or.inr (abs_ofQ_sub_ge (Q.sub_ge_of_lt_sub hy1)), Or.inr (abs_ofQ_sub_ge' (Q.sub_ge_of_lt_add hy2)),
   Or.inl (abs_ofQ_sub_ge (Q.sub_ge_of_lt_sub hx1)), Or.inl (abs_ofQ_sub_ge' (Q.sub_ge_of_lt_add hx2))⟩

theorem farw_norm {z : Cx} (h : Far px py E0 z) : R.Le (R.ofQ (invSucc E0)) (norm (z + -ctr px py)) := by
  rcases h with h | h
  · exact R.le_trans h (abs_re_le _)
  · exact R.le_trans h (abs_im_le _)

include hx1 hx2 hy1 hy2 in
theorem bd_low_p : BdLowF r (fun z => z + -ctr px py) E0 := fun t =>
  ⟨farw_norm (bd_far hx1 hx2 hy1 hy2 t).1, farw_norm (bd_far hx1 hx2 hy1 hy2 t).2.1,
   farw_norm (bd_far hx1 hx2 hy1 hy2 t).2.2.1, farw_norm (bd_far hx1 hx2 hy1 hy2 t).2.2.2⟩

/-! ## `∮ dz/(z − p) = 2πi` at the rational point -/

theorem one_der (r : Rct) : HasDerivOnD r.In (fun _ _ => ofR (R.ofQ 1)) (fun _ _ => ofR (R.ofQ 0)) (fun _ => 0) :=
  fun k _ h _ _ _ => R.le_of_eqv_of_le (norm_zero_eqv (eqv_trans (add_respects one_sub_one_alg (neg_respects (zero_mul_eqv h)))
    (eqv_trans (add_respects (eqv_refl _) neg_zero_eqv) (zero_add' _))))
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg k)) (norm_nonneg h))

theorem norm_zero_le0W : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 0)) :=
  R.le_of_eqv (R.eqv_trans (norm_zero_eqv (eqv_refl _)) (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide)))

include hM hx1 hx2 hy1 hy2 in
/-- The kernel integrand `1 · kern(z)` is uniformly continuous on the rectangle. -/
theorem ucs_one_kern (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M)) :
    UCS r.In (fun z => (fun _ => ofR (R.ofQ 1)) z * kern px py (E0 + 1) z) (fun k => kL (E0 + 1) (M + M) * (k + 1)) :=
  fun k z w hz hw h => R.le_of_eqv_of_le (norm_respects (add_respects (one_mul_eqv' _) (neg_respects (one_mul_eqv' _))))
    (kern_ucs px py (E0 + 1) (M + M) k z w (in_pbox_gen hM hz hpx hpy) (in_pbox_gen hM hw hpx hpy) h)

include hM hx1 hx2 hy1 hy2 in
/-- **`∮_{∂r} dz/(z − p) = 2πi`** for the rational point `p` with margins `1/(E₀+1)`. -/
theorem wind_lin_q (hM1 : 1 ≤ M) (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M)) {E' : Nat}
    (hE : 2 * (2 * E0 + 1) + 1 ≤ E') :
    Eqv (windI (linHolo hM (ctr_in hx1 hx2 hy1 hy2)) (E' + 1) hM) c2pi := by
  have hH := ucs_one_kern hM hx1 hx2 hy1 hy2 hpx hpy
  have cif := rect_cif (F := fun _ => ofR (R.ofQ 1)) (fun _ => eqv_refl _) (ucs_const r.In _) (one_der r)
    (fun _ _ => norm_one_le1) (fun _ _ => norm_zero_le0W) hM1 hpx hpy r (fun _ h => h) hM
    (fun z hz => in_pbox_gen hM hz hpx hpy) hx1 hx2 hy1 hy2 hH
  have pt : ∀ z, Far px py E0 z → Eqv (wF (fun z => z + -ctr px py) (fun _ => ofR (R.ofQ 1)) (E' + 1) z)
      ((fun _ => ofR (R.ofQ 1)) z * kern px py (E0 + 1) z) := fun z hz =>
    mul_respects (eqv_refl _) (eqv_trans (kern0_inv hE (farw_norm hz)) (eqv_symm (kern_eq_inv (far_dsq (Nat.le_refl _) hz) _)))
  refine eqv_trans (rint_congr_bd _ hH hM hM ?_ ?_) (eqv_trans cif (mul_one_eqv' _))
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (bd_far hx1 hx2 hy1 hy2 t).1
    · exact pt _ (bd_far hx1 hx2 hy1 hy2 t).2.1
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (bd_far hx1 hx2 hy1 hy2 t).2.2.1
    · exact pt _ (bd_far hx1 hx2 hy1 hy2 t).2.2.2

end Lin

/-! ## Rouché to the real point `z*` -/

theorem q_rou (E0 : Nat) : Q.Le (invSucc (4 * E0 + 3) + invSucc (2 * E0 + 1)) (invSucc E0) :=
  Q.le_trans (Q.add_le_add (invSucc_anti (by omega)) (Q.le_refl _)) (Q.le_of_eqv (invSucc_double E0))

section Rou
variable {r : Rct} {M : Nat} (hM : r.Bd M) {zs : Cx} (hzs : r.In zs) {px py : Q} {E0 : Nat}
  (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
  {d c' : Nat} (hδ : R.Le (norm (zs + -ctr px py)) (R.ofQ (invSucc d)))
  (hdc : Q.Le (invSucc d + invSucc c') (invSucc E0))

include hx1 hx2 hy1 hy2 hδ hdc in
/-- **Rouché's condition** between `z − z*` and `z − p` on `∂r`: `‖z* − p‖ ≤ 1/(d+1)` and
  `1/(d+1) + 1/(c'+1) ≤ 1/(E₀+1)`, the margin of `p`. -/
theorem lin_rou : BdRou r (fun z => z + -zs) (fun z => z + -ctr px py) c' := by
  have pt : ∀ z, Far px py E0 z → R.Le (norm ((z + -zs) + -(z + -ctr px py)) + R.ofQ (invSucc c'))
      (norm (z + -ctr px py)) := fun z hz =>
    R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.eqv_trans (norm_respects (lin_diff_alg z zs _)) (norm_sub_comm _ _)) hδ)
      (R.le_refl _)) (R.le_trans (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le hdc)) (farw_norm hz))
  exact fun t => ⟨pt _ (bd_far hx1 hx2 hy1 hy2 t).1, pt _ (bd_far hx1 hx2 hy1 hy2 t).2.1,
    pt _ (bd_far hx1 hx2 hy1 hy2 t).2.2.1, pt _ (bd_far hx1 hx2 hy1 hy2 t).2.2.2⟩

theorem low_of_rou {r : Rct} {F G : Cx → Cx} {c : Nat} (hR : BdRou r F G c) : BdLowF r F c := fun t =>
  ⟨R.le_trans (low_hom norm_one_mq1 (hR t).1) (R.le_of_eqv (norm_respects (rh1one _ _))),
   R.le_trans (low_hom norm_one_mq1 (hR t).2.1) (R.le_of_eqv (norm_respects (rh1one _ _))),
   R.le_trans (low_hom norm_one_mq1 (hR t).2.2.1) (R.le_of_eqv (norm_respects (rh1one _ _))),
   R.le_trans (low_hom norm_one_mq1 (hR t).2.2.2) (R.le_of_eqv (norm_respects (rh1one _ _)))⟩

include hx1 hx2 hy1 hy2 hδ hdc in
/-- `|z − z*| ≥ 1/(c'+1)` on `∂r`. -/
theorem lin_low : BdLowF r (fun z => z + -zs) c' := low_of_rou (lin_rou hx1 hx2 hy1 hy2 hδ hdc)

theorem c'_le_E0 {d c' E0 : Nat} (hdc : Q.Le (invSucc d + invSucc c') (invSucc E0)) : E0 ≤ c' := by
  unfold Q.Le invSucc at hdc; simp only [add_num, add_den] at hdc; push_cast at hdc
  have h2 : ((d : Int) + 1) * ((E0 : Int) + 1) ≤ (1 * ((c' : Int) + 1) + 1 * ((d : Int) + 1)) * ((E0 : Int) + 1) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have A : ((d : Int) + 1) * ((E0 : Int) + 1) ≤ ((d : Int) + 1) * ((c' : Int) + 1) :=
    calc _ ≤ _ := h2
      _ ≤ 1 * (((d : Int) + 1) * ((c' : Int) + 1)) := hdc
      _ = _ := by ring
  have := Int.le_of_mul_le_mul_left A (by omega)
  omega

include hM hzs hx1 hx2 hy1 hy2 hδ hdc in
/-- **`∮_{∂r} dz/(z − z*) = 2πi`.** -/
theorem wind_lin (hM1 : 1 ≤ M) (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M)) {E' : Nat}
    (hE : 2 * (2 * c' + 1) + 1 ≤ E') :
    Eqv (windI (linHolo hM hzs) (E' + 1) hM) c2pi :=
  eqv_trans (rouche (linHolo hM hzs) (linHolo hM (ctr_in hx1 hx2 hy1 hy2)) hE hM hM1 (lin_rou hx1 hx2 hy1 hy2 hδ hdc))
    (wind_lin_q hM hx1 hx2 hy1 hy2 hM1 hpx hpy (Nat.le_trans (by have := c'_le_E0 hdc; omega) hE))

end Rou

/-! ## The winding number does not depend on the kernel modulus -/

theorem windI_mod {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') {c E1 E2 M : Nat} (h1 : 2 * (2 * c + 1) + 1 ≤ E1)
    (h2 : 2 * (2 * c + 1) + 1 ≤ E2) (hM : r.Bd M) (hlow : BdLowF r F c) :
    Eqv (windI h (E1 + 1) hM) (windI h (E2 + 1) hM) :=
  have pt : ∀ z, R.Le (R.ofQ (invSucc c)) (norm (F z)) → Eqv (wF F F' (E1 + 1) z) (wF F F' (E2 + 1) z) := fun z hz =>
    mul_respects (eqv_refl _) (eqv_trans (kern0_inv h1 hz) (eqv_symm (kern0_inv h2 hz)))
  rint_congr_bd (h.ucs (E1 + 1)).2 (h.ucs (E2 + 1)).2 hM hM
    (fun y t hy => by
      rcases hy with rfl | rfl
      · exact pt _ (hlow t).1
      · exact pt _ (hlow t).2.1)
    (fun x t hx => by
      rcases hx with rfl | rfl
      · exact pt _ (hlow t).2.2.1
      · exact pt _ (hlow t).2.2.2)

/-! ## `∮ F'/F = 2πi + ∮ G'/G` at a zero -/

/-- **Dividing out a zero**: with `F = (z − z*) G` (W578), `∮_{∂r} F'/F = 2πi + ∮_{∂r} G'/G`. The point
  `z*` comes with a rational approximation `p` within `1/(4E₀+4)` whose margins to the sides are `1/(E₀+1)`. -/
theorem wind_div {r rB : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') (hB : HoloR rB F F') {z0 : Cx} {L' : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))
    (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)
    {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {zs : Cx} (hzs : r.In zs) (h0 : Eqv (F zs) (ofR (R.ofQ 0)))
    {px py : Q} {E0 : Nat} (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M))
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
    {d c' : Nat} (hδ : R.Le (norm (zs + -ctr px py)) (R.ofQ (invSucc d)))
    (hdc : Q.Le (invSucc d + invSucc c') (invSucc E0)) {c : Nat} (hlow : BdLowF r F c) :
    Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM)
      (c2pi + windI (Gq_holo hB z0 L' hsub (hin zs hzs) hin) (2 * (2 * ((2 * M + 2 * M) * (c + 1) + c) + 1) + 1 + 1) hM) :=
  eqv_trans (windI_mul hF (linHolo hM hzs) (Gq_holo hB z0 L' hsub (hin zs hzs) hin) hM
    (fun z hz => Gq_eq hB z0 L' hsub (hin zs hzs) h0 (hin z hz))
    (fun z hz => Gq_eq' hB z0 L' hsub (hin zs hzs) hin hM hzs h0 hF hz)
    (lin_low hx1 hx2 hy1 hy2 hδ hdc) (Gq_low hB z0 L' hsub (hin zs hzs) hin hM hzs h0 hM1 hlow) hlow)
    (add_respects (wind_lin hM hzs hx1 hx2 hy1 hy2 hδ hdc hM1 hpx hpy (Nat.le_refl _)) (eqv_refl _))

end Cx

end TDLean.Constructive
