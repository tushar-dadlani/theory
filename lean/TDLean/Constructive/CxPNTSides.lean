/-
  TDLean.Constructive.CxPNTSides -- **W302a: tools for the sides of the `ψ₁` contour**.

  * `Cx.kern_far_gen`: `‖1/(z − p)‖ ≤ 2/D` (any kernel radius) at distance `D ≥ 1` in one coordinate.
  * `Cx.rint_sub_right2`: `∮` minus its right side, with separate bounds on the horizontal sides and the left side.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPNTCont

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `‖kern p q (E+1) z‖ ≤ 2/D` at distance `D ≥ 1` from `p + iq` in one coordinate. -/
theorem kern_far_gen {px py : Q} (E : Nat) {D : Nat} (hD : 1 ≤ D) {z : Cx}
    (h : R.Le (R.ofQ (mq D)) (R.abs (z.re + -R.ofQ px)) ∨ R.Le (R.ofQ (mq D)) (R.abs (z.im + -R.ofQ py))) :
    R.Le (norm (kern px py (E + 1) z)) (R.ofQ (mq 2 * Q.inv (mq D) (mq_pos D hD))) := by
  have h1 : Q.Le (invSucc 0) (mq D) := by unfold Q.Le invSucc mq ofInt; push_cast; omega
  have hfar : Far px py 0 z := by
    rcases h with h | h
    · exact Or.inl (R.le_trans (R.ofQ_le h1) h)
    · exact Or.inr (R.le_trans (R.ofQ_le h1) h)
  have hm := kern_mul (far_dsq (Nat.zero_le E) hfar)
  have hd : R.Le (R.ofQ (mq D)) (norm (z + -ctr px py)) := by
    change R.Le _ (R.abs (z.re + -R.ofQ px) + R.abs (z.im + -R.ofQ py))
    rcases h with h | h
    · exact R.le_trans h (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (z.re + -R.ofQ px)] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.abs_nonneg _)))
    · exact R.le_trans h (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (z.im + -R.ofQ py)] (e1 := .var 0)
        (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add (R.abs_nonneg _) (R.le_refl _)))
  exact norm_invW_le hm (mq_pos D hD) hd

/-- `‖kern p q (E+1) z‖ ≤ 2(K+1)` where `z` is at distance `1/(K+1)` from `p + iq` (any `E ≥ K`). -/
theorem kern_near_gen {px py : Q} {K E : Nat} (hKE : K ≤ E) {z : Cx} (h : Far px py K z) :
    R.Le (norm (kern px py (E + 1) z)) (R.ofQ (mq (2 * (K + 1)))) :=
  R.le_of_eqv_of_le (norm_respects (kern_eq_inv (far_dsq hKE h) ⟨K, far_norm h⟩))
    (norm_inv_le _ ⟨K, far_norm h⟩)

/-- **`∮` minus the right side**, with a bound `eh` on the horizontal sides and `ev` on the left side. -/
theorem rint_sub_right2 {F : Cx → Cx} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    {eh ev : R} (heh : R.Le (R.ofQ 0) eh) (hev : R.Le (R.ofQ 0) ev)
    (hb : ∀ t, R.Le (norm (F (hp r.y1 r.x1 r.x2 t))) eh ∧ R.Le (norm (F (hp r.y2 r.x1 r.x2 t))) eh ∧
      R.Le (norm (F (vp r.x1 r.y1 r.y2 t))) ev) :
    R.Le (norm (rint F r hF hM + -intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI)
        (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2))
      ((eh * R.ofQ (Q.abs (r.x2 - r.x1)) + eh * R.ofQ (Q.abs (r.x2 - r.x1))) +
        (eh * R.ofQ (Q.abs (r.x2 - r.x1)) + eh * R.ofQ (Q.abs (r.x2 - r.x1))) +
        (ev * R.ofQ (Q.abs (r.y2 - r.y1)) + ev * R.ofQ (Q.abs (r.y2 - r.y1)))) := by
  have b1 := intI_bound_R (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 heh fun t _ => (hb t).1
  have b3 := intI_bound_R (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) M) hM.x1 hM.x2 heh fun t _ => (hb t).2.1
  have b4 := intI_bound_R (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M) hM.y1 hM.y2 hev fun t _ =>
    R.le_trans (norm_mul_cI _) (hb t).2.2
  exact R.le_of_eqv_of_le (norm_respects (sub_right_alg _ _ _ _)) (R.le_trans (norm3 _ _ _)
    (R.add_le_add (R.add_le_add b1 b3) b4))

/-! ### Pointwise bounds on the sides -/

/-- `2/(T+2)` as a rational. -/
abbrev tw (T : Nat) : Q := mq 2 * Q.inv (mq (T + 2)) (mq_pos (T + 2) (by omega))

theorem tw_nonneg (T : Nat) : Q.Le 0 (tw T) := by
  unfold tw Q.inv mq ofInt Q.Le; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem tw_le_one (T : Nat) : Q.Le (tw T) 1 := by
  unfold tw Q.inv mq ofInt Q.Le; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

/-- The bound of `gz` where `Re s · log X ≤ σ log X`. -/
abbrev gzB (N : Nat) (σ : Q) (k : R) : R :=
  R.ofQ (mq (N + 1)) * (R.ofQ (mq 2) * R.exp (R.ofQ σ * R.lnat N)) * k

theorem gz_bd (N : Nat) {σ : Q} {z : Cx} {k : R} (hre : R.Le (z.re * R.lnat N) (R.ofQ σ * R.lnat N))
    (hk : R.Le (norm (pk2 z)) k) : R.Le (norm (gz N z)) (gzB N σ k) := by
  have hX : R.Le (norm (ofR (R.ofQ (mq (N + 1))))) (R.ofQ (mq (N + 1))) :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))
  unfold gz
  exact R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 hX (ePow_bd hre)
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) hk
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))
    (norm_nonneg _))

theorem Fz_bd (N T j : Nat) {z : Cx} {A k : R} {σ : Q} (hq : R.Le (norm (qTot T z)) (R.ofQ (mq (QB T))))
    (hk1 : R.Le (norm (kern 1 0 (pE1 T j + 1) z)) A)
    (hre : R.Le (z.re * R.lnat N) (R.ofQ σ * R.lnat N)) (hk : R.Le (norm (pk2 z)) k) :
    R.Le (norm (Fz N T j z)) ((R.ofQ (mq (QB T)) + A) * gzB N σ k) := by
  unfold Fz
  exact R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_add_le _ _) (R.add_le_add hq hk1)) (gz_bd N hre hk)
    (R.le_trans (norm_nonneg _) (R.le_trans (norm_add_le _ _) (R.add_le_add hq hk1))) (norm_nonneg _))

/-- **A horizontal side**: `|Im z| = T+2`. -/
theorem horiz_bd (N T j : Nat) {z : Cx} (hz : (zcR T j).In z)
    (him : R.Le (R.ofQ (mq (T + 2))) (R.abs (z.im + -R.ofQ 0))) :
    R.Le (norm (Fz N T j z)) ((R.ofQ (mq (QB T)) + R.ofQ (tw T)) * gzB N (cj j) (R.ofQ (tw T) * R.ofQ (tw T))) :=
  Fz_bd N T j (qTot_bd T j hz) (kern_far_gen (pE1 T j) (by omega) (Or.inr him))
    (reℓ_le_pos (R.lnat_nonneg N) hz.1.2)
    (R.le_trans (norm_mul_le _ _) (rmul_le2 (kern_far_gen 1 (by omega) (Or.inr him)) (kern_far_gen 1 (by omega) (Or.inr him))
      (R.ofQ_le (tw_nonneg T)) (norm_nonneg _)))

/-- **The left side**: `Re z = 1 − δ/2`. -/
theorem left_bd (N T j : Nat) {z : Cx} (hz : (zcR T j).In z) (hre : R.Eqv z.re (R.ofQ (1 + -(invSucc 1 * zdT T)))) :
    R.Le (norm (Fz N T j z)) ((R.ofQ (mq (QB T)) + R.ofQ (mq (2 * (pE1 T j + 1)))) *
      gzB N (1 + -(invSucc 1 * zdT T)) (R.ofQ (mq (2 * (1 + 1))) * R.ofQ (mq (2 * (1 + 1))))) := by
  have hfar : Far 1 0 (pE1 T j) z :=
    Or.inl (farHi (Q.le_of_lt (e1_x1 T j)) (R.le_of_eqv hre))
  exact Fz_bd N T j (qTot_bd T j hz) (kern_near_gen (Nat.le_refl _) hfar)
    (R.le_of_eqv (R.mul_respects hre (R.eqv_refl _)))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 (kern_near_gen (Nat.le_refl 1) (far0 hz))
      (kern_near_gen (Nat.le_refl 1) (farm1 hz)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))

end Cx

end TDLean.Constructive
