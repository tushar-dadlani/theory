/-
  TDLean.Constructive.CxPerronB -- **W298b: bounds on the sides of the Perron rectangles**.

  * `ePow_bd`: `‖y^z‖ ≤ 2 e^{cℓ}` where `Re z · ℓ ≤ cℓ`.
  * `kern_bd_far`: `‖1/(z − p)‖ ≤ 2/D` where `|Im z| ≥ D` or `|Re z − p| ≥ D` (`D ≥ 1`).
  * `rint_sub_right`, `rint_add_left`: `∮` minus its right side (plus its left side) is the sum of the
    other three sides, bounded side by side.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPerronA
import TDLean.Constructive.CxRootSum

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ### Pointwise bounds -/

theorem mulofR_re (z : Cx) (ℓ : R) : R.Eqv (z * ofR ℓ).re (z.re * ℓ) := by
  change R.Eqv (z.re * ℓ + -(z.im * R.ofQ 0)) (z.re * ℓ)
  exact RE.eqv [z.re, z.im, ℓ] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
    (e2 := .mul (.var 0) (.var 2)) fun v => by qr2

/-- **`‖y^z‖ ≤ 2 e^{cℓ}`** where `Re z · ℓ ≤ cℓ`. -/
theorem ePow_bd {ℓ : R} {z : Cx} {c : Q} (h : R.Le (z.re * ℓ) (R.ofQ c * ℓ)) :
    R.Le (norm (ePow ℓ z)) (R.ofQ (mq 2) * R.exp (R.ofQ c * ℓ)) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_ofQ (ofInt_nonneg 2)
    (R.exp_mono (R.le_trans (R.le_of_eqv (mulofR_re z ℓ)) h)))

/-- `Re z ≤ c`, `ℓ ≥ 0` ⇒ `Re z · ℓ ≤ cℓ`. -/
theorem reℓ_le_pos {ℓ x : R} {c : Q} (hℓ : R.Le (R.ofQ 0) ℓ) (hx : R.Le x (R.ofQ c)) :
    R.Le (x * ℓ) (R.ofQ c * ℓ) := R.mul_le_mul_nonneg hx hℓ

/-- `Re z ≥ c`, `ℓ ≤ 0` ⇒ `Re z · ℓ ≤ cℓ`. -/
theorem reℓ_le_neg {ℓ x : R} {c : Q} (hℓ : R.Le ℓ (R.ofQ 0)) (hx : R.Le (R.ofQ c) x) :
    R.Le (x * ℓ) (R.ofQ c * ℓ) := by
  have h0 : R.Le (R.ofQ 0) (-ℓ) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0))
    fun v => by qr2)) (R.neg_le_neg hℓ)
  have := R.mul_le_mul_nonneg hx h0
  refine R.le_trans (R.le_of_eqv (RE.eqv [x, ℓ] (e1 := .mul (.var 0) (.var 1)) (e2 := .neg (.mul (.var 0) (.neg (.var 1))))
    fun v => by qr2)) (R.le_trans (R.neg_le_neg this) (R.le_of_eqv (RE.eqv [ℓ]
      (e1 := .neg (.mul (.const c) (.neg (.var 0)))) (e2 := .mul (.const c) (.var 0)) fun v => by qr2)))

theorem mq_pos (D : Nat) (hD : 1 ≤ D) : 0 < (mq D).num := by
  show (0 : Int) < (D : Int); omega

/-- **`‖kern p q 1 z‖ ≤ 2/D`** where `z` is at distance `D ≥ 1` from `p + iq` in one coordinate. -/
theorem kern_bd_far {px py : Q} {D : Nat} (hD : 1 ≤ D) {z : Cx}
    (h : R.Le (R.ofQ (mq D)) (R.abs (z.re + -R.ofQ px)) ∨ R.Le (R.ofQ (mq D)) (R.abs (z.im + -R.ofQ py))) :
    R.Le (norm (kern px py (0 + 1) z)) (R.ofQ (mq 2 * Q.inv (mq D) (mq_pos D hD))) := by
  have h1 : Q.Le (invSucc 0) (mq D) := by unfold Q.Le invSucc mq ofInt; push_cast; omega
  have hfar : Far px py 0 z := by
    rcases h with h | h
    · exact Or.inl (R.le_trans (R.ofQ_le h1) h)
    · exact Or.inr (R.le_trans (R.ofQ_le h1) h)
  have hm := kern_mul (far_dsq (Nat.le_refl 0) hfar)
  have hd : R.Le (R.ofQ (mq D)) (norm (z + -ctr px py)) := by
    change R.Le _ (R.abs (z.re + -R.ofQ px) + R.abs (z.im + -R.ofQ py))
    rcases h with h | h
    · exact R.le_trans h (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (z.re + -R.ofQ px)] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.abs_nonneg _)))
    · exact R.le_trans h (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (z.im + -R.ofQ py)] (e1 := .var 0)
        (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add (R.abs_nonneg _) (R.le_refl _)))
  exact norm_invW_le hm (mq_pos D hD) hd

/-! ### `∮` minus one side -/

theorem sub_right_alg (a b c d : Cx) : Eqv (a + b + -c + -d + -b) (a + -c + -d) :=
  ⟨RE.eqv [a.re, b.re, c.re, d.re] (e1 := .add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
      (.neg (.var 1))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.var 3))) fun v => by qr2,
   RE.eqv [a.im, b.im, c.im, d.im] (e1 := .add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
      (.neg (.var 1))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.var 3))) fun v => by qr2⟩

theorem add_left_alg (a b c d : Cx) : Eqv (a + b + -c + -d + d) (a + b + -c) :=
  ⟨RE.eqv [a.re, b.re, c.re, d.re] (e1 := .add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
      (.var 3)) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) fun v => by qr2,
   RE.eqv [a.im, b.im, c.im, d.im] (e1 := .add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
      (.var 3)) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) fun v => by qr2⟩

theorem norm3 (a c d : Cx) : R.Le (norm (a + -c + -d)) (norm a + norm c + norm d) :=
  R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _)))) (R.le_of_eqv (norm_neg _)))

theorem norm3' (a b c : Cx) : R.Le (norm (a + b + -c)) (norm a + norm b + norm c) :=
  R.le_trans (norm_add_le _ _) (R.add_le_add (norm_add_le _ _) (R.le_of_eqv (norm_neg _)))

/-- **`∮` minus the right side**, bounded by the other three sides. -/
theorem rint_sub_right {F : Cx → Cx} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    {e : R} (he : R.Le (R.ofQ 0) e)
    (hb : ∀ t, R.Le (norm (F (hp r.y1 r.x1 r.x2 t))) e ∧ R.Le (norm (F (hp r.y2 r.x1 r.x2 t))) e ∧
      R.Le (norm (F (vp r.x1 r.y1 r.y2 t))) e) :
    R.Le (norm (rint F r hF hM + -intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI)
        (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2))
      ((e * R.ofQ (Q.abs (r.x2 - r.x1)) + e * R.ofQ (Q.abs (r.x2 - r.x1))) +
        (e * R.ofQ (Q.abs (r.x2 - r.x1)) + e * R.ofQ (Q.abs (r.x2 - r.x1))) +
        (e * R.ofQ (Q.abs (r.y2 - r.y1)) + e * R.ofQ (Q.abs (r.y2 - r.y1)))) := by
  have b1 := intI_bound_R (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 he fun t _ => (hb t).1
  have b3 := intI_bound_R (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) M) hM.x1 hM.x2 he fun t _ => (hb t).2.1
  have b4 := intI_bound_R (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M) hM.y1 hM.y2 he fun t _ =>
    R.le_trans (norm_mul_cI _) (hb t).2.2
  exact R.le_of_eqv_of_le (norm_respects (sub_right_alg _ _ _ _)) (R.le_trans (norm3 _ _ _)
    (R.add_le_add (R.add_le_add b1 b3) b4))

/-- **`∮` plus the left side**, bounded by the other three sides. -/
theorem rint_add_left {F : Cx → Cx} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    {e : R} (he : R.Le (R.ofQ 0) e)
    (hb : ∀ t, R.Le (norm (F (hp r.y1 r.x1 r.x2 t))) e ∧ R.Le (norm (F (hp r.y2 r.x1 r.x2 t))) e ∧
      R.Le (norm (F (vp r.x2 r.y1 r.y2 t))) e) :
    R.Le (norm (rint F r hF hM + intI (fun t => F (vp r.x1 r.y1 r.y2 t) * cI)
        (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M) hM.y1 hM.y2))
      ((e * R.ofQ (Q.abs (r.x2 - r.x1)) + e * R.ofQ (Q.abs (r.x2 - r.x1))) +
        (e * R.ofQ (Q.abs (r.y2 - r.y1)) + e * R.ofQ (Q.abs (r.y2 - r.y1))) +
        (e * R.ofQ (Q.abs (r.x2 - r.x1)) + e * R.ofQ (Q.abs (r.x2 - r.x1)))) := by
  have b1 := intI_bound_R (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 he fun t _ => (hb t).1
  have b2 := intI_bound_R (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2 he fun t _ =>
    R.le_trans (norm_mul_cI _) (hb t).2.2
  have b3 := intI_bound_R (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) M) hM.x1 hM.x2 he fun t _ => (hb t).2.1
  exact R.le_of_eqv_of_le (norm_respects (add_left_alg _ _ _ _)) (R.le_trans (norm3' _ _ _)
    (R.add_le_add (R.add_le_add b1 b2) b3))

end Cx

end TDLean.Constructive
