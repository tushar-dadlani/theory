/-
  TDLean.Constructive.CxSideV -- **the real part of the first moment along a vertical side** (W610, Turing's bound TB2,
  vertical sides).

  On the vertical side `s = x + it`, `t ∈ [y₁, y₂]`, `ds = i dt`, so `d/dt log F(x + it) = i F'/F`: the real part
  `V(t) = log |F(x + it)|` has derivative `−Im(F'/F)` (`Cx.sideUv_deriv`, as W607 with the path derivative `i F'`), and for
  a rational centre `c₀ = a + ib` the weighted integrand `(s − c₀) F'/F · i` has real part `−(x − a) Im(F'/F) − (t − b) Re(F'/F)`:

    **`Re ∫_{side} (s − c₀) F'/F ds = (x − a)(V(y₂) − V(y₁)) − ∫_{y₁}^{y₂} (t − b) Re(F'/F)(x + it) dt`**   (`Cx.sideV_re`).

  `Re(F'/F)(x + it) = d/dt arg F(x + it)`: on the right side `σ₁ ≥ 2` of the counting rectangle for `ξ` this is the
  explicit `Γ` contribution plus a small `ζ'/ζ` term, and the left side is its mirror image.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideRe
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `|F(x + it)|²` on the clamped vertical side. -/
abbrev sideKv (F : Cx → Cx) (r : Rct) (x : Q) (t : R) : R := normSq (F (vp x r.y1 r.y2 t))

/-- **`log |F(x + it)|`** on the clamped vertical side. -/
abbrev sideUv (F : Cx → Cx) (r : Rct) (x : Q) (c : Nat) (t : R) : R := R.ofQ qhalf * R.logC (c2i c) (sideKv F r x t)

theorem side_v_alg (ar ai fr fi I : R) :
    R.Eqv (R.ofQ qhalf * (I * (R.ofQ 2 * (ar * (fr * R.ofQ 0 + -(fi * R.ofQ 1)) + ai * (fr * R.ofQ 1 + fi * R.ofQ 0)))))
      (-(fr * -(ai * I) + fi * (ar * I))) :=
  RE.eqv [ar, ai, fr, fi, I]
    (e1 := .mul (.const qhalf) (.mul (.var 4) (.mul (.const 2) (.add
      (.mul (.var 0) (.add (.mul (.var 2) (.const 0)) (.neg (.mul (.var 3) (.const 1)))))
      (.mul (.var 1) (.add (.mul (.var 2) (.const 1)) (.mul (.var 3) (.const 0))))))))
    (e2 := .neg (.add (.mul (.var 2) (.neg (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.mul (.var 0) (.var 4))))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv qhalf
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul, show (2 : Q).num = 2 from rfl,
      show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring

theorem mul_inv_im (g a : Cx) (ap : Apart0 a) :
    R.Eqv ((g * inv a ap).im) (g.re * -(a.im * R.inv (normSq a) (normSqPB ap)) + g.im * (a.re * R.inv (normSq a) (normSqPB ap))) :=
  R.eqv_refl _

section Side
variable {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') {x : Q} (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2)

include hx1 hx2 in
theorem sideKv_bd (t : R) : R.Le (R.abs (sideKv F r x t)) (R.ofQ (mq (hF.B * hF.B))) :=
  normSq_bd (hF.bF _ (vp_in r hx1 hx2 t))

include hF hx1 hx2 in
/-- **`log |F|` is uniformly continuous along the vertical side.** -/
theorem sideUv_ucOn {c : Nat} (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (vp x r.y1 r.y2 t)))) (M : Nat) :
    R.UCOn (sideUv F r x c) M (fun k => hF.ωF (lgL hF.B c * (2 * hF.B) * (k + 1))) := fun k s s' hs hs' hss => by
  have hK := fun t => normSq_low (hlow t)
  have hKM : ∀ t, R.Le (R.abs (sideKv F r x t)) (R.ofQ (mq (hF.B * hF.B + 1))) := fun t =>
    R.le_trans (sideKv_bd hF hx1 hx2 t) (R.ofQ_le (ofInt_le (by omega)))
  have hL := R.log_lip (c := c2i c) (M := hF.B * hF.B + 1) (R.posBound_of_ge _ (hK s')) (R.posBound_of_ge _ (hK s))
    (hK s') (hK s) (hKM s') (hKM s)
  have e1 : R.Eqv (R.logC (c2i c) (sideKv F r x s)) (R.log (sideKv F r x s) (R.posBound_of_ge _ (hK s))) :=
    R.log_respects _ _ (R.clamp_eqv (hK s))
  have e2 : R.Eqv (R.logC (c2i c) (sideKv F r x s')) (R.log (sideKv F r x s') (R.posBound_of_ge _ (hK s'))) :=
    R.log_respects _ _ (R.clamp_eqv (hK s'))
  have hγ : R.Le (norm (F (vp x r.y1 r.y2 s) + -F (vp x r.y1 r.y2 s'))) (R.ofQ (invSucc (lgL hF.B c * (2 * hF.B) * (k + 1)))) :=
    hF.uF _ _ _ (vp_in r hx1 hx2 s) (vp_in r hx1 hx2 s') (R.le_trans (norm_vp_sub _ _ _ s s') hss)
  have hN := normSq_lip (hF.bF _ (vp_in r hx1 hx2 s)) (hF.bF _ (vp_in r hx1 hx2 s'))
  have hq : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
  have e : R.Eqv (sideUv F r x c s + -sideUv F r x c s')
      (R.ofQ qhalf * (R.log (sideKv F r x s) (R.posBound_of_ge _ (hK s)) + -R.log (sideKv F r x s') (R.posBound_of_ge _ (hK s')))) :=
    R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) e1) (R.neg_respects (R.mul_respects (R.eqv_refl _) e2)))
      (RE.eqv [R.log (sideKv F r x s) (R.posBound_of_ge _ (hK s)), R.log (sideKv F r x s') (R.posBound_of_ge _ (hK s'))]
        (e1 := .add (.mul (.const qhalf) (.var 0)) (.neg (.mul (.const qhalf) (.var 1))))
        (e2 := .mul (.const qhalf) (.add (.var 0) (.neg (.var 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring)
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of hq (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hq)))) ?_)
  refine R.le_trans (R.mul_le_mul_ofQ hq (R.le_trans hL (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans hN
    (R.mul_le_mul_ofQ (ofInt_nonneg _) hγ))))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const qhalf) (.mul (.const (mq (lgL hF.B c)))
      (.mul (.const (mq (2 * hF.B))) (.const (invSucc (lgL hF.B c * (2 * hF.B) * (k + 1)))))))
    (e2 := .const (qhalf * (mq (lgL hF.B c) * (mq (2 * hF.B) * invSucc (lgL hF.B c * (2 * hF.B) * (k + 1)))))) fun _ => Q.eqv_refl _))
    (R.ofQ_le ?_)
  have hX : Q.Le 0 (mq (lgL hF.B c) * (mq (2 * hF.B) * invSucc (lgL hF.B c * (2 * hF.B) * (k + 1)))) :=
    Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have hA : Q.Le (mq (lgL hF.B c) * (mq (2 * hF.B) * invSucc (lgL hF.B c * (2 * hF.B) * (k + 1)))) (invSucc k) := by
    refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := lgL hF.B c * (2 * hF.B))
      (p := lgL hF.B c * (2 * hF.B) * (k + 1)) (m := k) (Nat.le_succ _))
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring
  exact Q.le_trans (Q.le_of_le_of_eqv (Q.mul_le_mul (b := 1) hq (by unfold qhalf Q.Le; decide) hX (Q.le_refl _))
    (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring)) hA

include hF hx1 hx2 in
/-- **`(log |F(x + it)|)' = −Im(F'/F)`** at the rational points of `[y₁, y₂]`. -/
theorem sideUv_deriv {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (vp x r.y1 r.y2 t)))) :
    ∃ ω, R.HasDerivIQ (sideUv F r x c) (fun t => -(wF F F' (E' + 1) (vp x r.y1 r.y2 t)).im) r.y1 r.y2 ω := by
  have hd := vp_derivI hF.der hF.eF hx1 hx2
  have hcI : R.Le (norm cI) (R.ofQ (mq 1)) := R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const 1)))
    (e2 := .const (mq 1)) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)
  have hK := normSq_derivIQ (B := hF.B) (B' := hF.B' * 1) hd (fun t _ _ => hF.bF _ (vp_in r hx1 hx2 _))
    (fun t _ _ => bd_mul (hF.bF' _ (vp_in r hx1 hx2 _)) hcI)
  have hlo : ∀ t, R.Le (R.ofQ (invSucc (c2i c))) (sideKv F r x t) := fun t => normSq_low (hlow t)
  have hGb : ∀ z, R.Le (R.abs z) (R.ofQ (mq (hF.B * hF.B + 1))) →
      R.Le (R.abs (R.invC (c2i c) z)) (R.ofQ (mq (c2i c + 1 + 2 * hF.B * (hF.B' * 1)))) := fun z _ =>
    R.le_trans (R.invC_bound _ z) (R.ofQ_le (ofInt_le (by omega)))
  have hGK : ∀ t : Q, Q.Le r.y1 t → Q.Le t r.y2 →
      R.Le (R.abs (R.ofQ 2 * ((F (vp x r.y1 r.y2 (R.ofQ t))).re * (F' (vp x r.y1 r.y2 (R.ofQ t)) * cI).re +
        (F (vp x r.y1 r.y2 (R.ofQ t))).im * (F' (vp x r.y1 r.y2 (R.ofQ t)) * cI).im)))
        (R.ofQ (mq (c2i c + 1 + 2 * hF.B * (hF.B' * 1)))) := fun t _ _ => by
    have h02 : Q.Le 0 (2 : Q) := by unfold Q.Le; decide
    refine R.le_trans (R.abs_mul_le_of h02 (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le h02)))) ?_
    refine R.le_trans (R.mul_le_mul_ofQ h02 (R.le_trans (dot_le_B (hF.bF _ (vp_in r hx1 hx2 _)))
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (bd_mul (hF.bF' _ (vp_in r hx1 hx2 _)) hcI)))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 2) (.mul (.const (mq hF.B)) (.const (mq (hF.B' * 1)))))
      (e2 := .const (mq (2 * hF.B * (hF.B' * 1)))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; push_cast; iring)) (R.ofQ_le (ofInt_le (by omega)))
  have hC := R.HasDerivIQ.comp_pos (R.log_hasDeriv (c2i c) (hF.B * hF.B + 1)) hK (fun a b h => R.logC_respects _ h)
    (fun t _ _ => hlo _) (fun t _ _ => R.le_trans (sideKv_bd hF hx1 hx2 _) (R.ofQ_le (ofInt_le (by omega)))) hGb hGK
    (by omega)
  refine ⟨_, R.HasDerivIQ.congr_fn hC.half fun t _ _ => ?_⟩
  have hI : R.Eqv (R.invC (c2i c) (normSq (F (vp x r.y1 r.y2 (R.ofQ t)))))
      (R.inv (normSq (F (vp x r.y1 r.y2 (R.ofQ t)))) (normSqPB (⟨c, hlow (R.ofQ t)⟩ : Apart0 (F (vp x r.y1 r.y2 (R.ofQ t)))))) :=
    R.inv_resp _ _ (R.clamp_eqv (hlo _))
  have hk := kern0_inv hE (hlow (R.ofQ t))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hI (R.eqv_refl _))) ?_
  refine R.eqv_trans (side_v_alg _ _ _ _ _) ?_
  refine R.eqv_trans (R.neg_respects (R.eqv_symm (mul_inv_im (F' (vp x r.y1 r.y2 (R.ofQ t))) (F (vp x r.y1 r.y2 (R.ofQ t)))
    ⟨c, hlow (R.ofQ t)⟩))) ?_
  have h2 : R.Eqv ((wF F F' (E' + 1) (vp x r.y1 r.y2 (R.ofQ t))).im)
      ((F' (vp x r.y1 r.y2 (R.ofQ t)) * inv (F (vp x r.y1 r.y2 (R.ofQ t))) ⟨c, hlow (R.ofQ t)⟩).im) :=
    (mul_respects (eqv_refl (F' (vp x r.y1 r.y2 (R.ofQ t)))) hk).2
  exact R.neg_respects (R.eqv_symm h2)

end Side

end Cx

end TDLean.Constructive
