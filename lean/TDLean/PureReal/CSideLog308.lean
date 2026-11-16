/-
  TDLean.PureReal.CSideLog308 -- **H301: `log |F|` along a horizontal side, and its derivative, with no axioms at all** (the parts of `TDLean.Constructive.CxSideLog` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave401.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CDerivIQ308
import TDLean.PureReal.CMomentExact308
import TDLean.PureReal.CTuringNum308
import TDLean.PureReal.CWindMoment308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

/-! ## Uniform continuity: sums, products, the linear factor -/

theorem R.ucOn_add {f g : R → R} {M : Nat} {ωf ωg : Nat → Nat} (hf : R.UCOn f M ωf) (hg : R.UCOn g M ωg) :
    R.UCOn (fun x => f x + g x) M (fun k => ωf (2 * k + 1) + ωg (2 * k + 1)) := fun k x y hx hy hxy => by
  have e : R.Eqv (f x + g x + -(f y + g y)) ((f x + -f y) + (g x + -g y)) :=
    RE.eqvQ [f x, g x, f y, g y] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) (by decide +kernel)
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (hf _ x y hx hy (R.small_mono hxy (Nat.le_add_right _ _))) (hg _ x y hx hy (R.small_mono hxy (Nat.le_add_left _ _))))
    (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (Q.le_of_eqv (Q.invSucc_double k))))))

theorem R.ucOn_mul {f g : R → R} {M Bf Bg : Nat} {ωf ωg : Nat → Nat} (hf : R.UCOn f M ωf) (hg : R.UCOn g M ωg)
    (bf : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (f x)) (R.ofQ (qn Bf)))
    (bg : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (g x)) (R.ofQ (qn Bg))) :
    R.UCOn (fun x => f x * g x) M (fun k => ωf (Bg * (2 * k + 1 + 1)) + ωg (Bf * (2 * k + 1 + 1))) :=
  fun k x y hx hy hxy => by
  have e : R.Eqv (f x * g x + -(f y * g y)) (f x * (g x + -g y) + g y * (f x + -f y)) :=
    RE.eqvQ [f x, g x, f y, g y] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
      (e2 := .add (.mul (.var 0) (.add (.var 1) (.neg (.var 3)))) (.mul (.var 3) (.add (.var 0) (.neg (.var 2))))) (by decide +kernel)
  have d1 := hg _ x y hx hy (R.small_mono hxy (Nat.le_add_left _ _))
  have d2 := hf _ x y hx hy (R.small_mono hxy (Nat.le_add_right _ _))
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (R.abs_mul_le_of (Q.ofNat_nonneg _) (bf x hx)) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) d1))
    (R.le_trans (R.abs_mul_le_of (Q.ofNat_nonneg _) (bg y hy)) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) d2))) ?_))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_symm (C.ofQ_mul2 _ _)) (R.eqv_symm (C.ofQ_mul2 _ _)))
    R.ofQ_add)) (R.ofQ_le ?_)
  exact Q.le_trans (Q.add_le_add (Q.ofNat_mul_invSucc_le (S := Bf) (Nat.le_succ _)) (Q.ofNat_mul_invSucc_le (S := Bg) (Nat.le_succ _)))
    (Q.le_of_eqv (Q.invSucc_double k))

theorem R.ucOn_lin (c : Q) (M : Nat) : R.UCOn (fun x => x + -R.ofQ c) M (fun k => k) := fun k x y _ _ hxy =>
  R.le_of_eqv_of_le (R.abs_respects (RE.eqvQ [x, y, R.ofQ c]
      (e1 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
      (e2 := .add (.var 0) (.neg (.var 1)))
      (by decide +kernel))) hxy

/-! ## Derivatives at rational points: a half, and congruence -/

theorem R.HasDerivIQ.half {F f : R → R} {a b : Q} {ω : Nat → Nat} (h : R.HasDerivIQ F f a b ω) :
    R.HasDerivIQ (fun x => R.ofQ C.qhalf * F x) (fun x => R.ofQ C.qhalf * f x) a b ω := by
  intro k t t' ha htt hb hsm
  have hq : Q.Le 0 C.qhalf := Q.invSucc_nonneg 1
  have e : R.Eqv (R.ofQ C.qhalf * F (R.ofQ t') + -(R.ofQ C.qhalf * F (R.ofQ t)) + -((R.ofQ C.qhalf * f (R.ofQ t)) * (R.ofQ t' + -R.ofQ t)))
      (R.ofQ C.qhalf * (F (R.ofQ t') + -F (R.ofQ t) + -(f (R.ofQ t) * (R.ofQ t' + -R.ofQ t)))) :=
    RE.eqvQ [F (R.ofQ t'), F (R.ofQ t), f (R.ofQ t), R.ofQ t' + -R.ofQ t, R.ofQ C.qhalf]
      (e1 := .add (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 4) (.var 1))))
        (.neg (.mul (.mul (.var 4) (.var 2)) (.var 3))))
      (e2 := .mul (.var 4) (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))))
      (by decide +kernel)
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of hq (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le hq))))
    (R.le_trans (R.mul_le_mul_ofQ hq (h k t t' ha htt hb hsm)) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ t' + -R.ofQ t)] (e1 := .mul (.const C.qhalf) (.mul (.const (invSucc k)) (.var 0)))
    (e2 := .mul (.const (C.qhalf * invSucc k)) (.var 0)) fun vv => by show Q.Eqv ((C.qhalf) * ((invSucc k) * (vv 0))) ((C.qhalf * invSucc k) * (vv 0)); generalize vv 0 = v0; pring)) ?_
  refine R.mul_le_mul_right_r (R.ofQ_le ?_) (R.abs_nonneg _)
  exact Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc 1 * invSucc k) (invSucc (2 * k + 1)) by pring))
    (Q.invSucc_anti (Nat.le_succ_of_le (Nat.two_mul k ▸ Nat.le_add_left k k)))

/-- The derivative may be replaced by one equal to it at the rational points of `[a, b]`. -/
theorem R.HasDerivIQ.congr_fn {F f g : R → R} {a b : Q} {ω : Nat → Nat} (h : R.HasDerivIQ F f a b ω)
    (e : ∀ t : Q, Q.Le a t → Q.Le t b → R.Eqv (f (R.ofQ t)) (g (R.ofQ t))) : R.HasDerivIQ F g a b ω :=
  fun k t t' ha htt hb hsm => R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects (R.mul_respects (R.eqv_symm (e t ha (Q.le_trans htt hb))) (R.eqv_refl _))))) (h k t t' ha htt hb hsm)

namespace C

/-! ## `|F|²` and `log |F|` along a horizontal side -/

/-- `|F(t + iy)|²` on the clamped side. -/
abbrev sideKs (F : C → C) (r : Rct) (y : Q) (x : R) : R := normSq (F (hp y r.x1 r.x2 x))

/-- **`log |F(t + iy)|`** on the clamped side. -/
abbrev sideUs (F : C → C) (r : Rct) (y : Q) (c : Nat) (x : R) : R := R.ofQ C.qhalf * R.logC (c2i c) (sideKs F r y x)

/-- The real part of the total winding integrand along the side. -/
abbrev sideWs (F F' : C → C) (m : Nat) (r : Rct) (y : Q) (x : R) : R := (wF F F' m (hp y r.x1 r.x2 x)).re

theorem q_c2i (c : Nat) : Q.Eqv (invSucc (c2i c)) (invSucc 1 * (invSucc c * invSucc c)) := by
  unfold c2i; pring

theorem normSq_bd {u : C} {B : Nat} (h : R.Le (n1 u) (R.ofQ (qn B))) : R.Le (R.abs (normSq u)) (R.ofQ (qn (B * B))) :=
  R.le_trans (R.le_of_eqv (R.abs_of_nonneg' (normSq_nn u))) (R.le_trans (normSq_le_norm_sq u)
    (R.le_trans (rmul_le2 h h (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (R.le_of_eqv (mq_mul B B))))

theorem nsq_diff_alg (a b : C) :
    R.Eqv (normSq a + -normSq b) ((a.re + -b.re) * (a.re + b.re) + (a.im + -b.im) * (a.im + b.im)) :=
  RE.eqvQ [a.re, a.im, b.re, b.im] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.neg (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.var 2)))
      (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.var 3)))) (by decide +kernel)

section Side
variable {r : Rct} {F F' : C → C} (hF : HoloR r F F') {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2)

include hy1 hy2 in
theorem sideKs_bd (x : R) : R.Le (R.abs (sideKs F r y x)) (R.ofQ (qn (hF.B * hF.B))) :=
  normSq_bd (hF.bF _ (hp_in r hy1 hy2 x))

include hy1 hy2 in
/-- **`log |F|` is uniformly continuous along the side.** -/
theorem sideUs_ucOn {c : Nat} (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (F (hp y r.x1 r.x2 t)))) (M : Nat) :
    R.UCOn (sideUs F r y c) M (fun k => hF.ωF (lgL hF.B c * (2 * hF.B) * (k + 1))) :=
  logAbsU_ucOn (g := fun t => F (hp y r.x1 r.x2 t)) hlow (fun t => hF.bF _ (hp_in r hy1 hy2 t))
    (fun k x x' h => hF.uF k _ _ (hp_in r hy1 hy2 x) (hp_in r hy1 hy2 x') (R.le_trans (n1_hp_sub _ _ _ x x') h)) M

theorem mul_inv_re (g a : C) (ap : Apart0 a) :
    R.Eqv ((g * invA a ap).re) (g.re * (a.re * R.inv (normSq a) (normSqPB ap)) + -(g.im * -(a.im * R.inv (normSq a) (normSqPB ap)))) := by
  have e : (g * invA a ap).re = g.re * (a.re * R.inv (normSq a) (normSqPB ap) + -(-a.im * R.ofQ 0)) +
      -(g.im * (a.re * R.ofQ 0 + -a.im * R.inv (normSq a) (normSqPB ap))) := rfl
  rw [e]
  generalize R.inv (normSq a) (normSqPB ap) = I
  exact RE.eqvQ [g.re, g.im, a.re, a.im, I]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.neg (.var 3)) (.const 0)))))
      (.neg (.mul (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.neg (.var 3)) (.var 4))))))
    (e2 := .add (.mul (.var 0) (.mul (.var 2) (.var 4))) (.neg (.mul (.var 1) (.neg (.mul (.var 3) (.var 4))))))
    (by decide +kernel)

theorem side_w_alg (ar ai gr gi I : R) :
    R.Eqv (R.ofQ C.qhalf * (I * (R.ofQ 2 * (ar * gr + ai * gi)))) (gr * (ar * I) + -(gi * -(ai * I))) :=
  RE.eqvQ [ar, ai, gr, gi, I]
      (e1 := .mul (.const C.qhalf) (.mul (.var 4) (.mul (.const 2) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))))
      (e2 := .add (.mul (.var 2) (.mul (.var 0) (.var 4))) (.neg (.mul (.var 3) (.neg (.mul (.var 1) (.var 4))))))
      (by decide +kernel)

include hF hy1 hy2 in
/-- **`(log |F|)' = Re(F'/F)` along the side**, at the rational points of `[x₁, x₂]`. -/
theorem sideUs_deriv {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (F (hp y r.x1 r.x2 t)))) :
    ∃ ω, R.HasDerivIQ (sideUs F r y c) (sideWs F F' (E' + 1) r y) r.x1 r.x2 ω := by
  have hd := hp_derivI hF.der hF.eF hy1 hy2
  have hK := normSq_derivIQ (B := hF.B) (B' := hF.B') hd (fun t _ _ => hF.bF _ (hp_in r hy1 hy2 _))
    (fun t _ _ => hF.bF' _ (hp_in r hy1 hy2 _))
  have hlo : ∀ t, R.Le (R.ofQ (invSucc (c2i c))) (sideKs F r y t) := fun t => normSq_low (hlow t)
  have hGb : ∀ z, R.Le (R.abs z) (R.ofQ (qn (hF.B * hF.B + 1))) →
      R.Le (R.abs (R.invC (c2i c) z)) (R.ofQ (qn (c2i c + 1 + 2 * hF.B * hF.B'))) := fun z _ =>
    R.le_trans (R.invC_bound _ z) (R.ofQ_le (diq_le_of (Nat.le_add_right _ _)))
  have hGK : ∀ t : Q, Q.Le r.x1 t → Q.Le t r.x2 →
      R.Le (R.abs (R.ofQ 2 * ((F (hp y r.x1 r.x2 (R.ofQ t))).re * (F' (hp y r.x1 r.x2 (R.ofQ t))).re +
        (F (hp y r.x1 r.x2 (R.ofQ t))).im * (F' (hp y r.x1 r.x2 (R.ofQ t))).im)))
        (R.ofQ (qn (c2i c + 1 + 2 * hF.B * hF.B'))) := fun t _ _ => by
    have h02 : Q.Le 0 (2 : Q) := by unfold Q.Le; decide
    refine R.le_trans (R.abs_mul_le_of h02 (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le h02)))) ?_
    refine R.le_trans (R.mul_le_mul_ofQ h02 (R.le_trans (dot_le_B (hF.bF _ (hp_in r hy1 hy2 _)))
      (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) (hF.bF' _ (hp_in r hy1 hy2 _))))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 2) (.mul (.const (qn hF.B)) (.const (qn hF.B'))))
      (e2 := .const (qn (2 * hF.B * hF.B'))) fun vv => by show Q.Eqv ((2) * ((qn hF.B) * (qn hF.B'))) (qn (2 * hF.B * hF.B')); generalize hF.B = B; generalize hF.B' = B'; pring)) (R.ofQ_le (diq_le_of (Nat.le_add_left _ _)))
  have hC := R.HasDerivIQ.comp_pos (R.log_hasDeriv (c2i c) (hF.B * hF.B + 1)) hK (fun a b h => R.logC_respects _ h)
    (fun t _ _ => hlo _) (fun t _ _ => R.le_trans (sideKs_bd hF hy1 hy2 _) (R.ofQ_le (diq_le_of (Nat.le_succ _)))) hGb hGK
    (Nat.le_add_left 1 _)
  refine ⟨_, R.HasDerivIQ.congr_fn hC.half fun t _ _ => ?_⟩
  have hI : R.Eqv (R.invC (c2i c) (normSq (F (hp y r.x1 r.x2 (R.ofQ t))))) (R.inv (normSq (F (hp y r.x1 r.x2 (R.ofQ t)))) (normSqPB (⟨c, hlow (R.ofQ t)⟩ : Apart0 (F (hp y r.x1 r.x2 (R.ofQ t)))))) :=
    R.inv_resp _ _ (R.clamp_eqv (hlo _))
  have hk := kern0_inv hE (hlow (R.ofQ t))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hI (R.eqv_refl _))) ?_
  refine R.eqv_trans (side_w_alg _ _ _ _ _) ?_
  refine R.eqv_trans (R.eqv_symm (mul_inv_re (F' (hp y r.x1 r.x2 (R.ofQ t))) (F (hp y r.x1 r.x2 (R.ofQ t))) ⟨c, hlow (R.ofQ t)⟩)) ?_
  have h2 : R.Eqv (sideWs F F' (E' + 1) r y (R.ofQ t)) ((F' (hp y r.x1 r.x2 (R.ofQ t)) * invA (F (hp y r.x1 r.x2 (R.ofQ t))) ⟨c, hlow (R.ofQ t)⟩).re) :=
    (mul_respects (eqv_refl (F' (hp y r.x1 r.x2 (R.ofQ t)))) hk).1
  exact R.eqv_symm h2

end Side

end C

end TDLean.PureReal
