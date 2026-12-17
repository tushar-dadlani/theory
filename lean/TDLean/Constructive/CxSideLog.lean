/-
  TDLean.Constructive.CxSideLog -- **`log |F|` along a horizontal side, and its derivative** (W607, Turing's bound TB2, part 2).

  For `F` holomorphic on a rectangle `r` (`HoloR r F F'`) and a horizontal side at height `y`, `|F| ≥ 1/(c+1)` on it, with the
  clamped side path `γ(t) = F(hp y x₁ x₂ t)`:
  * `K(t) = |γ(t)|² ≥ 1/(2(c+1)²)` (`Cx.sideK_low`, from `normSq_ge_half`) and `K ≤ B²` (`Cx.sideKs_bd`);
  * **`U(t) = ½ log K(t) = log |F(t + iy)|`** (`Cx.sideUs`, the clamped logarithm, inactive on the side) is uniformly
    continuous on `[−M, M]` (`Cx.sideUs_ucOn`: `R.log_lip`, `|K(s) − K(t)| ≤ 2B ‖γ(s) − γ(t)‖`, `hp_uci`);
  * **`U' = Re(F'/F)` at the rational points of `[x₁, x₂]`** (`Cx.sideU_deriv`): the chain rule `R.HasDerivIQ.comp_pos`
    through `log` on `[1/(c₂+1), ∞)` and `Cx.normSq_derivIQ` give `½ · (1/K) · 2 Re(γ̄ γ')`, which is `Re(γ' · 1/γ)` and so the
    real part of the total integrand `wF` (`kern0_inv`) of the winding integrals.
  Generic: `R.ucOn_add`, `R.ucOn_mul`, `R.ucOn_lin`, `R.HasDerivIQ.half`, `R.HasDerivIQ.congr_fn`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDerivIQ
import TDLean.Constructive.CxWindMoment
import TDLean.Constructive.CxPolyLowAsm
import TDLean.Constructive.CxLogHolo
import TDLean.Constructive.CxStirTel
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Uniform continuity: sums, products, the linear factor -/

theorem R.ucOn_add {f g : R → R} {M : Nat} {ωf ωg : Nat → Nat} (hf : R.UCOn f M ωf) (hg : R.UCOn g M ωg) :
    R.UCOn (fun x => f x + g x) M (fun k => ωf (2 * k + 1) + ωg (2 * k + 1)) := fun k x y hx hy hxy => by
  have e : R.Eqv (f x + g x + -(f y + g y)) ((f x + -f y) + (g x + -g y)) :=
    RE.eqv [f x, g x, f y, g y] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (hf _ x y hx hy (R.small_mono hxy (Nat.le_add_right _ _))) (hg _ x y hx hy (R.small_mono hxy (Nat.le_add_left _ _))))
    (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (Q.le_of_eqv (invSucc_double k))))))

theorem R.ucOn_mul {f g : R → R} {M Bf Bg : Nat} {ωf ωg : Nat → Nat} (hf : R.UCOn f M ωf) (hg : R.UCOn g M ωg)
    (bf : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (f x)) (R.ofQ (mq Bf)))
    (bg : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (g x)) (R.ofQ (mq Bg))) :
    R.UCOn (fun x => f x * g x) M (fun k => ωf (Bg * (2 * k + 1 + 1)) + ωg (Bf * (2 * k + 1 + 1))) :=
  fun k x y hx hy hxy => by
  have e : R.Eqv (f x * g x + -(f y * g y)) (f x * (g x + -g y) + g y * (f x + -f y)) :=
    RE.eqv [f x, g x, f y, g y] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
      (e2 := .add (.mul (.var 0) (.add (.var 1) (.neg (.var 3)))) (.mul (.var 3) (.add (.var 0) (.neg (.var 2))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring
  have d1 := hg _ x y hx hy (R.small_mono hxy (Nat.le_add_left _ _))
  have d2 := hf _ x y hx hy (R.small_mono hxy (Nat.le_add_right _ _))
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) (bf x hx)) (R.mul_le_mul_ofQ (ofInt_nonneg _) d1))
    (R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) (bg y hy)) (R.mul_le_mul_ofQ (ofInt_nonneg _) d2))) ?_))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_symm (Cx.ofQ_mul2 _ _)) (R.eqv_symm (Cx.ofQ_mul2 _ _)))
    R.ofQ_add)) (R.ofQ_le ?_)
  exact Q.le_trans (Q.add_le_add (ofInt_mul_invSucc_le (S := Bf) (Nat.le_succ _)) (ofInt_mul_invSucc_le (S := Bg) (Nat.le_succ _)))
    (Q.le_of_eqv (invSucc_double k))

theorem R.ucOn_lin (c : Q) (M : Nat) : R.UCOn (fun x => x + -R.ofQ c) M (fun k => k) := fun k x y _ _ hxy =>
  R.le_of_eqv_of_le (R.abs_respects (RE.eqv [x, y] (e1 := .add (.add (.var 0) (.neg (.const c))) (.neg (.add (.var 1) (.neg (.const c)))))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)) hxy

/-! ## Derivatives at rational points: a half, and congruence -/

theorem R.HasDerivIQ.half {F f : R → R} {a b : Q} {ω : Nat → Nat} (h : R.HasDerivIQ F f a b ω) :
    R.HasDerivIQ (fun x => R.ofQ qhalf * F x) (fun x => R.ofQ qhalf * f x) a b ω := by
  intro k t t' ha htt hb hsm
  have hq : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
  have e : R.Eqv (R.ofQ qhalf * F (R.ofQ t') + -(R.ofQ qhalf * F (R.ofQ t)) + -((R.ofQ qhalf * f (R.ofQ t)) * (R.ofQ t' + -R.ofQ t)))
      (R.ofQ qhalf * (F (R.ofQ t') + -F (R.ofQ t) + -(f (R.ofQ t) * (R.ofQ t' + -R.ofQ t)))) :=
    RE.eqv [F (R.ofQ t'), F (R.ofQ t), f (R.ofQ t), R.ofQ t' + -R.ofQ t]
      (e1 := .add (.add (.mul (.const qhalf) (.var 0)) (.neg (.mul (.const qhalf) (.var 1))))
        (.neg (.mul (.mul (.const qhalf) (.var 2)) (.var 3))))
      (e2 := .mul (.const qhalf) (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of hq (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hq))))
    (R.le_trans (R.mul_le_mul_ofQ hq (h k t t' ha htt hb hsm)) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ t' + -R.ofQ t)] (e1 := .mul (.const qhalf) (.mul (.const (invSucc k)) (.var 0)))
    (e2 := .mul (.const (qhalf * invSucc k)) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring)) ?_
  refine R.mul_le_mul_nonneg (R.ofQ_le ?_) (R.abs_nonneg _)
  unfold Q.Le qhalf invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- The derivative may be replaced by one equal to it at the rational points of `[a, b]`. -/
theorem R.HasDerivIQ.congr_fn {F f g : R → R} {a b : Q} {ω : Nat → Nat} (h : R.HasDerivIQ F f a b ω)
    (e : ∀ t : Q, Q.Le a t → Q.Le t b → R.Eqv (f (R.ofQ t)) (g (R.ofQ t))) : R.HasDerivIQ F g a b ω :=
  fun k t t' ha htt hb hsm => R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects (R.mul_respects (R.eqv_symm (e t ha (Q.le_trans htt hb))) (R.eqv_refl _))))) (h k t t' ha htt hb hsm)

namespace Cx

/-! ## `|F|²` and `log |F|` along a horizontal side -/

/-- `|F(t + iy)|²` on the clamped side. -/
abbrev sideKs (F : Cx → Cx) (r : Rct) (y : Q) (x : R) : R := normSq (F (hp y r.x1 r.x2 x))

/-- The lower index: `1/(c₂+1) = ½ (1/(c+1))²`. -/
abbrev c2i (c : Nat) : Nat := 2 * c * c + 4 * c + 1

/-- **`log |F(t + iy)|`** on the clamped side. -/
abbrev sideUs (F : Cx → Cx) (r : Rct) (y : Q) (c : Nat) (x : R) : R := R.ofQ qhalf * R.logC (c2i c) (sideKs F r y x)

/-- The real part of the total winding integrand along the side. -/
abbrev sideWs (F F' : Cx → Cx) (m : Nat) (r : Rct) (y : Q) (x : R) : R := (wF F F' m (hp y r.x1 r.x2 x)).re

theorem q_c2i (c : Nat) : Q.Eqv (invSucc (c2i c)) (invSucc 1 * (invSucc c * invSucc c)) := by
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem normSq_low {u : Cx} {c : Nat} (h : R.Le (R.ofQ (invSucc c)) (norm u)) : R.Le (R.ofQ (invSucc (c2i c))) (normSq u) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (q_c2i c)) (R.eqv_trans (Cx.ofQ_mul2 _ _)
    (R.mul_respects (R.eqv_refl _) (Cx.ofQ_mul2 _ _)))))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 h h (norm_nonneg _) (R.ofQ_le (invSucc_nonneg c))))
      (normSq_ge_half u))

theorem normSq_bd {u : Cx} {B : Nat} (h : R.Le (norm u) (R.ofQ (mq B))) : R.Le (R.abs (normSq u)) (R.ofQ (mq (B * B))) :=
  R.le_trans (R.le_of_eqv (R.abs_of_nonneg (normSq_nn u))) (R.le_trans (normSq_le_norm_sq u)
    (R.le_trans (rmul_le2 h h (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (mq_mul B B))))

theorem nsq_diff_alg (a b : Cx) :
    R.Eqv (normSq a + -normSq b) ((a.re + -b.re) * (a.re + b.re) + (a.im + -b.im) * (a.im + b.im)) :=
  RE.eqv [a.re, a.im, b.re, b.im] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.neg (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.var 2)))
      (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.var 3)))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring

/-- `|K(a) − K(b)| ≤ 2B ‖a − b‖` for `‖a‖, ‖b‖ ≤ B`. -/
theorem normSq_lip {a b : Cx} {B : Nat} (ha : R.Le (norm a) (R.ofQ (mq B))) (hb : R.Le (norm b) (R.ofQ (mq B))) :
    R.Le (R.abs (normSq a + -normSq b)) (R.ofQ (mq (2 * B)) * norm (a + -b)) := by
  have hs1 : R.Le (R.abs (a.re + b.re)) (R.ofQ (mq (2 * B))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (abs_re_le a) ha) (R.le_trans (abs_re_le b) hb))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring)))))
  have hs2 : R.Le (R.abs (a.im + b.im)) (R.ofQ (mq (2 * B))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (abs_im_le a) ha) (R.le_trans (abs_im_le b) hb))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring)))))
  refine R.le_of_eqv_of_le (R.abs_respects (nsq_diff_alg a b)) (R.le_trans (R.abs_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ _)) (R.abs_mul_le_of (ofInt_nonneg _) hs1))
    (R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ _)) (R.abs_mul_le_of (ofInt_nonneg _) hs2))) ?_
  exact R.le_of_eqv (RE.eqv [R.abs (a.re + -b.re), R.abs (a.im + -b.im)]
    (e1 := .add (.mul (.const (mq (2 * B))) (.var 0)) (.mul (.const (mq (2 * B))) (.var 1)))
    (e2 := .mul (.const (mq (2 * B))) (.add (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring)

section Side
variable {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2)

include hy1 hy2 in
theorem sideKs_bd (x : R) : R.Le (R.abs (sideKs F r y x)) (R.ofQ (mq (hF.B * hF.B))) :=
  normSq_bd (hF.bF _ (hp_in r hy1 hy2 x))

/-- The Lipschitz constant of `log` on `[1/(c₂+1), B² + 1]`. -/
abbrev lgL (B c : Nat) : Nat := 2 * TDLean.Constructive.dC (lgA (B * B + 1 + 5) (c2i c)) + 1

include hy1 hy2 in
/-- **`log |F|` is uniformly continuous along the side.** -/
theorem sideUs_ucOn {c : Nat} (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp y r.x1 r.x2 t)))) (M : Nat) :
    R.UCOn (sideUs F r y c) M (fun k => hF.ωF (lgL hF.B c * (2 * hF.B) * (k + 1))) := fun k x x' hx hx' hxx => by
  have hK := fun t => normSq_low (hlow t)
  have hKM : ∀ t, R.Le (R.abs (sideKs F r y t)) (R.ofQ (mq (hF.B * hF.B + 1))) := fun t =>
    R.le_trans (sideKs_bd hF hy1 hy2 t) (R.ofQ_le (ofInt_le (by omega)))
  have hL := R.log_lip (c := c2i c) (M := hF.B * hF.B + 1) (R.posBound_of_ge _ (hK x')) (R.posBound_of_ge _ (hK x))
    (hK x') (hK x) (hKM x') (hKM x)
  have e1 : R.Eqv (R.logC (c2i c) (sideKs F r y x)) (R.log (sideKs F r y x) (R.posBound_of_ge _ (hK x))) :=
    R.log_respects _ _ (R.clamp_eqv (hK x))
  have e2 : R.Eqv (R.logC (c2i c) (sideKs F r y x')) (R.log (sideKs F r y x') (R.posBound_of_ge _ (hK x'))) :=
    R.log_respects _ _ (R.clamp_eqv (hK x'))
  have hγ := hp_uci hF.uF hy1 hy2 M (lgL hF.B c * (2 * hF.B) * (k + 1)) x x' hx hx' hxx
  have hN := normSq_lip (hF.bF _ (hp_in r hy1 hy2 x)) (hF.bF _ (hp_in r hy1 hy2 x'))
  have hq : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
  have e : R.Eqv (sideUs F r y c x + -sideUs F r y c x')
      (R.ofQ qhalf * (R.log (sideKs F r y x) (R.posBound_of_ge _ (hK x)) + -R.log (sideKs F r y x') (R.posBound_of_ge _ (hK x')))) :=
    R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) e1) (R.neg_respects (R.mul_respects (R.eqv_refl _) e2)))
      (RE.eqv [R.log (sideKs F r y x) (R.posBound_of_ge _ (hK x)), R.log (sideKs F r y x') (R.posBound_of_ge _ (hK x'))]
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
  refine Q.le_trans (Q.le_of_le_of_eqv (Q.mul_le_mul (b := 1) hq (by unfold qhalf Q.Le; decide) hX (Q.le_refl _))
    (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring)) hA


theorem mul_inv_re (g a : Cx) (ap : Apart0 a) :
    R.Eqv ((g * inv a ap).re) (g.re * (a.re * R.inv (normSq a) (normSqPB ap)) + -(g.im * -(a.im * R.inv (normSq a) (normSqPB ap)))) :=
  R.eqv_refl _

theorem side_w_alg (ar ai gr gi I : R) :
    R.Eqv (R.ofQ qhalf * (I * (R.ofQ 2 * (ar * gr + ai * gi)))) (gr * (ar * I) + -(gi * -(ai * I))) :=
  RE.eqv [ar, ai, gr, gi, I]
    (e1 := .mul (.const qhalf) (.mul (.var 4) (.mul (.const 2) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))))
    (e2 := .add (.mul (.var 2) (.mul (.var 0) (.var 4))) (.neg (.mul (.var 3) (.neg (.mul (.var 1) (.var 4)))))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv qhalf
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul, show (2 : Q).num = 2 from rfl,
      show (2 : Q).den = 1 from rfl]; iring

include hF hy1 hy2 in
/-- **`(log |F|)' = Re(F'/F)` along the side**, at the rational points of `[x₁, x₂]`. -/
theorem sideUs_deriv {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp y r.x1 r.x2 t)))) :
    ∃ ω, R.HasDerivIQ (sideUs F r y c) (sideWs F F' (E' + 1) r y) r.x1 r.x2 ω := by
  have hd := hp_derivI hF.der hF.eF hy1 hy2
  have hK := normSq_derivIQ (B := hF.B) (B' := hF.B') hd (fun t _ _ => hF.bF _ (hp_in r hy1 hy2 _))
    (fun t _ _ => hF.bF' _ (hp_in r hy1 hy2 _))
  have hlo : ∀ t, R.Le (R.ofQ (invSucc (c2i c))) (sideKs F r y t) := fun t => normSq_low (hlow t)
  have hGb : ∀ z, R.Le (R.abs z) (R.ofQ (mq (hF.B * hF.B + 1))) →
      R.Le (R.abs (R.invC (c2i c) z)) (R.ofQ (mq (c2i c + 1 + 2 * hF.B * hF.B'))) := fun z _ =>
    R.le_trans (R.invC_bound _ z) (R.ofQ_le (ofInt_le (by omega)))
  have hGK : ∀ t : Q, Q.Le r.x1 t → Q.Le t r.x2 →
      R.Le (R.abs (R.ofQ 2 * ((F (hp y r.x1 r.x2 (R.ofQ t))).re * (F' (hp y r.x1 r.x2 (R.ofQ t))).re +
        (F (hp y r.x1 r.x2 (R.ofQ t))).im * (F' (hp y r.x1 r.x2 (R.ofQ t))).im)))
        (R.ofQ (mq (c2i c + 1 + 2 * hF.B * hF.B'))) := fun t _ _ => by
    have h02 : Q.Le 0 (2 : Q) := by unfold Q.Le; decide
    refine R.le_trans (R.abs_mul_le_of h02 (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le h02)))) ?_
    refine R.le_trans (R.mul_le_mul_ofQ h02 (R.le_trans (dot_le_B (hF.bF _ (hp_in r hy1 hy2 _)))
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (hF.bF' _ (hp_in r hy1 hy2 _))))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 2) (.mul (.const (mq hF.B)) (.const (mq hF.B'))))
      (e2 := .const (mq (2 * hF.B * hF.B'))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; push_cast; iring)) (R.ofQ_le (ofInt_le (by omega)))
  have hC := R.HasDerivIQ.comp_pos (R.log_hasDeriv (c2i c) (hF.B * hF.B + 1)) hK (fun a b h => R.logC_respects _ h)
    (fun t _ _ => hlo _) (fun t _ _ => R.le_trans (sideKs_bd hF hy1 hy2 _) (R.ofQ_le (ofInt_le (by omega)))) hGb hGK
    (by omega)
  refine ⟨_, R.HasDerivIQ.congr_fn hC.half fun t _ _ => ?_⟩
  have hI : R.Eqv (R.invC (c2i c) (normSq (F (hp y r.x1 r.x2 (R.ofQ t))))) (R.inv (normSq (F (hp y r.x1 r.x2 (R.ofQ t)))) (normSqPB (⟨c, hlow (R.ofQ t)⟩ : Apart0 (F (hp y r.x1 r.x2 (R.ofQ t)))))) :=
    R.inv_resp _ _ (R.clamp_eqv (hlo _))
  have hk := kern0_inv hE (hlow (R.ofQ t))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hI (R.eqv_refl _))) ?_
  refine R.eqv_trans (side_w_alg _ _ _ _ _) ?_
  refine R.eqv_trans (R.eqv_symm (mul_inv_re (F' (hp y r.x1 r.x2 (R.ofQ t))) (F (hp y r.x1 r.x2 (R.ofQ t))) ⟨c, hlow (R.ofQ t)⟩)) ?_
  have h2 : R.Eqv (sideWs F F' (E' + 1) r y (R.ofQ t)) ((F' (hp y r.x1 r.x2 (R.ofQ t)) * inv (F (hp y r.x1 r.x2 (R.ofQ t))) ⟨c, hlow (R.ofQ t)⟩).re) :=
    (mul_respects (eqv_refl (F' (hp y r.x1 r.x2 (R.ofQ t)))) hk).1
  exact R.eqv_symm h2

end Side

end Cx

end TDLean.Constructive
