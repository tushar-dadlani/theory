/-
  TDLean.Constructive.CxLogHolo -- **the principal logarithm is holomorphic** on
  `Re z ≥ 1/(e+1)`, `‖z‖ ≤ S`, with derivative `1/z`: it is Lipschitz there (`log` and `arctan`
  are), and then `e^{log(z+h)} − e^{log z} = h` with `e^Δ = 1 + Δ + O(Δ²)` gives
  `log(z+h) − log z − h/z = O(|h|²)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxArgPrin
import TDLean.Constructive.ComplexLog
import TDLean.Constructive.MVI
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- **`arctan` is `1`-Lipschitz** on `[−M, M]`. -/
theorem R.arctan_lip {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.abs (R.arctan y + -R.arctan x)) (R.ofQ 1 * R.abs (y + -x)) := by
  obtain ⟨ω, hD⟩ := R.arctan_hasDeriv hM
  exact R.mean_value_le hD (fun h => R.arctan_respects h) (fun z _ => R.le_trans (R.atanF_bound z)
    (R.ofQ_le (by unfold Q.Le mq ofInt; decide))) (by unfold Q.Le; decide) hM hx hy

/-- **`log` is Lipschitz** on `[1/(c+1), M]`. -/
theorem R.log_lip {c M : Nat} {x y : R} (hx : R.PosBound x) (hy : R.PosBound y)
    (hx0 : R.Le (R.ofQ (invSucc c)) x) (hy0 : R.Le (R.ofQ (invSucc c)) y)
    (hxM : R.Le (R.abs x) (R.ofQ (mq M))) (hyM : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.abs (R.log y hy + -R.log x hx)) (R.ofQ (mq (2 * dC (lgA (M + 5) c) + 1)) * R.abs (y + -x)) := by
  have ex : R.Eqv (R.log x hx) (R.logC c x) := R.log_respects _ _ (R.eqv_symm (R.clamp_eqv hx0))
  have ey : R.Eqv (R.log y hy) (R.logC c y) := R.log_respects _ _ (R.eqv_symm (R.clamp_eqv hy0))
  have bx := R.le_of_eqv_of_le (R.abs_respects ex) (R.logC_bound c M hxM)
  have by' := R.le_of_eqv_of_le (R.abs_respects ey) (R.logC_bound c M hyM)
  exact R.le_trans (R.exp_inv_lip bx by') (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.abs_respects
    (R.add_respects (R.exp_log _ _) (R.neg_respects (R.exp_log _ _))))))

theorem R.mul_invC {c : Nat} {x : R} (h : R.Le (R.ofQ (invSucc c)) x) : R.Eqv (x * R.invC c x) (R.ofQ 1) :=
  R.eqv_trans (R.mul_respects (R.eqv_symm (R.clamp_eqv h)) (R.eqv_refl _)) (R.mul_inv _ _)

theorem R.inv_eq_invC {c : Nat} {x : R} (hx : R.PosBound x) (h : R.Le (R.ofQ (invSucc c)) x) :
    R.Eqv (R.inv x hx) (R.invC c x) := Cx.R.inv_unique' (R.mul_inv x hx) (R.mul_invC h)

namespace Cx

/-- The domain `Re z ≥ 1/(e+1)`, `‖z‖ ≤ S`. -/
abbrev LD (e S : Nat) (z : Cx) : Prop := R.Le (R.ofQ (invSucc e)) z.re ∧ R.Le (norm z) (R.ofQ (mq S))

/-- `log` on the domain. -/
abbrev lgD (e S : Nat) (z : Cx) (hz : LD e S z) : Cx := Cx.log z (R.posBound_of_ge e hz.1)

theorem abs_re_le_S {e S : Nat} {z : Cx} (hz : LD e S z) : R.Le (R.abs z.re) (R.ofQ (mq S)) :=
  R.le_trans (abs_re_le z) hz.2
theorem abs_im_le_S {e S : Nat} {z : Cx} (hz : LD e S z) : R.Le (R.abs z.im) (R.ofQ (mq S)) :=
  R.le_trans (abs_im_le z) hz.2

/-- `|a'b' − ab| ≤ A|b' − b| + B|a' − a|` for `|a'| ≤ A`, `|b| ≤ B`. -/
theorem prod_diff {a a' b b' : R} {A B : Nat} (ha : R.Le (R.abs a') (R.ofQ (mq A)))
    (hb : R.Le (R.abs b) (R.ofQ (mq B))) :
    R.Le (R.abs (a' * b' + -(a * b))) (R.ofQ (mq A) * R.abs (b' + -b) + R.ofQ (mq B) * R.abs (a' + -a)) := by
  have e : R.Eqv (a' * b' + -(a * b)) (a' * (b' + -b) + b * (a' + -a)) :=
    RE.eqv [a, a', b, b'] (e1 := .add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .add (.mul (.var 1) (.add (.var 3) (.neg (.var 2)))) (.mul (.var 2) (.add (.var 1) (.neg (.var 0)))))
      fun v => by qring
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.add_le_add
    (R.abs_mul_le_of (ofInt_nonneg _) ha) (R.abs_mul_le_of (ofInt_nonneg _) hb)))

abbrev lgCc (e : Nat) : Nat := e * e + 2 * e
abbrev lgCL (e S : Nat) : Nat := 2 * TDLean.Constructive.dC (lgA (S * S + 5) (lgCc e)) + 1

theorem N_lo {e S : Nat} {z : Cx} (hz : LD e S z) :
    R.Le (R.ofQ (invSucc (lgCc e))) (z.re * z.re + z.im * z.im) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc e)) := R.ofQ_le (invSucc_nonneg e)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (lgCc e)))
    (e2 := .add (.mul (.const (invSucc e)) (.const (invSucc e))) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc lgCc; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
    (R.add_le_add (rmul_le2 hz.1 hz.1 (R.le_trans h0 hz.1) h0) (R.mul_self_nonneg _))

theorem N_hi {e S : Nat} {z : Cx} (hz : LD e S z) :
    R.Le (R.abs (z.re * z.re + z.im * z.im)) (R.ofQ (mq (S * S))) := by
  have hN0 : R.Le (R.ofQ 0) (z.re * z.re + z.im * z.im) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2))
      (R.add_le_add (R.mul_self_nonneg _) (R.mul_self_nonneg _))
  have hn := hz.2
  change R.Le (R.abs z.re + R.abs z.im) _ at hn
  have e1 : R.Eqv (z.re * z.re + z.im * z.im) (R.abs z.re * R.abs z.re + R.abs z.im * R.abs z.im) :=
    R.add_respects (R.eqv_symm (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg (R.mul_self_nonneg _))))
      (R.eqv_symm (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg (R.mul_self_nonneg _))))
  have hn0 : R.Le (R.ofQ 0) (R.abs z.re + R.abs z.im) := R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.abs_nonneg _) (R.abs_nonneg _))
  refine R.le_of_eqv_of_le (R.abs_of_nonneg hN0) (R.le_trans (R.le_of_eqv e1) (R.le_trans ?_
    (R.le_trans (rmul_le2 hn hn (R.ofQ_le (ofInt_nonneg _)) hn0) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq S)) (.const (mq S))) (e2 := .const (mq (S * S))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring))))))
  have hx := R.mul_nonneg (R.abs_nonneg z.re) (R.abs_nonneg z.im)
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.abs z.re * R.abs z.re + R.abs z.im * R.abs z.im]
    (e1 := .var 0) (e2 := .add (.var 0) (.add (.const 0) (.const 0))) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.add_le_add hx hx))) (R.le_of_eqv ?_)
  exact RE.eqv [R.abs z.re, R.abs z.im]
    (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun v => by qring

theorem N_diff {e S : Nat} {z w : Cx} (hz : LD e S z) (hw : LD e S w) :
    R.Le (R.abs ((w.re * w.re + w.im * w.im) + -(z.re * z.re + z.im * z.im)))
      (R.ofQ (mq (2 * S)) * norm (w + -z)) := by
  have p1 := prod_diff (a := z.re) (a' := w.re) (b := z.re) (b' := w.re) (abs_re_le_S hw) (abs_re_le_S hz)
  have p2 := prod_diff (a := z.im) (a' := w.im) (b := z.im) (b' := w.im) (abs_im_le_S hw) (abs_im_le_S hz)
  change R.Le _ (R.ofQ (mq (2 * S)) * (R.abs (w.re + -z.re) + R.abs (w.im + -z.im)))
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [w.re, w.im, z.re, z.im]
    (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.neg (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
    (e2 := .add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 2) (.var 2)))) (.add (.mul (.var 1) (.var 1))
      (.neg (.mul (.var 3) (.var 3))))) fun v => by qring))) (R.le_trans (R.abs_add_le _ _)
        (R.le_trans (R.add_le_add p1 p2) (R.le_of_eqv ?_)))
  exact RE.eqv [R.abs (w.re + -z.re), R.abs (w.im + -z.im)]
    (e1 := .add (.add (.mul (.const (mq S)) (.var 0)) (.mul (.const (mq S)) (.var 0)))
      (.add (.mul (.const (mq S)) (.var 1)) (.mul (.const (mq S)) (.var 1))))
    (e2 := .mul (.const (mq (2 * S))) (.add (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

/-- **The real part of `log` is Lipschitz.** -/
theorem lg_re_lip {e S : Nat} {z w : Cx} (hz : LD e S z) (hw : LD e S w) :
    R.Le (R.abs ((lgD e S w hw).re + -(lgD e S z hz).re)) (R.ofQ (mq (lgCL e S * S)) * norm (w + -z)) := by
  have hl := R.log_lip (c := lgCc e) (M := S * S) ((R.posBound_of_ge e hz.1).sumSq z.im)
    ((R.posBound_of_ge e hw.1).sumSq w.im) (N_lo hz) (N_lo hw) (N_hi hz) (N_hi hw)
  have hd := N_diff hz hw
  change R.Le (R.abs (R.ofQ qhalf * R.log _ ((R.posBound_of_ge e hw.1).sumSq w.im) +
    -(R.ofQ qhalf * R.log _ ((R.posBound_of_ge e hz.1).sumSq z.im)))) _
  generalize R.log _ ((R.posBound_of_ge e hw.1).sumSq w.im) = A at hl ⊢
  generalize R.log _ ((R.posBound_of_ge e hz.1).sumSq z.im) = B at hl ⊢
  have hq : Q.Le 0 qhalf := by unfold Q.Le qhalf; decide
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [A, B]
    (e1 := .add (.mul (.const qhalf) (.var 0)) (.neg (.mul (.const qhalf) (.var 1))))
    (e2 := .mul (.const qhalf) (.add (.var 0) (.neg (.var 1)))) fun v => by qring)))
    (R.le_trans (R.abs_mul_le_of hq (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hq)))) (R.le_trans
      (R.mul_le_mul_ofQ hq (R.le_trans hl (R.mul_le_mul_ofQ (ofInt_nonneg _) hd))) (R.le_of_eqv ?_)))
  exact RE.eqv [norm (w + -z)] (e1 := .mul (.const qhalf) (.mul (.const (mq (lgCL e S)))
    (.mul (.const (mq (2 * S))) (.var 0)))) (e2 := .mul (.const (mq (lgCL e S * S))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize lgCL e S = C; unfold Q.Eqv mq ofInt qhalf
      simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

abbrev lgCI (e S : Nat) : Nat := (e + 1) + S * ((e + 1) * (e + 1))

/-- **The imaginary part of `log` is Lipschitz.** -/
theorem lg_im_lip {e S : Nat} {z w : Cx} (hz : LD e S z) (hw : LD e S w) :
    R.Le (R.abs ((lgD e S w hw).im + -(lgD e S z hz).im)) (R.ofQ (mq (lgCI e S)) * norm (w + -z)) := by
  change R.Le (R.abs (R.arctan (w.im * R.inv w.re (R.posBound_of_ge e hw.1)) +
    -R.arctan (z.im * R.inv z.re (R.posBound_of_ge e hz.1)))) _
  have ew := R.mul_respects (R.eqv_refl w.im) (R.inv_eq_invC (R.posBound_of_ge e hw.1) hw.1)
  have ez := R.mul_respects (R.eqv_refl z.im) (R.inv_eq_invC (R.posBound_of_ge e hz.1) hz.1)
  have bnd : ∀ {u : Cx} (hu : LD e S u), R.Le (R.abs (u.im * R.invC e u.re)) (R.ofQ (mq (S * (e + 1) + 1))) :=
    fun hu => R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_nonneg (abs_im_le_S hu)
      (R.abs_nonneg _)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.invC_bound e _)) (R.le_trans
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq S)) (.const (mq (e + 1)))) (e2 := .const (mq (S * (e + 1))))
          fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))
        (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _)))))))
  have al := R.arctan_lip (M := S * (e + 1) + 1) (by omega) (bnd hz) (bnd hw)
  have pd := prod_diff (a := R.invC e z.re) (a' := R.invC e w.re) (b := z.im) (b' := w.im)
    (R.invC_bound e _) (abs_im_le_S hz)
  have il := R.invC_lip e w.re z.re
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.arctan_respects ew) (R.neg_respects
    (R.arctan_respects ez)))) (R.le_trans al (R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv
      [R.abs (w.im * R.invC e w.re + -(z.im * R.invC e z.re))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
        fun v => by qringc) (R.abs_respects (RE.eqv [w.im, z.im, R.invC e w.re, R.invC e z.re]
          (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
          (e2 := .add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))) fun v => by qring))))
      (R.le_trans pd (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_ofQ (ofInt_nonneg _) il)) ?_))))
  change R.Le _ (R.ofQ (mq (lgCI e S)) * (R.abs (w.re + -z.re) + R.abs (w.im + -z.im)))
  have h1 := R.abs_nonneg (w.re + -z.re)
  have h2 := R.abs_nonneg (w.im + -z.im)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (w.im + -z.im), R.abs (w.re + -z.re)]
    (e1 := .add (.mul (.const (mq (e + 1))) (.var 0)) (.mul (.const (mq S)) (.mul (.const (mq ((e + 1) * (e + 1)))) (.var 1))))
    (e2 := .add (.mul (.const (mq (e + 1))) (.var 0)) (.mul (.const (mq (S * ((e + 1) * (e + 1))))) (.var 1))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring))) ?_
  refine R.le_trans (R.add_le_add (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right (e + 1)
    (S * ((e + 1) * (e + 1))))))) h2) (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2
      (Nat.le_add_left (S * ((e + 1) * (e + 1))) (e + 1))))) h1)) (R.le_of_eqv ?_)
  exact RE.eqv [R.abs (w.im + -z.im), R.abs (w.re + -z.re)]
    (e1 := .add (.mul (.const (mq (lgCI e S))) (.var 0)) (.mul (.const (mq (lgCI e S))) (.var 1)))
    (e2 := .mul (.const (mq (lgCI e S))) (.add (.var 1) (.var 0))) fun v => by qring

abbrev lgK (e S : Nat) : Nat := lgCL e S * S + lgCI e S

/-- **`log` is Lipschitz** on the domain. -/
theorem lg_lip {e S : Nat} {z w : Cx} (hz : LD e S z) (hw : LD e S w) :
    R.Le (norm (lgD e S w hw + -lgD e S z hz)) (R.ofQ (mq (lgK e S)) * norm (w + -z)) := by
  change R.Le (R.abs ((lgD e S w hw).re + -(lgD e S z hz).re) + R.abs ((lgD e S w hw).im + -(lgD e S z hz).im)) _
  refine R.le_trans (R.add_le_add (lg_re_lip hz hw) (lg_im_lip hz hw)) (R.le_of_eqv ?_)
  exact RE.eqv [norm (w + -z)] (e1 := .add (.mul (.const (mq (lgCL e S * S))) (.var 0)) (.mul (.const (mq (lgCI e S))) (.var 0)))
    (e2 := .mul (.const (mq (lgK e S))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold lgK; generalize lgCL e S * S = A; generalize lgCI e S = B
      unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem lh_iz_alg (I Z E : Cx) : Eqv (I * (Z * E + -Z)) ((I * Z) * E + -(I * Z)) :=
  ⟨RE.eqv [I.re, I.im, Z.re, Z.im, E.re, E.im]
      (e1 := (.add (.mul (.var 0) (.add (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.neg (.var 2)))) (.neg (.mul (.var 1) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.neg (.var 3)))))))
      (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))) fun v => by qringc,
    RE.eqv [I.re, I.im, Z.re, Z.im, E.re, E.im]
      (e1 := (.add (.mul (.var 0) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.neg (.var 3)))) (.mul (.var 1) (.add (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.neg (.var 2))))))
      (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))) fun v => by qringc⟩
theorem lh_fin_alg (D E : Cx) : Eqv (D + -(E + -ofR (R.ofQ 1))) (-(E + -(ofR (R.ofQ 1) + D))) :=
  ⟨RE.eqv [D.re, D.im, E.re, E.im]
      (e1 := (.add (.var 0) (.neg (.add (.var 2) (.neg (.const 1))))))
      (e2 := (.neg (.add (.var 2) (.neg (.add (.const 1) (.var 0)))))) fun v => by qringc,
    RE.eqv [D.re, D.im, E.re, E.im]
      (e1 := (.add (.var 1) (.neg (.add (.var 3) (.neg (.const 0))))))
      (e2 := (.neg (.add (.var 3) (.neg (.add (.const 0) (.var 1)))))) fun v => by qringc⟩
theorem lh_ld_alg (L Lp : Cx) : Eqv (L + (Lp + -L)) Lp :=
  ⟨RE.eqv [L.re, L.im, Lp.re, Lp.im]
      (e1 := (.add (.var 0) (.add (.var 2) (.neg (.var 0)))))
      (e2 := (.var 2)) fun v => by qringc,
    RE.eqv [L.re, L.im, Lp.re, Lp.im]
      (e1 := (.add (.var 1) (.add (.var 3) (.neg (.var 1)))))
      (e2 := (.var 3)) fun v => by qringc⟩
theorem lh_h_alg (Z h : Cx) : Eqv h ((Z + h) + -Z) :=
  ⟨RE.eqv [Z.re, Z.im, h.re, h.im]
      (e1 := (.var 2))
      (e2 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0)))) fun v => by qringc,
    RE.eqv [Z.re, Z.im, h.re, h.im]
      (e1 := (.var 3))
      (e2 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1)))) fun v => by qringc⟩

/-- The modulus of the derivative of `log`. -/
abbrev lgW (e S k : Nat) : Nat := lgK e S * lgK e S * eB (lgK e S) * (k + 1)

/-- **`log` is holomorphic** on `Re z ≥ 1/(e+1)`, `‖z‖ ≤ S`, with `log' z = 1/z`. -/
theorem lg_hasDeriv (e S : Nat) :
    HasDerivOnD (LD e S) (lgD e S) (fun z hz => inv z (apart_of_re hz.1)) (lgW e S) := by
  intro k z h hz hzh hh
  have hl := lg_lip hz hzh
  have hn := norm_nonneg h
  have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one _))
  have eL : Eqv (exp (lgD e S z hz)) z := Cx.exp_log z (R.posBound_of_ge e hz.1)
  have eL' : Eqv (exp (lgD e S (z + h) hzh)) (z + h) := Cx.exp_log (z + h) (R.posBound_of_ge e hzh.1)
  generalize lgD e S z hz = L at hl eL ⊢
  generalize lgD e S (z + h) hzh = L' at hl eL' ⊢
  have hΔ : R.Le (norm (L' + -L)) (R.ofQ (mq (lgK e S)) * norm h) :=
    R.le_of_eqv_of_le (R.eqv_refl _) (R.le_trans hl (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (norm_respects (eqv_symm (lh_h_alg z h))))))
  generalize hD : L' + -L = Δ at hΔ
  -- `h = z e^Δ − z`
  have ee : Eqv h (z * exp Δ + -z) := by
    refine eqv_trans (lh_h_alg z h) (add_respects ?_ (eqv_refl _))
    rw [← hD]
    exact eqv_trans (eqv_symm eL') (eqv_trans (exp_respects (eqv_symm (lh_ld_alg L L'))) (eqv_trans (exp_add _ _)
      (mul_respects eL (eqv_refl _))))
  have hiz : Eqv (inv z (apart_of_re hz.1) * z) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_comm' _ _) (mul_inv _ _)
  have alg : Eqv (Δ + -(inv z (apart_of_re hz.1) * h)) (-(exp Δ + -(ofR (R.ofQ 1) + Δ))) :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans (mul_respects (eqv_refl _) ee)
      (eqv_trans (lh_iz_alg _ _ _) (add_respects (eqv_trans (mul_respects hiz (eqv_refl _)) (one_mul_eqv' _))
        (neg_respects hiz)))))) (lh_fin_alg _ _)
  have er := exp_rem_sharp Δ
  have hK0 : R.Le (R.ofQ 0) (R.ofQ (mq (lgK e S))) := R.ofQ_le (ofInt_nonneg _)
  have hΔ1 : R.Le (norm Δ) (R.ofQ (mq (lgK e S))) :=
    R.le_trans hΔ (R.le_trans (R.mul_le_mul_left' hK0 hh1) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (lgK e S))) (.const 1)) (e2 := .const (mq (lgK e S))) fun v => by qr2)))
  have hd0 := norm_nonneg Δ
  have hKh0 := R.mul_nonneg hK0 hn
  have b1 : R.Le (norm Δ * norm Δ * R.exp (norm Δ))
      ((R.ofQ (mq (lgK e S)) * norm h) * (R.ofQ (mq (lgK e S)) * norm h) * R.ofQ (mq (eB (lgK e S)))) :=
    rmul_le2 (rmul_le2 hΔ hΔ hKh0 hd0) (rexp_le_eB' hΔ1) (R.mul_nonneg hKh0 hKh0) (R.exp_nonneg _)
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects alg) (norm_neg _)) (R.le_trans er (R.le_trans b1 ?_))
  -- `K²e^K ‖h‖² ≤ ‖h‖/(k+1)`
  have hq := qsmall (lgK e S * lgK e S * eB (lgK e S)) k
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm h] (e1 := .mul (.mul (.mul (.const (mq (lgK e S))) (.var 0))
    (.mul (.const (mq (lgK e S))) (.var 0))) (.const (mq (eB (lgK e S)))))
    (e2 := .mul (.mul (.const (mq (lgK e S * lgK e S * eB (lgK e S)))) (.var 0)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize lgK e S = K; generalize eB K = E
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring))) ?_
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hh) hn)
    (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (lgK e S * lgK e S * eB (lgK e S))))
      (.const (invSucc (lgW e S k)))) (e2 := .const (mq (lgK e S * lgK e S * eB (lgK e S)) *
        invSucc (lgK e S * lgK e S * eB (lgK e S) * (k + 1)))) fun _ => Q.eqv_refl _)) (R.ofQ_le hq)) hn)

/-- **`log` respects equality** (any witnesses). -/
theorem lg_resp {e S : Nat} {z w : Cx} (hz : LD e S z) (hw : LD e S w) (h : Eqv z w) :
    Eqv (lgD e S z hz) (lgD e S w hw) :=
  eqv_symm (eqv_of_norm_sub (R.le_trans (lg_lip hz hw) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (norm_zero_eqv (sub_zero_of (eqv_symm h)))) (RE.eqv [] (e1 := .mul (.const (mq (lgK e S))) (.const 0))
      (e2 := .const 0) fun v => by qr2)))))

end Cx

end TDLean.Constructive
