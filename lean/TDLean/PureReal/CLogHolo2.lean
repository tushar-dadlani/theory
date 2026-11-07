/-
  TDLean.PureReal.CLogHolo2 -- **H80: the logarithm on the log disks is Lipschitz, with no axioms at all** (the parts of
  `TDLean.Constructive.CxLogHolo` the RH chain uses that need the complex logarithm; the rest is H48).

  * `arctan` is `1`-Lipschitz on `[−M, M]` (`R.arctan_lip`);
  * on `LD e S` (`Re z ≥ 1/(e+1)`, `n1 z ≤ S`), `lgD e S z = log z` (`C.lgD`) has
    `|Re log w − Re log z| ≤ lgCL e S · S · n1 (w − z)` (`C.lg_re_lip`), `|Im log w − Im log z| ≤ lgCI e S · n1 (w − z)`
    (`C.lg_im_lip`), so **`n1 (log w − log z) ≤ lgK e S · n1 (w − z)`** (`C.lg_lip`).

  Guards: `TDLean/Audit/PureRealWave120.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CArctanInv

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem R.arctan_lip {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hy : R.Le (R.abs y) (R.ofQ (qn M))) :
    R.Le (R.abs (R.arctan y + -R.arctan x)) (R.ofQ 1 * R.abs (y + -x)) := by
  obtain ⟨ω, hD⟩ := R.arctan_hasDeriv hM
  exact R.mean_value_le hD (fun h => R.arctan_respects h) (fun z _ => R.le_trans (R.atanF_bound z) (R.ofQ_le (by decide))) (by decide) hM hx hy

namespace C

/-- The logarithm on the log disk `LD e S`. -/
abbrev lgD (e S : Nat) (z : C) (hz : LD e S z) : C := log z (R.posBound_of_ge e hz.1)

theorem lg_re_lip {e S : Nat} {z w : C} (hz : LD e S z) (hw : LD e S w) :
    R.Le (R.abs ((lgD e S w hw).re + -(lgD e S z hz).re)) (R.ofQ (qn (lgCL e S * S)) * n1 (w + -z)) := by
  have hl := R.log_lip (c := lgCc e) (M := S * S) ((R.posBound_of_ge e hz.1).sumSq z.im)
    ((R.posBound_of_ge e hw.1).sumSq w.im) (N_lo hz) (N_lo hw) (N_hi hz) (N_hi hw)
  have hd := N_diff hz hw
  show R.Le (R.abs (R.ofQ qhalf * R.log (w.re * w.re + w.im * w.im) ((R.posBound_of_ge e hw.1).sumSq w.im) +
    -(R.ofQ qhalf * R.log (z.re * z.re + z.im * z.im) ((R.posBound_of_ge e hz.1).sumSq z.im)))) _
  generalize R.log (w.re * w.re + w.im * w.im) ((R.posBound_of_ge e hw.1).sumSq w.im) = A at hl ⊢
  generalize R.log (z.re * z.re + z.im * z.im) ((R.posBound_of_ge e hz.1).sumSq z.im) = B at hl ⊢
  have hq : Q.Le 0 qhalf := by decide
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [A, B] (e1 := .add (.mul (.const qhalf) (.var 0)) (.neg (.mul (.const qhalf) (.var 1))))
    (e2 := .mul (.const qhalf) (.add (.var 0) (.neg (.var 1)))) fun v => by
      show Q.Eqv (qhalf * v 0 + -(qhalf * v 1)) (qhalf * (v 0 + -v 1))
      generalize v 0 = a; generalize v 1 = b; pring)))
    (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le hq)) (R.eqv_refl _))))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le hq) (R.le_trans hl (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hd))) (R.le_of_eqv ?_)))
  show R.Eqv (R.ofQ qhalf * (R.ofQ (qn (eB (S * S + lgCc e + 1))) * (R.ofQ (qn (2 * S)) * n1 (w + -z)))) (R.ofQ (qn (eB (S * S + lgCc e + 1) * S)) * n1 (w + -z))
  generalize eB (S * S + lgCc e + 1) = Cn
  exact RE.eqv [n1 (w + -z)] (e1 := .mul (.const qhalf) (.mul (.const (qn Cn)) (.mul (.const (qn (2 * S))) (.var 0))))
    (e2 := .mul (.const (qn (Cn * S))) (.var 0)) fun v => by
      show Q.Eqv (qhalf * (qn Cn * (qn (2 * S) * v 0))) (qn (Cn * S) * v 0)
      generalize v 0 = x; pring

theorem lg_im_lip {e S : Nat} {z w : C} (hz : LD e S z) (hw : LD e S w) :
    R.Le (R.abs ((lgD e S w hw).im + -(lgD e S z hz).im)) (R.ofQ (qn (lgCI e S)) * n1 (w + -z)) := by
  show R.Le (R.abs (R.arctan (w.im * R.inv w.re (R.posBound_of_ge e hw.1)) + -R.arctan (z.im * R.inv z.re (R.posBound_of_ge e hz.1)))) _
  have ew := R.mul_respects (R.eqv_refl w.im) (R.inv_eq_invC (R.posBound_of_ge e hw.1) hw.1)
  have ez := R.mul_respects (R.eqv_refl z.im) (R.inv_eq_invC (R.posBound_of_ge e hz.1) hz.1)
  have bnd : ∀ {u : C} (hu : LD e S u), R.Le (R.abs (u.im * R.invC e u.re)) (R.ofQ (qn (S * (e + 1) + 1))) :=
    fun hu => R.le_mq (R.abs_mul_qn (abs_im_le_S hu) (R.invC_bound e _)) (Nat.le_succ _)
  have al := R.arctan_lip (M := S * (e + 1) + 1) (Nat.le_add_left 1 _) (bnd hz) (bnd hw)
  have pd := prod_diff (a := R.invC e z.re) (a' := R.invC e w.re) (b := z.im) (b' := w.im) (R.invC_bound e _) (abs_im_le_S hz)
  have il := R.invC_lip e w.re z.re
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.arctan_respects ew) (R.neg_respects (R.arctan_respects ez))))
    (R.le_trans al (R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.abs (w.im * R.invC e w.re + -(z.im * R.invC e z.re))]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
        show Q.Eqv (1 * v 0) (v 0)
        generalize v 0 = a; pring) (R.abs_respects (RE.eqv [w.im, z.im, R.invC e w.re, R.invC e z.re]
          (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (e2 := .add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))
          fun v => by
            show Q.Eqv (v 0 * v 2 + -(v 1 * v 3)) (v 2 * v 0 + -(v 3 * v 1))
            generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring))))
      (R.le_trans pd (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) il)) ?_))))
  show R.Le _ (R.ofQ (qn (lgCI e S)) * (R.abs (w.re + -z.re) + R.abs (w.im + -z.im)))
  have h1 := R.abs_nonneg (w.re + -z.re)
  have h2 := R.abs_nonneg (w.im + -z.im)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (w.im + -z.im), R.abs (w.re + -z.re)]
    (e1 := .add (.mul (.const (qn (e + 1))) (.var 0)) (.mul (.const (qn S)) (.mul (.const (qn ((e + 1) * (e + 1)))) (.var 1))))
    (e2 := .add (.mul (.const (qn (e + 1))) (.var 0)) (.mul (.const (qn (S * ((e + 1) * (e + 1))))) (.var 1))) fun v => by
      show Q.Eqv (qn (e + 1) * v 0 + qn S * (qn ((e + 1) * (e + 1)) * v 1)) (qn (e + 1) * v 0 + qn (S * ((e + 1) * (e + 1))) * v 1)
      generalize v 0 = x; generalize v 1 = y; pring)) ?_
  refine R.le_trans (R.add_le_add (R.mul_le_mul_right_r (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_right (e + 1) (S * ((e + 1) * (e + 1))))))) h2)
    (R.mul_le_mul_right_r (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left (S * ((e + 1) * (e + 1))) (e + 1))))) h1)) (R.le_of_eqv ?_)
  exact RE.eqv [R.abs (w.im + -z.im), R.abs (w.re + -z.re)]
    (e1 := .add (.mul (.const (qn (lgCI e S))) (.var 0)) (.mul (.const (qn (lgCI e S))) (.var 1)))
    (e2 := .mul (.const (qn (lgCI e S))) (.add (.var 1) (.var 0))) fun v => by
      show Q.Eqv (qn (lgCI e S) * v 0 + qn (lgCI e S) * v 1) (qn (lgCI e S) * (v 1 + v 0))
      generalize v 0 = x; generalize v 1 = y; generalize qn (lgCI e S) = c; pring

theorem lg_lip {e S : Nat} {z w : C} (hz : LD e S z) (hw : LD e S w) :
    R.Le (n1 (lgD e S w hw + -lgD e S z hz)) (R.ofQ (qn (lgK e S)) * n1 (w + -z)) := by
  show R.Le (R.abs ((lgD e S w hw).re + -(lgD e S z hz).re) + R.abs ((lgD e S w hw).im + -(lgD e S z hz).im)) _
  refine R.le_trans (R.add_le_add (lg_re_lip hz hw) (lg_im_lip hz hw)) (R.le_of_eqv ?_)
  show R.Eqv (R.ofQ (qn (lgCL e S * S)) * n1 (w + -z) + R.ofQ (qn (lgCI e S)) * n1 (w + -z)) (R.ofQ (qn (lgCL e S * S + lgCI e S)) * n1 (w + -z))
  generalize lgCL e S * S = A; generalize lgCI e S = B
  exact RE.eqv [n1 (w + -z)] (e1 := .add (.mul (.const (qn A)) (.var 0)) (.mul (.const (qn B)) (.var 0)))
    (e2 := .mul (.const (qn (A + B))) (.var 0)) fun v => by
      show Q.Eqv (qn A * v 0 + qn B * v 0) (qn (A + B) * v 0)
      generalize v 0 = x; pring

end C

end TDLean.PureReal
