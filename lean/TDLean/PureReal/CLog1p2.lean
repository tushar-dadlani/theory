/-
  TDLean.PureReal.CLog1p2 -- **H81: `log (1 + u)` and the injectivity of `exp` on a strip, with no axioms at all** (the
  parts of `TDLean.Constructive.CxLog1p`, `CxLog1pSharp` and `CxWindInt` the RH chain uses that need the complex
  logarithm or the sine lower bound; the rest is H52, H55).

  * `sin u = 0` with `0 < a ≤ u ≤ π/2 + 1/8` is impossible (`C.R.le_of_sin_zero`, by `R.sin_ge_mid`), so
    `cos y = 1`, `|y| ≤ π + 1/4` give `y = 0` (`C.R.cos_one_zero`), hence **`exp` is injective on strips of width
    `π + 1/4`** (`C.exp_inj_small`).
  * `log 1 = 0`, `exp (−log z) = 1/z`, `|Im log z| ≤ π/2`, `log (M v) = log M + log v` (`C.log_scale`),
    `n1 log(1 + u) ≤ lgK 1 2 · n1 u` (`C.log1p_lip`) and **`n1 log(1 + u) ≤ 5 n1 u`** for `n1 u ≤ 1/8`
    (`C.log1p_sharp`); `log (z + 1) − log z = log (1 + 1/z)` (`C.log_shift5`).

  Guards: `TDLean/Audit/PureRealWave121.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLogHolo2
import TDLean.PureReal.CFejerPrep

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem half_addW (u : R) : R.Eqv (R.ofQ (invSucc 1) * u + R.ofQ (invSucc 1) * u) u :=
  RE.eqv [u] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0))) (e2 := .var 0) fun v => by
    show Q.Eqv (invSucc 1 * v 0 + invSucc 1 * v 0) (v 0)
    generalize v 0 = a; pring

theorem eqv_of_sub_zeroW {A L : C} (h : Eqv (A + -L) (ofR (R.ofQ 0))) : Eqv A L :=
  ⟨R.eqv_trans (RE.eqv [A.re, L.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      show Q.Eqv (v 0) (v 0 + -v 1 + v 1)
      generalize v 0 = a; generalize v 1 = b; pring) (R.eqv_trans (R.add_respects h.1 (R.eqv_refl _)) (RE.eqv [L.re]
        (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
          show Q.Eqv (0 + v 0) (v 0)
          generalize v 0 = a; pring)),
   R.eqv_trans (RE.eqv [A.im, L.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      show Q.Eqv (v 0) (v 0 + -v 1 + v 1)
      generalize v 0 = a; generalize v 1 = b; pring) (R.eqv_trans (R.add_respects h.2 (R.eqv_refl _)) (RE.eqv [L.im]
        (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
          show Q.Eqv (0 + v 0) (v 0)
          generalize v 0 = a; pring))⟩

theorem R.cos_two_sinW (x : R) : R.Eqv (R.cos (x + x)) (R.ofQ 1 + -(R.ofQ 2 * (R.sin x * R.sin x))) := by
  refine R.eqv_trans (R.cos_add x x) ?_
  have py := R.cos_sq_add_sin_sq x
  refine R.eqv_trans (RE.eqv [R.sin x, R.cos x] (e1 := .add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 0) (.var 0))))
    (e2 := .add (.add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))) (.neg (.mul (.const 2) (.mul (.var 0) (.var 0))))) fun v => by
      show Q.Eqv (v 1 * v 1 + -(v 0 * v 0)) (v 1 * v 1 + v 0 * v 0 + -(2 * (v 0 * v 0)))
      generalize v 0 = a; generalize v 1 = b; pring) ?_
  exact R.add_respects py (R.eqv_refl _)

/-- `|u| ≤ π/2 + 1/8`, `sin u = 0` give `u ≤ a` for `0 < a ≤ 1/2`. -/
theorem R.le_of_sin_zero {u : R} (hs : R.Eqv (R.sin u) (R.ofQ 0)) (hu : R.Le u (R.pi * R.ofQ (invSucc 1) + R.ofQ (invSucc 7)))
    {a : Q} (ha0 : Q.Lt 0 a) (ha : Q.Le a (Q.frac 1 1)) : R.Le u (R.ofQ a) := R.le_of_not_lt fun hlt => by
  have hpi : R.Le u (R.pi + -R.ofQ a) := by
    refine R.le_trans hu ?_
    have h2 := R.two_le_piM
    have hq : Q.Le (invSucc 7 + a) 1 := Q.le_trans (Q.add_le_add (Q.le_refl _) ha) (by decide)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.pi] (e1 := .add (.mul (.var 0) (.const (invSucc 1))) (.const (invSucc 7)))
      (e2 := .add (.add (.var 0) (.neg (.const a))) (.add (.add (.const (invSucc 7)) (.const a)) (.neg (.mul (.var 0) (.const (invSucc 1))))))
      fun v => by
        show Q.Eqv (v 0 * invSucc 1 + invSucc 7) (v 0 + -a + (invSucc 7 + a + -(v 0 * invSucc 1)))
        generalize v 0 = p; pring)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le hq))
      (R.neg_le_neg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 2) (.const (invSucc 1))) fun _ =>
        show Q.Eqv 1 (2 * invSucc 1) by decide)) (R.mul_le_mul_right_r h2 (R.ofQ_le (Q.invSucc_nonneg 1)))))) (R.le_of_eqv
          (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun _ => show Q.Eqv (1 + -1) 0 by decide))))
      (R.le_of_eqv (RE.eqv [R.pi + -R.ofQ a] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
        show Q.Eqv (v 0 + 0) (v 0)
        generalize v 0 = p; pring))
  have hge := R.sin_ge_mid (Q.le_of_lt ha0) ha (R.le_of_lt hlt) hpi
  have hq := R.le_of_ofQ_le (R.le_trans hge (R.le_of_eqv hs))
  exact Q.not_lt_of_le hq (Q.mul_pos ha0 (by decide))

theorem R.cos_one_zero {y : R} (hc : R.Eqv (R.cos y) (R.ofQ 1)) (hy : R.Le (R.abs y) (R.pi + R.ofQ (invSucc 3))) : R.Eqv y (R.ofQ 0) := by
  have huu := half_addW y
  generalize hU : R.ofQ (invSucc 1) * y = u at huu
  have c2 := R.cos_two_sinW u
  have e : R.Eqv (R.ofQ 1) (R.ofQ 1 + -(R.ofQ 2 * (R.sin u * R.sin u))) :=
    R.eqv_trans (R.eqv_symm hc) (R.eqv_trans (R.cos_respects (R.eqv_symm huu)) c2)
  have e2 : R.Eqv (R.ofQ 2 * (R.sin u * R.sin u)) (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [R.ofQ 2 * (R.sin u * R.sin u)] (e1 := .var 0) (e2 := .add (.const 1) (.neg (.add (.const 1) (.neg (.var 0))))) fun v => by
      show Q.Eqv (v 0) (1 + -(1 + -v 0))
      generalize v 0 = a; pring)
      (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm e))) (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1)))
        (e2 := .const 0) fun _ => show Q.Eqv (1 + -1) 0 by decide))
  have hs : R.Eqv (R.sin u) (R.ofQ 0) := R.eqv_zero_of_sq (R.le_of_eqv (R.eqv_trans (RE.eqv [R.sin u] (e1 := .mul (.var 0) (.var 0))
    (e2 := .mul (.const (invSucc 1)) (.mul (.const 2) (.mul (.var 0) (.var 0)))) fun v => by
      show Q.Eqv (v 0 * v 0) (invSucc 1 * (2 * (v 0 * v 0)))
      generalize v 0 = a; pring)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) e2) (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 0)) (e2 := .const 0) fun _ =>
      show Q.Eqv (invSucc 1 * 0) 0 by decide))))
  have hsn : R.Eqv (R.sin (-u)) (R.ofQ 0) := R.eqv_trans (R.sin_neg u) (R.eqv_trans (R.neg_respects hs)
    (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide))
  have hau : R.Le (R.abs u) (R.pi * R.ofQ (invSucc 1) + R.ofQ (invSucc 7)) := by
    rw [← hU]
    refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects
      (R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg 1))) (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) hy)
        (R.le_of_eqv (RE.eqv [R.pi] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.const (invSucc 3))))
          (e2 := .add (.mul (.var 0) (.const (invSucc 1))) (.const (invSucc 7))) fun v => by
            show Q.Eqv (invSucc 1 * (v 0 + invSucc 3)) (v 0 * invSucc 1 + invSucc 7)
            generalize v 0 = p; pring))))
  have hk : ∀ k, R.Le (R.abs u) (R.ofQ (invSucc (k + 1))) := fun k => by
    have ha0 : Q.Lt 0 (invSucc (k + 1)) := Q.invSucc_pos _
    have ha : Q.Le (invSucc (k + 1)) (Q.frac 1 1) := Q.le_trans (Q.invSucc_anti (Nat.le_add_left 1 k)) (by decide)
    exact R.abs_le_of_both' (R.le_of_sin_zero hs (R.le_trans (R.le_abs_self' _) hau) ha0 ha)
      (R.le_of_sin_zero hsn (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) hau) ha0 ha)
  have hu0 : R.Eqv u (R.ofQ 0) := R.eqv_zero_of_abs_le (R.le_of_le_add_small (c := 1) fun k =>
    R.le_trans (hk k) (R.le_trans (R.ofQ_le (Q.invSucc_anti (Nat.le_succ k))) (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc k)) (e2 := .add (.const 0) (.const (qn 1 * invSucc k))) fun _ =>
        show Q.Eqv (invSucc k) (0 + qn 1 * invSucc k) by generalize invSucc k = i; pring))))
  exact R.eqv_trans (R.eqv_symm huu) (R.eqv_trans (R.add_respects hu0 hu0) (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
    fun _ => show Q.Eqv (0 + 0) 0 by decide))

/-- **`exp` is injective on strips of width `π + 1/4`.** -/
theorem exp_inj_small {a b : C} (h : Eqv (cexp a) (cexp b)) (hi : R.Le (R.abs (a.im + -b.im)) (R.pi + R.ofQ (invSucc 3))) : Eqv a b := by
  have h1 : Eqv (cexp (a + -b)) (ofR (R.ofQ 1)) :=
    eqv_trans (cexp_add _ _) (eqv_trans (mul_respects h (eqv_refl _)) (exp_mul_exp_neg' b))
  have hp := exp_one_parts h1
  have hy := R.cos_one_zero hp.2.1 hi
  exact eqv_of_sub_zeroW ⟨hp.1, hy⟩

theorem log_one (hp : R.PosBound (ofR (R.ofQ 1)).re) : Eqv (log (ofR (R.ofQ 1)) hp) (ofR (R.ofQ 0)) := by
  refine ⟨?_, ?_⟩
  · show R.Eqv (R.ofQ qhalf * R.log (R.ofQ 1 * R.ofQ 1 + R.ofQ 0 * R.ofQ 0) (hp.sumSq (R.ofQ 0))) (R.ofQ 0)
    have h0 : R.Eqv (R.log (R.ofQ 1 * R.ofQ 1 + R.ofQ 0 * R.ofQ 0) (hp.sumSq (R.ofQ 0))) (R.ofQ 0) :=
      R.eqv_of_exp_eqv (R.eqv_trans (R.exp_log _ _) (R.eqv_trans (RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0)))
        (e2 := .const 1) fun _ => show Q.Eqv (1 * 1 + 0 * 0) 1 by decide) (R.eqv_symm R.exp_zero)))
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) h0) (RE.eqv [] (e1 := .mul (.const qhalf) (.const 0)) (e2 := .const 0) fun _ =>
      show Q.Eqv (qhalf * 0) 0 by decide)
  · show R.Eqv (R.arctan (R.ofQ 0 * R.inv (R.ofQ 1) hp)) (R.ofQ 0)
    exact R.eqv_trans (R.arctan_respects (RE.eqv [R.inv (R.ofQ 1) hp] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by
      show Q.Eqv (0 * v 0) 0
      generalize v 0 = a; pring)) R.arctan_zero

theorem exp_neg_log (z : C) (hz : R.PosBound z.re) (a : Apart0 z) :
    Eqv (cexp (-C.log z hz)) (invA z a) :=
  inv_unique (eqv_trans (mul_respects (eqv_symm (C.exp_log z hz)) (eqv_refl _))
    (exp_mul_exp_neg' _)) (mul_invA z a)
theorem abs_im_log (z : C) (hz : R.PosBound z.re) : R.Le (R.abs (C.log z hz).im) R.piHalf :=
  R.abs_arctan_le_piHalf _
theorem log1p_lip {u : C} (hu : R.Le (n1 u) (R.ofQ (invSucc 1))) :
    R.Le (n1 (lgD 1 2 (ofR (R.ofQ 1) + u) (ld1p hu))) (R.ofQ (qn (lgK 1 2)) * n1 u) := by
  have l := lg_lip ld1 (ld1p hu)
  have e0 := log_one (R.posBound_of_ge 1 ld1.1)
  refine R.le_trans (R.le_of_eqv (n1_respects (show Eqv (lgD 1 2 (ofR (R.ofQ 1) + u) (ld1p hu))
    (lgD 1 2 (ofR (R.ofQ 1) + u) (ld1p hu) + -lgD 1 2 (ofR (R.ofQ 1)) ld1) from ?_))) (R.le_trans l ?_)
  · refine eqv_symm (eqv_trans (add_respects (eqv_refl _) (neg_respects e0)) ?_)
    exact ⟨RE.eqv [(lgD 1 2 (ofR (R.ofQ 1) + u) (ld1p hu)).re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
          show Q.Eqv ((v 0) + -0) ((v 0))
          generalize v 0 = x0; pring,
      RE.eqv [(lgD 1 2 (ofR (R.ofQ 1) + u) (ld1p hu)).im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
          show Q.Eqv ((v 0) + -0) ((v 0))
          generalize v 0 = x0; pring⟩
  · refine R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_of_eqv (n1_respects ?_))
    exact ⟨RE.eqv [u.re] (e1 := .add (.add (.const 1) (.var 0)) (.neg (.const 1))) (e2 := .var 0) fun v => by
          show Q.Eqv (1 + (v 0) + -1) ((v 0))
          generalize v 0 = x0; pring,
      RE.eqv [u.im] (e1 := .add (.add (.const 0) (.var 0)) (.neg (.const 0))) (e2 := .var 0) fun v => by
          show Q.Eqv (0 + (v 0) + -0) ((v 0))
          generalize v 0 = x0; pring⟩
theorem log_scale {M : R} (hM : R.PosBound M) {v : C} (hv : R.PosBound v.re)
    (hMv : R.PosBound (ofR M * v).re) :
    Eqv (C.log (ofR M * v) hMv) (ofR (R.log M hM) + C.log v hv) := by
  refine exp_inj_small ?_ ?_
  · exact eqv_trans (C.exp_log _ _) (eqv_symm (eqv_trans (cexp_add _ _) (mul_respects
      (eqv_trans (cexp_ofR _) (ofR_respects' (R.exp_log M hM))) (C.exp_log v hv))))
  · refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (abs_im_log _ _)
      (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [(C.log v hv).im] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
          show Q.Eqv (0 + (v 0)) ((v 0))
          generalize v 0 = x0; pring)) (abs_im_log _ _))))
      (R.le_trans (R.le_of_eqv (RE.eqv [R.piHalf] (e1 := .add (.var 0) (.var 0)) (e2 := .add (.add (.var 0) (.var 0)) (.const 0)) fun v => by
          show Q.Eqv ((v 0) + (v 0)) ((v 0) + (v 0) + 0)
          generalize v 0 = x0; pring))
        (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.invSucc_nonneg 3)))))
theorem log_near1 {z : C} (hz : R.Le (R.ofQ (invSucc 1)) z.re) {D B : R}
    (hd : R.Le (R.abs ((z.re * z.re + z.im * z.im) + -R.ofQ 1)) D) (hD : R.Le D (R.ofQ (invSucc 1)))
    (hi : R.Le (R.abs z.im) B) (hB : R.Le B (R.ofQ (invSucc 1))) :
    R.Le (n1 (C.log z (R.posBound_of_ge 1 hz))) (R.ofQ (qn 2) * D + R.ofQ (qn 2) * B) := by
  have hB0 : R.Le (R.ofQ 0) B := R.le_trans (R.abs_nonneg _) hi
  have hl := R.abs_log_le4 ((R.posBound_of_ge 1 hz).sumSq z.im) (R.le_trans hd hD)
  have hq : Q.Le 0 qhalf := by decide
  have hinv := inv_le_two hz (R.posBound_of_ge 1 hz)
  have hinv0 := C.R.inv_nonneg (R.posBound_of_ge 1 hz)
  show R.Le (R.abs (R.ofQ qhalf * R.log (z.re * z.re + z.im * z.im) ((R.posBound_of_ge 1 hz).sumSq z.im)) + R.abs (R.arctan (z.im * R.inv z.re (R.posBound_of_ge 1 hz)))) _
  generalize R.inv z.re (R.posBound_of_ge 1 hz) = I at hinv hinv0 ⊢
  have hX : R.Le (R.abs (z.im * I)) (B * R.ofQ (qn 2)) :=
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (C.rmul_le2 hi (R.le_trans (R.le_of_eqv (R.abs_of_nonneg' hinv0)) hinv)
      hB0 (R.abs_nonneg _))
  have hX1 : R.Le (R.abs (z.im * I)) (R.ofQ (qn 1)) :=
    R.le_trans hX (R.le_trans (R.mul_le_mul_right_r hB (R.ofQ_le (Q.ofNat_nonneg 2))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (qn 2))) (e2 := .const (qn 1)) fun _ => by
          show Q.Eqv ((invSucc 1) * (qn 2)) ((qn 1))
          pring)))
  have him := R.le_trans (R.abs_arctan_le (Nat.le_refl 1) hX1) hX
  have hre : R.Le (R.abs (R.ofQ qhalf * R.log _ ((R.posBound_of_ge 1 hz).sumSq z.im))) (R.ofQ qhalf * (R.ofQ (qn 4) * D)) :=
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (C.rmul_le2 (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le hq)))
      (R.le_trans hl (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 4)) hd)) (R.ofQ_le hq) (R.abs_nonneg _))
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (RE.eqv [D, B] (e1 := .add (.mul (.const qhalf) (.mul (.const (qn 4)) (.var 0))) (.mul (.var 1) (.const (qn 2)))) (e2 := .add (.mul (.const (qn 2)) (.var 0)) (.mul (.const (qn 2)) (.var 1))) fun v => by
          show Q.Eqv (qhalf * ((qn 4) * (v 0)) + (v 1) * (qn 2)) ((qn 2) * (v 0) + (qn 2) * (v 1))
          generalize v 0 = x0; generalize v 1 = x1; pring))
theorem log1p_sharp {u : C} (hu : R.Le (n1 u) (R.ofQ (invSucc 1))) (h8 : R.Le (n1 u) (R.ofQ (invSucc 7))) :
    R.Le (n1 (lgD 1 2 (ofR (R.ofQ 1) + u) (ld1p hu))) (R.ofQ (qn 5) * n1 u) := by
  have hρ : R.Eqv (n1 u) (R.abs u.re + R.abs u.im) := R.eqv_refl _
  have ha := R.abs_nonneg u.re
  have hb := R.abs_nonneg u.im
  -- the real part
  have hd : R.Le (R.abs (((R.ofQ 1 + u.re) * (R.ofQ 1 + u.re) + (R.ofQ 0 + u.im) * (R.ofQ 0 + u.im)) + -R.ofQ 1))
      (R.ofQ (qn 2) * R.abs u.re + R.ofQ (invSucc 7) * n1 u) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [u.re, u.im] (e1 := .add (.add (.mul (.add (.const 1) (.var 0)) (.add (.const 1) (.var 0)))
        (.mul (.add (.const 0) (.var 1)) (.add (.const 0) (.var 1)))) (.neg (.const 1))) (e2 := .add (.add (.var 0) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun v => by
          show Q.Eqv ((1 + (v 0)) * (1 + (v 0)) + (0 + (v 1)) * (0 + (v 1)) + -1) ((v 0) + (v 0) + ((v 0) * (v 0) + (v 1) * (v 1)))
          generalize v 0 = x0; generalize v 1 = x1; pring)))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_add_le _ _) (R.abs_add_le _ _)) ?_))
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add (R.le_of_eqv (R.abs_mul_eqv _ _))
      (R.le_of_eqv (R.abs_mul_eqv _ _)))) ?_
    have hsq : R.Le (R.abs u.re * R.abs u.re + R.abs u.im * R.abs u.im) (n1 u * n1 u) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs u.re, R.abs u.im] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.const 0) (.mul (.var 0) (.var 1)))) fun v => by
          show Q.Eqv ((v 0) * (v 0) + (v 1) * (v 1)) ((v 0) * (v 0) + (v 1) * (v 1) + 0 * ((v 0) * (v 1)))
          generalize v 0 = x0; generalize v 1 = x1; pring)) (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_right_r
          (R.ofQ_le (by decide) : R.Le (R.ofQ 0) (R.ofQ (qn 2))) (R.mul_nonneg ha hb)))
          (R.le_of_eqv (RE.eqv [R.abs u.re, R.abs u.im] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.const (qn 2)) (.mul (.var 0) (.var 1)))) (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun v => by
          show Q.Eqv ((v 0) * (v 0) + (v 1) * (v 1) + (qn 2) * ((v 0) * (v 1))) (((v 0) + (v 1)) * ((v 0) + (v 1)))
          generalize v 0 = x0; generalize v 1 = x1; pring)))
    have hsq8 := R.le_trans hsq (R.mul_le_mul_right_r h8 (n1_nonneg u))
    exact R.le_trans (R.add_le_add (R.le_refl _) hsq8) (R.le_of_eqv (RE.eqv [R.abs u.re, R.ofQ (invSucc 7) * n1 u] (e1 := .add (.add (.var 0) (.var 0)) (.var 1)) (e2 := .add (.mul (.const (qn 2)) (.var 0)) (.var 1)) fun v => by
          show Q.Eqv ((v 0) + (v 0) + (v 1)) ((qn 2) * (v 0) + (v 1))
          generalize v 0 = x0; generalize v 1 = x1; pring))
  have h2a : R.Le (R.ofQ (qn 2) * R.abs u.re + R.ofQ (invSucc 7) * n1 u) (R.ofQ (invSucc 1)) := by
    have t1 := R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg 2)) (R.le_trans (abs_re_le u) h8)
    have t2 := R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 7)) h8
    refine R.le_trans (R.add_le_add t1 t2) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (qn 2)) (.const (invSucc 7))) (.mul (.const (invSucc 7)) (.const (invSucc 7)))) (e2 := .const (qn 2 * invSucc 7 + invSucc 7 * invSucc 7)) fun _ => by
          show Q.Eqv ((qn 2) * (invSucc 7) + (invSucc 7) * (invSucc 7)) ((qn 2 * invSucc 7 + invSucc 7 * invSucc 7))
          pring))
      (R.ofQ_le (by decide)))
  have hbi : R.Le (R.abs (ofR (R.ofQ 1) + u).im) (R.abs u.im) :=
    R.le_of_eqv (R.abs_respects (RE.eqv [u.im] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
          show Q.Eqv (0 + (v 0)) ((v 0))
          generalize v 0 = x0; pring))
  have hb2 : R.Le (R.abs u.im) (R.ofQ (invSucc 1)) :=
    R.le_trans (R.le_trans (abs_im_le u) h8) (R.ofQ_le (by decide))
  refine R.le_trans (log_near1 (ld1p hu).1 hd h2a hbi hb2) ?_
  -- `2(2|a| + ρ/8) + 2|b| ≤ 5ρ`
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs u.re, R.abs u.im] (e1 := .add (.mul (.const (qn 2)) (.add (.mul (.const (qn 2)) (.var 0))
      (.mul (.const (invSucc 7)) (.add (.var 0) (.var 1))))) (.mul (.const (qn 2)) (.var 1))) (e2 := .add (.mul (.const (Q.frac 17 3)) (.var 0)) (.mul (.const (Q.frac 9 3)) (.var 1))) fun v => by
          show Q.Eqv ((qn 2) * ((qn 2) * (v 0) + (invSucc 7) * ((v 0) + (v 1))) + (qn 2) * (v 1)) ((Q.frac 17 3) * (v 0) + (Q.frac 9 3) * (v 1))
          generalize v 0 = x0; generalize v 1 = x1; pring)) ?_
  refine R.le_trans (R.add_le_add (R.mul_le_mul_right_r (R.ofQ_le (by decide) :
    R.Le (R.ofQ (Q.frac 17 3)) (R.ofQ (qn 5))) ha) (R.mul_le_mul_right_r (R.ofQ_le (by decide) :
    R.Le (R.ofQ (Q.frac 9 3)) (R.ofQ (qn 5))) hb)) (R.le_of_eqv ?_)
  exact RE.eqv [R.abs u.re, R.abs u.im] (e1 := .add (.mul (.const (qn 5)) (.var 0)) (.mul (.const (qn 5)) (.var 1))) (e2 := .mul (.const (qn 5)) (.add (.var 0) (.var 1))) fun v => by
          show Q.Eqv ((qn 5) * (v 0) + (qn 5) * (v 1)) ((qn 5) * ((v 0) + (v 1)))
          generalize v 0 = x0; generalize v 1 = x1; pring
theorem log_shift5 {z : C} (hz : R.PosBound z.re) (hz1 : R.PosBound (z + ofR (R.ofQ 1)).re)
    (a : Apart0 z) (hu : R.Le (n1 (invA z a)) (R.ofQ (invSucc 1)))
    (hK : R.Le (R.ofQ (qn l1pK) * n1 (invA z a)) (R.ofQ (invSucc 3))) :
    Eqv (C.log (z + ofR (R.ofQ 1)) hz1 + -C.log z hz) (lgD 1 2 (ofR (R.ofQ 1) + invA z a) (ld1p hu)) := by
  have hv := R.le_trans (log1p_sharp hu (l1p_h8 hK)) hK
  refine exp_inj_small ?_ ?_
  · refine eqv_trans (cexp_add _ _) (eqv_trans (mul_respects (C.exp_log _ _) (exp_neg_log z hz a))
      (eqv_trans (dm_alg z _) (eqv_trans (add_respects (mul_invA z a) (one_mul_eqv' _))
        (eqv_symm (C.exp_log _ _)))))
  · refine R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _)
      (R.add_le_add (abs_im_log _ _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) (abs_im_log _ _))))
      (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_trans (abs_im_le _) hv)))


end C

end TDLean.PureReal
