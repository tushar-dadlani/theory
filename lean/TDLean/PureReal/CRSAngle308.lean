/-
  TDLean.PureReal.CRSAngle308 -- **H267: the angle hypotheses of the Riemann–Siegel certificate from rational checks, with no axioms at all** (the parts of `TDLean.Constructive.CxRSAngle` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave314.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRSCert308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

/-- `sin t ≥ 0` on `[0, 2]`. -/
theorem crsang_re1  :
    Q.Eqv (0) (0 * qhalf) := by pring

theorem R.sin_nonneg_two {t : R} (h0 : R.Le (R.ofQ 0) t) (h2 : R.Le t (R.ofQ 2)) : R.Le (R.ofQ 0) (R.sin t) := by
  refine R.le_cases (t + -R.ofQ 1) (fun hle => ?_) (fun hge => ?_)
  · have h1 : R.Le t (R.ofQ 1) :=
      R.le_trans (R.le_of_eqv (RE.eqvQ [t] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) (by decide +kernel)))
        (R.le_trans (R.add_le_add hle (R.le_refl _)) (R.le_of_eqv (RE.eqvQ [] (e1 := .add (.const 0) (.const 1)) (e2 := .const 1)
          (by decide +kernel))))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .const (0 * qhalf)) fun v => crsang_re1 )) (R.sin_ge_half_real (a := 0) (Q.le_refl _) (by decide) h0 h1)
  · have h1 : R.Le (R.ofQ 1) t :=
      R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1)) (by decide +kernel))) (R.le_trans (R.add_le_add hge (R.le_refl _)) (R.le_of_eqv (RE.eqvQ [t]
          (e1 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) (e2 := .var 0) (by decide +kernel))))
    exact R.le_trans (R.ofQ_le (by unfold qthird Q.Le; decide)) (R.sin_ge_third_real h1 h2)

theorem R.neg_neg_eqvA (u : R) : R.Eqv (- -u) u :=
  RE.eqvQ [u] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) (by decide +kernel)

/-- **`cos` is decreasing on `[0, 2]`**: `cos y ≤ cos x` for `0 ≤ x ≤ y ≤ 2`. -/
theorem R.cos_anti_two {x y : R} (h0 : R.Le (R.ofQ 0) x) (hxy : R.Le x y) (h2 : R.Le y (R.ofQ 2)) :
    R.Le (R.cos y) (R.cos x) := by
  have e2 : R.Eqv (R.ofQ 2) (R.ofQ (qn 2)) := R.ofQ_eqv (by decide)
  have hF := R.cos_hasDerivR 2
  have hG := R.HasDerivOnR.congr (R.HasDerivOnR.neg (R.cos_hasDerivR 2)) fun t => R.neg_neg_eqvA (R.sin t)
  have hFG : ∀ t, R.Le (R.abs t) (R.ofQ (qn 2)) → R.Le x t → R.Le (R.abs (-R.sin t)) (R.sin t) := fun t ht hxt => by
    have ht2 : R.Le t (R.ofQ 2) := R.le_trans (R.le_abs_self' t) (R.le_of_le_of_eqv ht (R.eqv_symm e2))
    have hs := R.sin_nonneg_two (R.le_trans h0 hxt) ht2
    exact R.le_of_eqv (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg' hs))
  have hx2 : R.Le (R.abs x) (R.ofQ (qn 2)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg' h0) (R.le_trans hxy (R.le_of_le_of_eqv h2 e2))
  have hy2 : R.Le (R.abs y) (R.ofQ (qn 2)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg' (R.le_trans h0 hxy)) (R.le_of_le_of_eqv h2 e2)
  have mv := R.mean_value_cmp hF hG (fun e => R.cos_respects e) (fun e => R.neg_respects (R.cos_respects e)) hFG
    (by decide) hx2 hy2 hxy
  have h := R.le_trans (R.abs_nonneg _) mv
  -- `0 ≤ −cos y − (−cos x)`
  refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.cos y, R.cos x] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) (by decide +kernel))) (R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv ?_))
  exact RE.eqvQ [R.cos y, R.cos x] (e1 := .add (.var 0) (.add (.neg (.var 0)) (.neg (.neg (.var 1))))) (e2 := .var 1) (by decide +kernel)

namespace C

/-- `cos b ≤ cos z` for `|z| ≤ b ≤ 2`. -/
theorem cos_ge_of_abs_le {z : R} {b : Q} (h2 : Q.Le b 2) (hz : R.Le (R.abs z) (R.ofQ b)) :
    R.Le (R.cos (R.ofQ b)) (R.cos z) := by
  have hb2 : R.Le (R.ofQ b) (R.ofQ 2) := R.ofQ_le h2
  refine R.le_cases z (fun hle => ?_) (fun hge => ?_)
  · have h0 : R.Le (R.ofQ 0) (-z) :=
      R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 0) (e2 := .neg (.const 0)) (by decide +kernel))) (R.neg_le_neg hle)
    have hz' : R.Le (-z) (R.ofQ b) := R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv z) hz)
    exact R.le_of_le_of_eqv (R.cos_anti_two h0 hz' hb2) (R.cos_neg z)
  · exact R.cos_anti_two hge (R.le_trans (R.le_abs_self' z) hz) hb2

/-- **`CosLow φ Kk`** from `1/(Kk+1) ≤ (lower enclosure of cos φ)`, `0 ≤ φ ≤ 2`. -/
theorem cosLow_of {φ : Q} {Kk : Nat} (h0 : Q.Le 0 φ) (h2 : Q.Le φ 2) (h7 : Q.Le φ (qn MT))
    (hk : Q.Le (invSucc Kk) (cφI φ).1) : CosLow φ Kk := fun _ hy0 hyφ =>
  R.le_trans (R.ofQ_le hk) (R.le_trans (cφI_spec h0 h7).1 (R.cos_anti_two hy0 hyφ (R.ofQ_le h2)))

/-- **`BoxLow b Kk`** from `1/(Kk+1) ≤ negLo 1 · (lower enclosure of cos b)`, `0 ≤ b ≤ 2`. -/
theorem boxLow_of {b : Q} {Kk : Nat} (h0 : Q.Le 0 b) (h2 : Q.Le b 2) (h7 : Q.Le b (qn MT)) (hn : negLoOK 1 = true)
    (hn0 : Q.Le 0 (negLo 1)) (hcb : Q.Le 0 (cφI b).1) (hk : Q.Le (invSucc Kk) (negLo 1 * (cφI b).1)) : BoxLow b Kk := by
  intro u hu
  obtain ⟨hre, him⟩ := hu
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (cexp_re_eqv u))
  have he : R.Le (R.ofQ (negLo 1)) (R.exp u.re) :=
    R.le_trans (negLo_spec hn) (R.exp_mono (R.le_trans (R.le_of_eqv (ofQ_neg_eqvR 1)) (R.neg_le_of_abs_le hre)))
  have hc : R.Le (R.ofQ (cφI b).1) (R.cos u.im) :=
    R.le_trans (cφI_spec h0 h7).1 (cos_ge_of_abs_le h2 him)
  exact R.le_trans (R.ofQ_le hk) (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _))
    (rmul_le2 he hc (R.le_trans (R.ofQ_le hn0) he) (R.ofQ_le hcb)))

end C

end TDLean.PureReal
