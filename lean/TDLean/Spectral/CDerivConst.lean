/-
  TDLean.Spectral.CDerivConst

  ORACLE: spectral-theory/CDerivConst.v

  WHAT THE ROCQ FILE PROVES. A function whose complex derivative is `0` at every point of a
  convex set is constant there (`Cderiv0_const`). Proof: along the segment `seg a b t`
  (inside `U` by convexity), `t ↦ Re (H (seg a b t))` and `t ↦ Im (H (seg a b t))` have real
  derivative `0` (`curve_comp_deriv0`, for any real projection `proj` with
  `|proj w| ≤ |w|` that is additive on differences), hence are constant by the mean value
  theorem. Helpers `ReCm`, `ImCm`: `Re (a − b) = Re a − Re b`, likewise `Im`.

  TRANSCRIPTION (`DICTIONARY.md`). `is_Cderiv H z d` is `HasDerivAt H d z`;
  `derivable_pt_lim f x l` is `HasDerivAt f l x` (`CoqReals.derivable_pt_lim_iff`); Rocq's
  `Convex` is `CPrimConv.Convex` (= mathlib `Convex ℝ`, `CPrimConv.Convex_iff`).

  MATHLIB IDENTIFICATIONS. `Cderiv0_const` is the complex case of mathlib's
  `Convex.is_const_of_fderivWithin_eq_zero`; `Cderiv0_const_mathlib` states it with
  `Convex ℝ`. The Lean proof follows Rocq: the chain rule along `seg` (mathlib
  `HasDerivAt.comp`), then `constant_of_has_deriv_right_zero` on `[0, 1]` for `Re` and `Im`.
  `curve_comp_deriv0` uses Rocq's hypotheses on `proj` only to transport the little-o bound
  (`|proj w| ≤ |w|` and additivity on differences).

  FINDINGS. All true as stated, none vacuous. Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.CPrimConv

namespace TDLean.Spectral.CDerivConst

open Complex Set Filter Topology TDLean.Spectral.CPathIntegral TDLean.Spectral.CPrimConv

/-- ORACLE: spectral-theory/CDerivConst.v : ReCm. -/
theorem ReCm (a b : ℂ) : (a - b).re = a.re - b.re := sub_re a b

/-- ORACLE: spectral-theory/CDerivConst.v : ImCm. -/
theorem ImCm (a b : ℂ) : (a - b).im = a.im - b.im := sub_im a b

/-- ORACLE: spectral-theory/CDerivConst.v : curve_comp_deriv0.
If `H' = 0` at `seg a b t`, then for any real projection `proj` with `|proj w| ≤ |w|` that is
additive on differences, `s ↦ proj (H (seg a b s))` has derivative `0` at `t`. -/
theorem curve_comp_deriv0 (proj : ℂ → ℝ) (Hbd : ∀ w, |proj w| ≤ ‖w‖)
    (Hmin : ∀ x y, proj (x - y) = proj x - proj y) (H : ℂ → ℂ) (a b : ℂ) (t : ℝ)
    (Hd : HasDerivAt H 0 (seg a b t)) :
    HasDerivAt (fun s => proj (H (seg a b s))) 0 t := by
  have hc : HasDerivAt (fun s => H (seg a b s)) 0 t := by
    simpa using Hd.comp t (hasDerivAt_seg a b t)
  rw [hasDerivAt_iff_isLittleO] at hc ⊢
  refine Asymptotics.IsLittleO.of_bound fun c hc0 => ?_
  filter_upwards [hc.bound hc0] with s hs
  have e : proj (H (seg a b s)) - proj (H (seg a b t)) - (s - t) • (0 : ℝ) =
      proj (H (seg a b s) - H (seg a b t) - (s - t) • (0 : ℂ)) := by
    simp [Hmin]
  rw [e, Real.norm_eq_abs]
  exact (Hbd _).trans hs

/-- ORACLE: spectral-theory/CDerivConst.v : Cderiv0_const.
Complex derivative `0` on a convex set ⇒ constant there. -/
theorem Cderiv0_const (U : ℂ → Prop) (HU : Convex U) (H : ℂ → ℂ)
    (Hd : ∀ z, U z → HasDerivAt H 0 z) (a b : ℂ) (ha : U a) (hb : U b) : H a = H b := by
  have hcurve : ∀ t, 0 ≤ t → t ≤ 1 → U (seg a b t) := fun t h0 h1 => HU a b ha hb t ⟨h0, h1⟩
  have key : ∀ (proj : ℂ → ℝ), (∀ w, |proj w| ≤ ‖w‖) →
      (∀ x y, proj (x - y) = proj x - proj y) →
      proj (H (seg a b 0)) = proj (H (seg a b 1)) := by
    intro proj hb' hm
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => proj (H (seg a b s))) 0 t :=
      fun t ht => curve_comp_deriv0 proj hb' hm H a b t (Hd _ (hcurve t ht.1 ht.2))
    have := constant_of_has_deriv_right_zero
      (f := fun s => proj (H (seg a b s))) (a := 0) (b := 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      1 ⟨zero_le_one, le_rfl⟩
    exact this.symm
  have hre := key re (fun w => abs_re_le_norm w) (fun x y => sub_re x y)
  have him := key im (fun w => abs_im_le_norm w) (fun x y => sub_im x y)
  rw [seg_0, seg_1] at hre him
  exact Complex.ext hre him

/-- Non-vacuity: on the unit disc, the constant `7` has derivative `0`; and the hypothesis is
genuinely needed — `id` is not constant. -/
theorem Cderiv0_const_example :
    (∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → (fun _ : ℂ => (7 : ℂ)) a = (fun _ : ℂ => (7 : ℂ)) b) ∧
      (id (0 : ℂ) ≠ id (1 / 2)) :=
  ⟨fun a b ha hb => Cderiv0_const (· ∈ Metric.ball (0 : ℂ) 1)
    ((Convex_iff _).2 (convex_ball 0 1)) _ (fun z _ => hasDerivAt_const z 7) a b
    (by simpa using ha) (by simpa using hb), by norm_num⟩

/-- Mathlib form: a function with complex derivative `0` on a convex set (`Convex ℝ`) is
constant there. -/
theorem Cderiv0_const_mathlib {U : Set ℂ} (hU : _root_.Convex ℝ U) {H : ℂ → ℂ}
    (hd : ∀ z ∈ U, HasDerivAt H 0 z) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) : H a = H b :=
  Cderiv0_const (· ∈ U) ((Convex_iff U).2 hU) H hd a b ha hb

end TDLean.Spectral.CDerivConst
