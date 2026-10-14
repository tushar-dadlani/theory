/-
  TDLean.Spectral.CArgPath

  ORACLE: spectral-theory/CArgPath.v

  WHAT IS PROVED. All eleven Rocq results. Along a path `γ` on `[a, b]` (`a ≤ b`) with
  `F' = Fd`, `F(γ u) ≠ 0`, and the two components `q1, q2` of the log-derivative
  `Fd(γ u)/F(γ u) · γ'(u)` continuous on `[a, b]`, the real functions
  `Lgfun u = log ‖F(γ a)‖ + ∫ₐᵘ q1`, `phfun u = argseed (F(γ a)) + ∫ₐᵘ q2`
  have derivatives `q1`, `q2` on `[a, b]` (`HLd`, `Hpd`), match `F(γ a)` in polar form at
  `u = a` (`Lgfun_a`, `phfun_a`, `HstartR`, `HstartI`), and therefore (by
  `CPathLift.path_polar_lift`)
    `F(γ u) = e^{Lgfun u} (cos phfun u, sin phfun u)` for `u ∈ [a, b]` (`path_arg`).
  The functions are constructed, not assumed.

  TRANSCRIPTION. Rocq's `primitive Hab pr u` (stdlib `RiemannInt.primitive`) is
  `∫ₐᵘ f` for `u ∈ [a, b]` and affine outside, with slopes `f a`, `f b`; that is exactly
  the integral of `f` extended by constants outside `[a, b]`, which is how it is defined here
  (`primitive f hab u = ∫ₐᵘ f (projIcc a b u)`), so that, as in Rocq, the derivative exists
  two-sidedly at the endpoints. On `[a, b]` it is mathlib's `∫ x in a..u, f x`
  (`primitive_eq_integral`). Rocq's `Qlog`, `q1`, `q2` are `CPathLift.Qlog`, `q1`, `q2`
  (same definitions); `HgR`, `HgI` are `HasDerivAt γ (γ' u) u` (`CPathFTC.hasDerivAt_iff_re_im`),
  `is_Cderiv ↔ HasDerivAt`, `continuity_pt ↔ ContinuousAt`, `Cmod = ‖·‖`; Rocq's `ln` of the
  positive `Cmod` is `Real.log`.

  MATHLIB IDENTIFICATIONS. `Lgfun + i·phfun` is a continuous logarithm of `F ∘ γ` on
  `[a, b]`: `F(γ u) = exp (Lgfun u + i phfun u)` (`path_arg_exp`); `Lgfun u = log ‖F(γ u)‖`
  (`Lgfun_eq_log_norm`); `phfun` is a continuous lift of mathlib's principal argument:
  `arg (F(γ u)) = toIocMod 2π (-π) (phfun u)` (`arg_eq_toIocMod_phfun`), equivalently
  `(phfun u : Real.Angle) = arg (F(γ u))` (`phfun_coe_angle`); at the start
  `phfun a = arg (F(γ a))` (`phfun_a_eq_arg`, via `CArgSeed.argseed_eq_arg`).

  FINDINGS. All true as stated, none vacuous. `Hab` is used only to define `primitive`
  (Rocq's `primitive` takes it); `path_polar_lift` does not use it. Axioms: the standard three.
-/
import TDLean.Spectral.CPathLift
import TDLean.Spectral.CArgSeed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace TDLean.Spectral.CArgPath

open Complex Set TDLean.Spectral.CPathLift TDLean.Spectral.CArgSeed

/-! ## Rocq's `primitive`: the integral of the constant extension -/

/-- Rocq stdlib `primitive h pr`: `∫ₐᵘ f` on `[a, b]`, affine outside with slopes `f a`,
    `f b` — the integral of `f ∘ projIcc a b`. -/
noncomputable def primitive (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (u : ℝ) : ℝ :=
  ∫ x in a..u, f (projIcc a b hab x)

theorem continuous_ext (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Continuous fun x => f (projIcc a b hab x) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    fun x => (projIcc a b hab x).2

/-- On `[a, b]`, Rocq's `primitive` is mathlib's interval integral. -/
theorem primitive_eq_integral (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (u : ℝ)
    (hu : u ∈ Icc a b) : primitive f hab u = ∫ x in a..u, f x := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hu.1] at hx
  simp [projIcc_of_mem hab ⟨hx.1, hx.2.trans hu.2⟩]

/-- ORACLE: spectral-theory/CArgPath.v : primitive_at_a. -/
theorem primitive_at_a (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) : primitive f hab a = 0 :=
  intervalIntegral.integral_same

/-- Rocq stdlib `RiemannInt_P28`: the derivative of `primitive` at `u ∈ [a, b]` is `f u`. -/
theorem primitive_hasDerivAt (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (u : ℝ) (hu : u ∈ Icc a b) :
    HasDerivAt (primitive f hab) (f u) u := by
  have hc := continuous_ext f hab hf
  have h := hc.integral_hasStrictDerivAt a u
  simpa [projIcc_of_mem hab hu] using h.hasDerivAt

section ArgPath

variable (F Fd : ℂ → ℂ) (gam gam' : ℝ → ℂ) {a b : ℝ} (Hab : a ≤ b)

/-- ORACLE: spectral-theory/CArgPath.v : Lgfun. `log ‖F(γ a)‖ + ∫ₐᵘ q1`. -/
noncomputable def Lgfun (u : ℝ) : ℝ :=
  Real.log ‖F (gam a)‖ + primitive (q1 F Fd gam gam') Hab u

/-- ORACLE: spectral-theory/CArgPath.v : phfun. `argseed (F(γ a)) + ∫ₐᵘ q2`. -/
noncomputable def phfun (u : ℝ) : ℝ :=
  argseed (F (gam a)) + primitive (q2 F Fd gam gam') Hab u

variable (Hq1 : ∀ u ∈ Icc a b, ContinuousAt (q1 F Fd gam gam') u)
  (Hq2 : ∀ u ∈ Icc a b, ContinuousAt (q2 F Fd gam gam') u)

include Hq1 in
/-- ORACLE: spectral-theory/CArgPath.v : HLd. -/
theorem HLd (u : ℝ) (hu : u ∈ Icc a b) :
    HasDerivAt (Lgfun F Fd gam gam' Hab) (q1 F Fd gam gam' u) u := by
  have := (primitive_hasDerivAt _ Hab (fun x hx => (Hq1 x hx).continuousWithinAt) u hu)
  unfold Lgfun; exact this.const_add _

include Hq2 in
/-- ORACLE: spectral-theory/CArgPath.v : Hpd. -/
theorem Hpd (u : ℝ) (hu : u ∈ Icc a b) :
    HasDerivAt (phfun F Fd gam gam' Hab) (q2 F Fd gam gam' u) u := by
  have := (primitive_hasDerivAt _ Hab (fun x hx => (Hq2 x hx).continuousWithinAt) u hu)
  unfold phfun; exact this.const_add _

include Hab in
/-- ORACLE: spectral-theory/CArgPath.v : Haa. -/
theorem Haa : a ∈ Icc a b := ⟨le_rfl, Hab⟩

variable (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0)

include Hab Hne in
/-- ORACLE: spectral-theory/CArgPath.v : Fa_ne0. -/
theorem Fa_ne0 : F (gam a) ≠ 0 := Hne a (Haa Hab)

include Hab Hne in
/-- ORACLE: spectral-theory/CArgPath.v : Cmod_Fa_pos. -/
theorem Cmod_Fa_pos : 0 < ‖F (gam a)‖ := norm_pos_iff.2 (Fa_ne0 F gam Hab Hne)

include Hne in
/-- ORACLE: spectral-theory/CArgPath.v : Lgfun_a. -/
theorem Lgfun_a : Real.exp (Lgfun F Fd gam gam' Hab a) = ‖F (gam a)‖ := by
  rw [Lgfun, primitive_at_a, add_zero, Real.exp_log (Cmod_Fa_pos F gam Hab Hne)]

/-- ORACLE: spectral-theory/CArgPath.v : phfun_a. -/
theorem phfun_a : phfun F Fd gam gam' Hab a = argseed (F (gam a)) := by
  rw [phfun, primitive_at_a, add_zero]

include Hne in
/-- `phfun a` is mathlib's principal argument of `F(γ a)`. -/
theorem phfun_a_eq_arg : phfun F Fd gam gam' Hab a = arg (F (gam a)) := by
  rw [phfun_a, argseed_eq_arg _ (Fa_ne0 F gam Hab Hne)]

include Hne in
/-- ORACLE: spectral-theory/CArgPath.v : HstartR. -/
theorem HstartR : (F (gam a)).re
    = Real.exp (Lgfun F Fd gam gam' Hab a) * Real.cos (phfun F Fd gam gam' Hab a) := by
  rw [Lgfun_a F Fd gam gam' Hab Hne, phfun_a]
  exact (argseed_spec _ (Fa_ne0 F gam Hab Hne)).1

include Hne in
/-- ORACLE: spectral-theory/CArgPath.v : HstartI. -/
theorem HstartI : (F (gam a)).im
    = Real.exp (Lgfun F Fd gam gam' Hab a) * Real.sin (phfun F Fd gam gam' Hab a) := by
  rw [Lgfun_a F Fd gam gam' Hab Hne, phfun_a]
  exact (argseed_spec _ (Fa_ne0 F gam Hab Hne)).2

variable (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
  (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))

include Hq1 Hq2 Hne Hg HF in
/-- ORACLE: spectral-theory/CArgPath.v : path_arg.
    The constructed argument: `F(γ u) = e^{Lgfun u}(cos phfun u, sin phfun u)` on `[a, b]`. -/
theorem path_arg (u : ℝ) (hu : u ∈ Icc a b) :
    (F (gam u)).re
        = Real.exp (Lgfun F Fd gam gam' Hab u) * Real.cos (phfun F Fd gam gam' Hab u)
    ∧ (F (gam u)).im
        = Real.exp (Lgfun F Fd gam gam' Hab u) * Real.sin (phfun F Fd gam gam' Hab u) :=
  path_polar_lift F Fd gam gam' _ _ a b Hg HF Hne (HLd F Fd gam gam' Hab Hq1)
    (Hpd F Fd gam gam' Hab Hq2) (HstartR F Fd gam gam' Hab Hne)
    (HstartI F Fd gam gam' Hab Hne) u hu

include Hq1 Hq2 Hne Hg HF in
/-- `Lgfun + i·phfun` is a continuous logarithm of `F ∘ γ` on `[a, b]`. -/
theorem path_arg_exp (u : ℝ) (hu : u ∈ Icc a b) :
    F (gam u) = Complex.exp ((Lgfun F Fd gam gam' Hab u : ℂ)
      + (phfun F Fd gam gam' Hab u : ℂ) * I) :=
  (CPolarPath.polar_iff_exp _ _ _).1 (path_arg F Fd gam gam' Hab Hq1 Hq2 Hne Hg HF u hu)

include Hq1 Hq2 Hne Hg HF in
/-- `Lgfun u = log ‖F(γ u)‖` on `[a, b]`. -/
theorem Lgfun_eq_log_norm (u : ℝ) (hu : u ∈ Icc a b) :
    Lgfun F Fd gam gam' Hab u = Real.log ‖F (gam u)‖ := by
  rw [path_arg_exp F Fd gam gam' Hab Hq1 Hq2 Hne Hg HF u hu, Complex.norm_exp]
  simp

include Hq1 Hq2 Hne Hg HF in
/-- `phfun` is a continuous lift of the principal argument:
    `arg (F(γ u)) = toIocMod 2π (-π) (phfun u)` on `[a, b]`. -/
theorem arg_eq_toIocMod_phfun (u : ℝ) (hu : u ∈ Icc a b) :
    arg (F (gam u)) = toIocMod Real.two_pi_pos (-Real.pi) (phfun F Fd gam gam' Hab u) := by
  rw [path_arg_exp F Fd gam gam' Hab Hq1 Hq2 Hne Hg HF u hu, arg_exp]
  simp

include Hq1 Hq2 Hne Hg HF in
/-- `phfun u` is an argument of `F(γ u)` modulo `2π`. -/
theorem phfun_coe_angle (u : ℝ) (hu : u ∈ Icc a b) :
    (phfun F Fd gam gam' Hab u : Real.Angle) = (arg (F (gam u)) : Real.Angle) := by
  rw [arg_eq_toIocMod_phfun F Fd gam gam' Hab Hq1 Hq2 Hne Hg HF u hu]
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  refine ⟨toIocDiv Real.two_pi_pos (-Real.pi) (phfun F Fd gam gam' Hab u), ?_⟩
  rw [self_sub_toIocMod, zsmul_eq_mul, mul_comm]

end ArgPath

end TDLean.Spectral.CArgPath
