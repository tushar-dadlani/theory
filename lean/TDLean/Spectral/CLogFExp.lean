/-
  TDLean.Spectral.CLogFExp

  ORACLE: spectral-theory/CLogFExp.v

  WHAT IS PROVED. A holomorphic logarithm on a disc, in exponential form (`logF_exp`): if `F` has
  derivative `Fp` on `{|z| < R}`, `Fp` is holomorphic there, `F` has no zero there, and
  `Fp/F` is `CcontC`, then there are `G` and a constant `Cc` with `G' = Fp/F` on the disc and
  `F = Cc · e^{G}` on the disc. Route (as in Rocq): `G` is the disc primitive of `Fp/F`
  (`CPrimitiveDisk.primitive_on_disk`), `F · e^{−G}` has derivative `0` (product and chain
  rules), hence is constant (`CDerivConst.Cderiv0_const`), equal to `Cc = F(0)·e^{−G(0)}`. The
  one Rocq result is ported.

  MATHLIB IDENTIFICATIONS. `is_Cderiv` is `HasDerivAt`, `Cexpf` is `Complex.exp`, `disk R` is
  `Metric.ball 0 R` (`CPrimitiveDisk.disk_eq_ball`). The constant can be absorbed
  (`Cc = exp (log Cc)`, `Cc ≠ 0`): a zero-free holomorphic function on a disc is `exp ∘ G` with
  `G` holomorphic on the disc (`exists_log_ball`, using only `DifferentiableOn ℂ F (ball 0 R)`).
  The consequence the header wants is `log ‖F‖ = log ‖Cc‖ + Re G` (`log_norm_eq`). Where `F`
  takes values in `Complex.slitPlane`, the principal branch `Complex.log ∘ F` is such a
  primitive (`clog_comp_hasDerivAt`, mathlib `HasDerivAt.clog`); `G` itself is in general not
  `Complex.log ∘ F` (it is a continuous branch, cf. the lift `CArgPath.phfun` of `arg`).

  FINDINGS. True as stated, not vacuous. Redundant hypotheses: the holomorphy of `Fp` (on an
  open disc, the derivative of a holomorphic function is holomorphic), `CcontC (Fp/F)` (an
  artifact of the Rocq integral's global continuity witness), and `0 < R`; `exists_log_ball`
  assumes none of them.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPrimitiveDisk
import TDLean.Spectral.CDerivConst
import TDLean.Spectral.CexpfDeriv
import TDLean.Spectral.CHoloCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace TDLean.Spectral.CLogFExp

open Complex Metric Set TDLean.Spectral.CSegInt TDLean.Spectral.CPrimitiveDisk

/-- `F · e^{−G}` has derivative `0` where `G' = F'/F` and `F ≠ 0`. -/
theorem hasDerivAt_mul_exp_neg {F Fp G : ℂ → ℂ} {z : ℂ} (hF : HasDerivAt F (Fp z) z)
    (hG : HasDerivAt G (Fp z * (F z)⁻¹) z) (hFz : F z ≠ 0) :
    HasDerivAt (fun w => F w * exp (-G w)) 0 z := by
  have h := hF.mul (CexpfDeriv.Cexpf_comp_deriv (fun w => -G w) z _ hG.neg)
  convert h using 1
  field_simp
  ring

/-- ORACLE: spectral-theory/CLogFExp.v : logF_exp.
On `{|z| < R}`, a zero-free `F` with derivative `Fp` is `Cc · e^{G}` with `G' = Fp/F`. -/
theorem logF_exp (Rr : ℝ) (F Fp : ℂ → ℂ) (hR : 0 < Rr)
    (HFhol : ∀ z, disk Rr z → HasDerivAt F (Fp z) z)
    (HFphol : ∀ z, disk Rr z → ∃ d, HasDerivAt Fp d z)
    (HFne0 : ∀ z, disk Rr z → F z ≠ 0)
    (Hcont : CcontC fun w => Fp w * (F w)⁻¹) :
    ∃ (G : ℂ → ℂ) (Cc : ℂ), (∀ z, disk Rr z → HasDerivAt G (Fp z * (F z)⁻¹) z) ∧
      ∀ z, disk Rr z → F z = Cc * exp (G z) := by
  have Hghol : ∀ z, disk Rr z → ∃ d, HasDerivAt (fun w => Fp w * (F w)⁻¹) d z := by
    intro z hz
    obtain ⟨d, hd⟩ := HFphol z hz
    exact ⟨_, CHoloCalculus.Cderiv_div hd (HFhol z hz) (HFne0 z hz)⟩
  obtain ⟨G, HG⟩ := primitive_on_disk Rr _ Hcont hR Hghol
  have h0 : disk Rr 0 := by simpa [disk] using hR
  refine ⟨G, F 0 * exp (-G 0), HG, fun z hz => ?_⟩
  have hc := CDerivConst.Cderiv0_const (disk Rr) (disk_convex Rr)
    (fun w => F w * exp (-G w))
    (fun w hw => hasDerivAt_mul_exp_neg (HFhol w hw) (HG w hw) (HFne0 w hw)) z 0 hz h0
  simp only at hc
  rw [← hc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- mathlib form, constant absorbed and all redundant hypotheses dropped: a zero-free
holomorphic function on a disc is `exp ∘ G` with `G` holomorphic on the disc. -/
theorem exists_log_ball {F : ℂ → ℂ} {Rr : ℝ} (hF : DifferentiableOn ℂ F (ball 0 Rr))
    (hne : ∀ z ∈ ball (0 : ℂ) Rr, F z ≠ 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 Rr) ∧ ∀ z ∈ ball (0 : ℂ) Rr, F z = exp (G z) := by
  rcases le_or_gt Rr 0 with hR | hR
  · exact ⟨0, by simp [ball_eq_empty.2 hR], by simp [ball_eq_empty.2 hR]⟩
  have hFd : ∀ z ∈ ball (0 : ℂ) Rr, HasDerivAt F (deriv F z) z := fun z hz =>
    ((hF z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hg : DifferentiableOn ℂ (fun w => deriv F w * (F w)⁻¹) (ball 0 Rr) :=
    ((hF.deriv isOpen_ball).mul (hF.inv hne))
  obtain ⟨G0, hG0⟩ := primitive_on_disk_mathlib hg
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) Rr := mem_ball_self hR
  set Cc := F 0 * exp (-G0 0) with hCc
  have hCc0 : Cc ≠ 0 := mul_ne_zero (hne 0 h0) (exp_ne_zero _)
  refine ⟨fun w => G0 w + log Cc, fun z hz =>
    ((hG0 z hz).differentiableAt.add_const _).differentiableWithinAt, fun z hz => ?_⟩
  have hc := CDerivConst.Cderiv0_const_mathlib (convex_ball 0 Rr)
    (H := fun w => F w * exp (-G0 w))
    (fun w hw => hasDerivAt_mul_exp_neg (hFd w hw) (hG0 w hw) (hne w hw)) hz h0
  simp only at hc
  rw [Complex.exp_add, exp_log hCc0, hCc, ← hc, mul_comm (exp (G0 z)), mul_assoc,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- The header's consequence: `log ‖F‖ = log ‖Cc‖ + Re G` wherever `F = Cc · e^{G}`, `Cc ≠ 0`. -/
theorem log_norm_eq {F G : ℂ → ℂ} {Cc z : ℂ} (hCc : Cc ≠ 0) (h : F z = Cc * exp (G z)) :
    Real.log ‖F z‖ = Real.log ‖Cc‖ + (G z).re := by
  rw [h, norm_mul, norm_exp, Real.log_mul (norm_ne_zero_iff.2 hCc) (Real.exp_pos _).ne',
    Real.log_exp]

/-- The principal branch: where `F` lands in `slitPlane`, `log ∘ F` is a primitive of `F'/F`
(mathlib `HasDerivAt.clog`). -/
theorem clog_comp_hasDerivAt {F : ℂ → ℂ} {z d : ℂ} (hF : HasDerivAt F d z)
    (hz : F z ∈ slitPlane) : HasDerivAt (fun w => log (F w)) (d * (F z)⁻¹) z := by
  simpa [div_eq_mul_inv] using hF.clog hz

end TDLean.Spectral.CLogFExp
