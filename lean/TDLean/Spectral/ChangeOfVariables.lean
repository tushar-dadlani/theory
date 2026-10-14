/-
  TDLean.Spectral.ChangeOfVariables

  ORACLE: spectral-theory/ChangeOfVariables.v

  What the Rocq file proves (classical `R`, stdlib `RiemannInt`). For Rocq `C1_fun`s
  `F, g` (differentiable everywhere with continuous derivative), with
  `dcomp F g t = F'(g t) · g'(t)`:
  * `comp_deriv`: `F ∘ g` has derivative `dcomp F g t` at every `t` (chain rule);
  * `dcomp_cont`: `dcomp F g` is continuous;
  * `comp_C1_val`: the bundled composite evaluates to `F (g t)` (definitional);
  * `change_of_variables`: `∫_a^b dcomp F g = F(g b) - F(g a)`;
  * `cov_integral`: `∫_a^b dcomp F g = ∫_{g a}^{g b} F'`.

  Transcription. Rocq `C1_fun` ↦ `ContDiff ℝ 1`; `derive F (diff0 F)` ↦ `deriv F`;
  `RiemannInt pr` ↦ the interval integral `∫ t in a..b`. The Rocq theorems take a
  Riemann-integrability proof `pr` as an argument; in Lean no such hypothesis is needed (the
  integrands are continuous, hence interval integrable — `dcomp_intervalIntegrable`), so the
  Lean statements are unconditional.

  mathlib identifications. `comp_deriv` is `HasDerivAt.comp`; `change_of_variables` is FTC-2
  (`intervalIntegral.integral_eq_sub_of_hasDerivAt`); `cov_integral` is mathlib's
  substitution rule `intervalIntegral.integral_comp_mul_deriv` specialised to `g ↦ F'`
  (`cov_integral_eq_mathlib` derives it that way, independently of FTC on `F`).

  Findings. All correct. Note the Rocq file's "change of variables" is the
  known-antiderivative form only (as its header says); mathlib's `integral_comp_mul_deriv`
  is the general continuous-integrand form the header lists as future work.
  No `Admitted` in the Rocq file.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace TDLean.Spectral.ChangeOfVariables

open intervalIntegral

/-- The substituted integrand `(F' ∘ g) · g'`. -/
noncomputable def dcomp (F g : ℝ → ℝ) (t : ℝ) : ℝ := deriv F (g t) * deriv g t

variable {F g : ℝ → ℝ}

/-- ORACLE: spectral-theory/ChangeOfVariables.v : comp_deriv. -/
theorem comp_deriv (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) (t : ℝ) :
    HasDerivAt (fun s => F (g s)) (dcomp F g t) t :=
  ((hF.differentiable one_ne_zero) (g t)).hasDerivAt.comp t
    ((hg.differentiable one_ne_zero) t).hasDerivAt

/-- ORACLE: spectral-theory/ChangeOfVariables.v : dcomp_cont. -/
theorem dcomp_cont (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) : Continuous (dcomp F g) :=
  ((hF.continuous_deriv le_rfl).comp hg.continuous).mul (hg.continuous_deriv le_rfl)

/-- The composite is again `C¹` (Rocq `comp_C1` bundles exactly this). -/
theorem comp_C1 (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (F ∘ g) :=
  hF.comp hg

/-- ORACLE: spectral-theory/ChangeOfVariables.v : comp_C1_val. Definitional, as in Rocq. -/
theorem comp_C1_val (F g : ℝ → ℝ) (t : ℝ) : (F ∘ g) t = F (g t) := rfl

/-- The Rocq hypothesis `pr` is automatic. -/
theorem dcomp_intervalIntegrable (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) (a b : ℝ) :
    IntervalIntegrable (dcomp F g) MeasureTheory.volume a b :=
  (dcomp_cont hF hg).intervalIntegrable a b

/-- ORACLE: spectral-theory/ChangeOfVariables.v : change_of_variables. -/
theorem change_of_variables (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) (a b : ℝ) :
    ∫ t in a..b, dcomp F g t = F (g b) - F (g a) :=
  integral_eq_sub_of_hasDerivAt (fun t _ => comp_deriv hF hg t)
    (dcomp_intervalIntegrable hF hg a b)

/-- ORACLE: spectral-theory/ChangeOfVariables.v : cov_integral. -/
theorem cov_integral (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) (a b : ℝ) :
    ∫ t in a..b, dcomp F g t = ∫ u in g a..g b, deriv F u := by
  rw [change_of_variables hF hg, integral_deriv_eq_sub' F rfl
    (fun x _ => (hF.differentiable one_ne_zero) x)
    (hF.continuous_deriv le_rfl).continuousOn]

/-- The same identity derived from mathlib's substitution rule
    `intervalIntegral.integral_comp_mul_deriv`. -/
theorem cov_integral_eq_mathlib (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) (a b : ℝ) :
    ∫ t in a..b, dcomp F g t = ∫ u in g a..g b, deriv F u :=
  integral_comp_mul_deriv (fun x _ => ((hg.differentiable one_ne_zero) x).hasDerivAt)
    (hg.continuous_deriv le_rfl).continuousOn (hF.continuous_deriv le_rfl)

end TDLean.Spectral.ChangeOfVariables
