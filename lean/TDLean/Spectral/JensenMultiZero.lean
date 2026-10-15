/-
  TDLean.Spectral.JensenMultiZero

  ORACLE: spectral-theory/JensenMultiZero.v

  WHAT IS PROVED. All 7 Rocq results and the definition `prodfac`. The headline
  `jensen_multi_zero` is Jensen's formula for `F(z) = (∏_{ρ ∈ l} (z − ρ)) · G(z)` with `G` entire
  and nowhere zero and finitely many complex zeros `‖ρ‖ < R`: for every Riemann-integrability
  witness `pr` of `t ↦ ln |F(R e^{it})|` on `[0, 2π]`,
  `RiemannInt pr = 2π (#l · ln R + ln |G(0)|)`. Helpers: `cmod_pos`, `ln_cmod_int` (a genuine
  Riemann witness for `ln |h|`, `h` continuous and non-vanishing), `Ccont_sub`,
  `arc_minus_ne0`, `prodfac_arc_ccont`, `prodfac_arc_ne0`. Rocq route kept: induction on `l`,
  peeling one zero per step (`JensenZeroFactorC`) down to the zero-free base (`ZeroFreeMVP`).

  TRANSCRIPTION. `is_Cderiv` is `HasDerivAt`, `Cmod` is `‖·‖`, `Ccont` is `Continuous`
  (`CIntegral2.Ccont_iff`), `arc` is `CPathIntegral.arc` (`= circleMap 0 R`), `In` is `∈`,
  `INR (length l)` is `(l.length : ℝ)`, `RiemannInt pr` is the interval integral
  (`RiemannInt.RiemannInt_eq`, every witness). Rocq's `ln` is `Real.log` here: every argument
  is a modulus of a non-vanishing number.

  MATHLIB IDENTIFICATIONS / HONEST FORMS (beyond Rocq).
  * `prodfac_eq_prod`: `prodfac l z = (l.map (z − ·)).prod`.
  * `integral_log_norm_multi_zero`: the interval-integral form with only
    `Differentiable ℂ G` and `G ≠ 0` (the hypotheses on `Gp`, `CcontC (Gp/G)` are redundant).
  * `circleAverage_log_norm_multi_zero`: `circleAverage (log ‖F‖) 0 R = #l · log R + log ‖G 0‖`,
    the finite-zero case of mathlib's Jensen formula.
  * `circleAverage_log_norm_multi_zero_jensen`: the header's form
    `= log ‖F 0‖ + Σ_{ρ ∈ l} log (R/‖ρ‖)`, when no `ρ` is `0`.
  * `jensen_multi_zero_exp`: non-vacuity, `G = exp`, `l = [0, 1]`, `R = 2`, genuine witness.

  FINDINGS. True as stated, not vacuous. Redundant hypotheses: holomorphy of `Gp`,
  `CcontC (Gp/G)`. The header's "Hadamard keystone" / `n(r) = O(r)` for ξ is not in this file:
  the theorem is about an abstract entire zero-free `G` and a finite zero list.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JensenZeroFactorC
import TDLean.Spectral.ZeroFreeMVP

namespace TDLean.Spectral.JensenMultiZero

open Complex Real TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.RiemannInt

/-- ORACLE: spectral-theory/JensenMultiZero.v : cmod_pos. -/
theorem cmod_pos (x : ℂ) (Hx : x ≠ 0) : 0 < ‖x‖ := norm_pos_iff.2 Hx

/-- ORACLE: spectral-theory/JensenMultiZero.v : ln_cmod_int.
A Riemann witness for `t ↦ ln |h t|` on `[0, 2π]`, `h` continuous and non-vanishing. -/
noncomputable def ln_cmod_int (h : ℝ → ℂ) (Hc : Continuous h) (Hne : ∀ t, h t ≠ 0) :
    Riemann_integrable (fun t => Real.log ‖h t‖) 0 (2 * π) :=
  RiemannSumGeneral.riemann_integrable_of_continuousOn Real.two_pi_pos.le
    (Hc.norm.log fun t => norm_ne_zero_iff.2 (Hne t)).continuousOn

/-- ORACLE: spectral-theory/JensenMultiZero.v : Ccont_sub. -/
theorem Ccont_sub (f g : ℝ → ℂ) (Hf : Continuous f) (Hg : Continuous g) :
    Continuous fun u => f u - g u := Hf.sub Hg

/-- ORACLE: spectral-theory/JensenMultiZero.v : prodfac. `∏_{ρ ∈ l} (z − ρ)`, by recursion. -/
def prodfac : List ℂ → ℂ → ℂ
  | [], _ => 1
  | rho :: l, z => (z - rho) * prodfac l z

/-- `prodfac l z = (l.map (z − ·)).prod`. -/
theorem prodfac_eq_prod (l : List ℂ) (z : ℂ) : prodfac l z = (l.map fun ρ => z - ρ).prod := by
  induction l with
  | nil => rfl
  | cons ρ l ih => rw [prodfac, ih, List.map_cons, List.prod_cons]

theorem norm_arc (Rr t : ℝ) (HR : 0 < Rr) : ‖arc Rr t‖ = Rr := by
  rw [arc_eq_circleMap, norm_circleMap_zero, abs_of_pos HR]

theorem continuous_arc (Rr : ℝ) : Continuous (arc Rr) := by
  rw [arc_eq_circleMap]; exact continuous_circleMap 0 Rr

/-- ORACLE: spectral-theory/JensenMultiZero.v : arc_minus_ne0. -/
theorem arc_minus_ne0 (Rr : ℝ) (rho : ℂ) (t : ℝ) (HR : 0 < Rr) (Hlt : ‖rho‖ < Rr) :
    arc Rr t - rho ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  have := norm_arc Rr t HR
  rw [h] at this
  linarith

/-- ORACLE: spectral-theory/JensenMultiZero.v : prodfac_arc_ccont. -/
theorem prodfac_arc_ccont (Rr : ℝ) (l : List ℂ) : Continuous fun t => prodfac l (arc Rr t) := by
  induction l with
  | nil => exact continuous_const
  | cons ρ l ih => exact ((continuous_arc Rr).sub continuous_const).mul ih

/-- ORACLE: spectral-theory/JensenMultiZero.v : prodfac_arc_ne0. -/
theorem prodfac_arc_ne0 (Rr : ℝ) (l : List ℂ) (HR : 0 < Rr) (Hin : ∀ rho ∈ l, ‖rho‖ < Rr)
    (t : ℝ) : prodfac l (arc Rr t) ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons ρ l ih =>
    exact mul_ne_zero (arc_minus_ne0 Rr ρ t HR (Hin ρ (by simp)))
      (ih fun r hr => Hin r (by simp [hr]))

/-- **Finite-zero Jensen, interval-integral form**, for `G` entire and nowhere zero:
`∫_0^{2π} log ‖prodfac l (R e^{it}) · G (R e^{it})‖ dt = 2π (#l · log R + log ‖G 0‖)`. -/
theorem integral_log_norm_multi_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hne : ∀ z, G z ≠ 0) {Rr : ℝ} (HR : 0 < Rr) (l : List ℂ) (Hin : ∀ rho ∈ l, ‖rho‖ < Rr) :
    ∫ t in (0 : ℝ)..2 * π, Real.log ‖prodfac l (arc Rr t) * G (arc Rr t)‖
      = 2 * π * ((l.length : ℝ) * Real.log Rr + Real.log ‖G 0‖) := by
  have hGc : Continuous fun t => G (arc Rr t) := hG.continuous.comp (continuous_arc Rr)
  induction l with
  | nil =>
    simp only [prodfac, one_mul, List.length_nil, Nat.cast_zero, zero_mul, zero_add]
    exact ZeroFreeMVP.integral_log_norm_entire hG hne Rr
  | cons ρ l ih =>
    have Hl : ∀ r ∈ l, ‖r‖ < Rr := fun r hr => Hin r (by simp [hr])
    have Hρ : ‖ρ‖ < Rr := Hin ρ (by simp)
    have hrest : ∀ t, prodfac l (arc Rr t) * G (arc Rr t) ≠ 0 := fun t =>
      mul_ne_zero (prodfac_arc_ne0 Rr l HR Hl t) (hne _)
    have hpt : ∀ t, Real.log ‖prodfac (ρ :: l) (arc Rr t) * G (arc Rr t)‖
        = Real.log ‖arc Rr t - ρ‖ + Real.log ‖prodfac l (arc Rr t) * G (arc Rr t)‖ := by
      intro t
      rw [prodfac, mul_assoc, norm_mul, Real.log_mul
        (norm_ne_zero_iff.2 (arc_minus_ne0 Rr ρ t HR Hρ)) (norm_ne_zero_iff.2 (hrest t))]
    have hc1 : Continuous fun t => Real.log ‖arc Rr t - ρ‖ :=
      ((continuous_arc Rr).sub continuous_const).norm.log fun t =>
        norm_ne_zero_iff.2 (arc_minus_ne0 Rr ρ t HR Hρ)
    have hc2 : Continuous fun t => Real.log ‖prodfac l (arc Rr t) * G (arc Rr t)‖ :=
      ((prodfac_arc_ccont Rr l).mul hGc).norm.log fun t => norm_ne_zero_iff.2 (hrest t)
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), ih Hl,
      JensenZeroFactorC.jensen_zero_factor_C_closedBall Rr ρ HR Hρ.le, List.length_cons]
    push_cast
    ring

/-- ORACLE: spectral-theory/JensenMultiZero.v : jensen_multi_zero.
**Jensen's formula for finitely many complex zeros**: for `F z = prodfac l z · G z`, `G` entire
and nowhere zero, all `‖ρ‖ < R`, every witness gives `RiemannInt pr = 2π (#l ln R + ln |G 0|)`.
-/
theorem jensen_multi_zero (G Gp : ℂ → ℂ) (Rr : ℝ)
    (HGhol : ∀ z, HasDerivAt G (Gp z) z)
    (_HGphol : ∀ z, ∃ d, HasDerivAt Gp d z)
    (HGne0 : ∀ z, G z ≠ 0)
    (_HcontG : CcontC fun w => Gp w * (G w)⁻¹)
    (HR : 0 < Rr) (l : List ℂ) (Hin : ∀ rho ∈ l, ‖rho‖ < Rr)
    (pr : Riemann_integrable
      (fun t => Real.log ‖prodfac l (arc Rr t) * G (arc Rr t)‖) 0 (2 * π)) :
    RiemannInt pr = 2 * π * ((l.length : ℝ) * Real.log Rr + Real.log ‖G 0‖) := by
  rw [RiemannInt_eq]
  exact integral_log_norm_multi_zero (fun z => (HGhol z).differentiableAt) HGne0 HR l Hin

/-- **Circle-average form** (finite-zero case of mathlib's Jensen formula):
`circleAverage (log ‖F‖) 0 R = #l · log R + log ‖G 0‖` for `F = prodfac l · G`. -/
theorem circleAverage_log_norm_multi_zero {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hne : ∀ z, G z ≠ 0) {Rr : ℝ} (HR : 0 < Rr) (l : List ℂ) (Hin : ∀ rho ∈ l, ‖rho‖ < Rr) :
    Real.circleAverage (fun z => Real.log ‖prodfac l z * G z‖) 0 Rr
      = (l.length : ℝ) * Real.log Rr + Real.log ‖G 0‖ := by
  have h := integral_log_norm_multi_zero hG hne HR l Hin
  rw [arc_eq_circleMap] at h
  rw [Real.circleAverage_def, smul_eq_mul, h, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- `prodfac l 0 ≠ 0` when no `ρ ∈ l` is `0`. -/
theorem prodfac_zero_ne (l : List ℂ) (h0 : ∀ rho ∈ l, rho ≠ 0) : prodfac l 0 ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons ρ l ih =>
    exact mul_ne_zero (by simpa using h0 ρ (by simp)) (ih fun r hr => h0 r (by simp [hr]))

/-- `log ‖prodfac l 0‖ = Σ_{ρ ∈ l} log ‖ρ‖` when no `ρ` is `0`. -/
theorem log_norm_prodfac_zero (l : List ℂ) (h0 : ∀ rho ∈ l, rho ≠ 0) :
    Real.log ‖prodfac l 0‖ = (l.map fun ρ => Real.log ‖ρ‖).sum := by
  induction l with
  | nil => simp [prodfac]
  | cons ρ l ih =>
    have hρ : ρ ≠ 0 := h0 ρ (by simp)
    have hl : ∀ r ∈ l, r ≠ 0 := fun r hr => h0 r (by simp [hr])
    rw [prodfac, norm_mul, Real.log_mul (by simpa using hρ)
      (norm_ne_zero_iff.2 (prodfac_zero_ne l hl)), ih hl,
      zero_sub, norm_neg, List.map_cons, List.sum_cons]

theorem sum_log_div (Rr : ℝ) (HR : 0 < Rr) (l : List ℂ) (h0 : ∀ rho ∈ l, 0 < ‖rho‖) :
    (l.map fun ρ => Real.log (Rr / ‖ρ‖)).sum
      = (l.length : ℝ) * Real.log Rr - (l.map fun ρ => Real.log ‖ρ‖).sum := by
  induction l with
  | nil => simp
  | cons ρ l ih =>
    rw [List.map_cons, List.sum_cons, ih fun r hr => h0 r (by simp [hr]),
      Real.log_div HR.ne' (h0 ρ (by simp)).ne', List.length_cons, List.map_cons,
      List.sum_cons]
    push_cast; ring

/-- **The header's form**: `circleAverage (log ‖F‖) 0 R = log ‖F 0‖ + Σ_{ρ ∈ l} log (R/‖ρ‖)`
for `F = prodfac l · G`, `G` entire zero-free, `0 < ‖ρ‖ < R` for every `ρ ∈ l`. -/
theorem circleAverage_log_norm_multi_zero_jensen {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hne : ∀ z, G z ≠ 0) {Rr : ℝ} (HR : 0 < Rr) (l : List ℂ)
    (Hin : ∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rr) :
    Real.circleAverage (fun z => Real.log ‖prodfac l z * G z‖) 0 Rr
      = Real.log ‖prodfac l 0 * G 0‖ + (l.map fun ρ => Real.log (Rr / ‖ρ‖)).sum := by
  have h0 : ∀ rho ∈ l, rho ≠ 0 := fun r hr => norm_pos_iff.1 (Hin r hr).1
  rw [circleAverage_log_norm_multi_zero hG hne HR l fun r hr => (Hin r hr).2, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 (prodfac_zero_ne l h0)) (norm_ne_zero_iff.2 (hne 0)),
    log_norm_prodfac_zero l h0, sum_log_div Rr HR l fun r hr => (Hin r hr).1]
  ring

/-- A genuine witness for the integrand of `jensen_multi_zero` (`G` continuous, zero-free). -/
noncomputable def riemann_integrable_multi_zero {G : ℂ → ℂ} (hG : Continuous G)
    (hne : ∀ z, G z ≠ 0) {Rr : ℝ} (HR : 0 < Rr) (l : List ℂ) (Hin : ∀ rho ∈ l, ‖rho‖ < Rr) :
    Riemann_integrable (fun t => Real.log ‖prodfac l (arc Rr t) * G (arc Rr t)‖) 0 (2 * π) :=
  ln_cmod_int _ ((prodfac_arc_ccont Rr l).mul (hG.comp (continuous_arc Rr)))
    fun t => mul_ne_zero (prodfac_arc_ne0 Rr l HR Hin t) (hne _)

theorem zero_one_in_two : ∀ rho ∈ ([0, 1] : List ℂ), ‖rho‖ < 2 := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h <;> simp [h]

/-- Non-vacuity: `G = exp`, zeros `[0, 1]`, `R = 2`, with a genuine witness:
the integral is `2π · 2 log 2`. -/
theorem jensen_multi_zero_exp :
    RiemannInt (riemann_integrable_multi_zero continuous_exp exp_ne_zero
      (by norm_num : (0 : ℝ) < 2) [0, 1] zero_one_in_two)
      = 2 * π * (2 * Real.log 2) := by
  rw [jensen_multi_zero Complex.exp Complex.exp 2 (fun z => hasDerivAt_exp z)
    (fun z => ⟨_, hasDerivAt_exp z⟩) exp_ne_zero
    (CcontC_of_continuous (continuous_exp.mul (continuous_exp.inv₀ exp_ne_zero)))
    (by norm_num) [0, 1] zero_one_in_two]
  simp

end TDLean.Spectral.JensenMultiZero
