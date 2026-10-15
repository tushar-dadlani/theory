/-
  TDLean.Spectral.ReTCTailBound

  ORACLE: spectral-theory/ReTCTailBound.v

  WHAT THE ROCQ FILE PROVES. With `TC` the θ-tail integral `∫₁^∞ ψ(u) u^{z/2−1} du`
  (`ThetaTailEntire.TC`), `crit t = ½ + it` and `Cc = 1/(1 − e^{−π})`:
    `|Re TC(crit t) − ∫₁^X Re wkerC(crit t) u du| ≤ Cc · e^{−πX}/π`   for `X ≥ 1`
  (`ReTC_tail_bound`), via `|Re wkerC| ≤ ‖wkerC‖ = u^{−3/4} ψ(u) ≤ ψ(u) ≤ Cc e^{−πu}`
  (`ThetaTailBounds.Psi_upper1`) and `MellinTailBound.improper_tail_le` against
  `Cc · e^{−πu}` (`ExpTailIntegral.edk_improper`). The one Rocq theorem and the definition
  `Cc` are ported.

  TRANSCRIPTION. `pint1 f Hf X` is `∫ u in 1..X, f u` (DICTIONARY); `Re` is `.re`; `PI` is `π`.

  BEYOND ROCQ.
  * `TC_tail_bound`: the complex bound `‖TC z − ∫₁^X wkerC z‖ ≤ Cc e^{−πX}/π` for every `z`
    with `Re z ≤ 2` (not only the real part, not only the critical line).
  * `xir_eq_ReTC`: Riemann's `Ξ(t) = ξ(½ + it)` (`CoherenceSingularity.xir`) is
    `½ − (t² + ¼) · Re TC(crit t)`, via `TDLean.FE.xi_critical_formula` (`= TDLean.FE.Zline`).
  * `xir_approx`: hence `Ξ(t)` is within `(t² + ¼) Cc e^{−πX}/π` of the finite integral
    expression `½ − (t² + ¼) ∫₁^X Re wkerC(crit t)`.
  * `Cc_lt`: `Cc < 20/19` (the header's `≈ 1.0451`).

  FINDINGS. True as stated, nothing vacuous. The header's numerical remarks (`≈ 1.2e-6` at
  `X = 4`, "margins of the sign change") are not formalised by the Rocq file or here.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ThetaTailEntire
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.MellinTail
import TDLean.Spectral.MellinElem
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.ThetaTailBounds
import TDLean.Spectral.ExpTailIntegral
import TDLean.Spectral.MellinTailBound
import TDLean.Spectral.CImproperIntegral
import TDLean.Spectral.ImproperCv1
import TDLean.FE.CriticalFormula

namespace TDLean.Spectral.ReTCTailBound

open Real Filter Topology MeasureTheory Set
open TDLean.Spectral.ThetaTailEntire (TC wkerC TC_spec Cmod_wkerC cont_wkerC cont_wkerC_re
  integrableOn_wkerC)
open TDLean.Spectral.CoherenceSingularity (crit xir)
open TDLean.Spectral.MellinElem (clamp_id)
open TDLean.Spectral.MellinTail (wker)
open TDLean.Spectral.RiemannPsi (Psi Psi_nonneg)
open TDLean.Spectral.ExpTailIntegral (edk edk_int edk_improper edk_pint edk_pos)

/-- ORACLE (definition): spectral-theory/ReTCTailBound.v : Cc. `1/(1 − e^{−π})`. -/
noncomputable def Cc : ℝ := (1 - Real.exp (-π))⁻¹

theorem Cc_pos : 0 < Cc := by
  have := ThetaTailBounds.exp_neg_pi_lt_one
  unfold Cc; exact inv_pos.2 (by linarith)

/-- `Cc < 20/19`. -/
theorem Cc_lt : Cc < 20 / 19 := by
  have h := ThetaTailBounds.one_div_one_sub_exp_neg_pi_lt
  rwa [one_div] at h

/-- The pointwise domination: for `Re z ≤ 2` and `u ≥ 1`, `‖wkerC z u‖ ≤ Cc e^{−πu}`. -/
theorem norm_wkerC_le (z : ℂ) (hz : z.re ≤ 2) (u : ℝ) (hu : 1 ≤ u) :
    ‖wkerC z u‖ ≤ Cc * edk u := by
  rw [Cmod_wkerC, wker, clamp_id u hu]
  have h1 : u ^ (z.re / 2 - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith)
  calc u ^ (z.re / 2 - 1) * Psi u ≤ 1 * Psi u :=
        mul_le_mul_of_nonneg_right h1 (Psi_nonneg _)
    _ = Psi u := one_mul _
    _ ≤ Real.exp (-(π * u)) / (1 - Real.exp (-π)) := ThetaTailBounds.Psi_upper1 u hu
    _ = Cc * edk u := by rw [Cc, edk, div_eq_inv_mul]

/-- The dominating tail: `∫₁^∞ Cc e^{−πu} − ∫₁^X Cc e^{−πu} = Cc e^{−πX}/π`. -/
theorem dom_tail (X : ℝ) (hX : 1 ≤ X) :
    Cc * (Real.exp (-π) / π) - ∫ u in (1 : ℝ)..X, Cc * edk u =
      Cc * Real.exp (-(π * X)) / π := by
  rw [intervalIntegral.integral_const_mul]
  have h := edk_pint X hX
  rw [ImproperCv1.pint1] at h
  rw [h, mul_one]
  have := Real.pi_pos
  field_simp
  ring

theorem dom_tendsto :
    Tendsto (fun A => ∫ u in (1 : ℝ)..A, Cc * edk u) atTop (𝓝 (Cc * (Real.exp (-π) / π))) :=
  CImproperIntegral.improper_scal edk Cc ((ImproperCv1.ImproperCv1_iff _ _).1 edk_improper)

/-- ORACLE: spectral-theory/ReTCTailBound.v : ReTC_tail_bound.
`|Re TC(½ + it) − ∫₁^X Re wkerC(½ + it)| ≤ Cc e^{−πX}/π` for `X ≥ 1`. -/
theorem ReTC_tail_bound (t X : ℝ) (HX : 1 ≤ X) :
    |(TC (crit t)).re - ∫ u in (1 : ℝ)..X, (wkerC (crit t) u).re| ≤
      Cc * Real.exp (-(π * X)) / π := by
  have HI := (ImproperCv1.ImproperCv1_iff _ _).1 (TC_spec (crit t)).1
  have Hdom : ∀ u, 1 ≤ u → |(wkerC (crit t) u).re| ≤ Cc * edk u := fun u hu =>
    (Complex.abs_re_le_norm _).trans
      (norm_wkerC_le _ (by simp [crit]; norm_num) u hu)
  have h := MellinTailBound.improper_tail_le _ (fun u => Cc * edk u)
    (fun a b => (cont_wkerC_re (crit t)).intervalIntegrable a b)
    (fun a b => (edk_int a b).const_mul Cc) _ _ X HI dom_tendsto Hdom HX
  rwa [dom_tail X HX] at h

/-- The complex improper-tail estimate: `‖I − ∫₁^X f‖ ≤ J − ∫₁^X g` under `‖f‖ ≤ g`. -/
theorem improper_tail_le_norm (f : ℝ → ℂ) (g : ℝ → ℝ)
    (hf : ∀ a b, IntervalIntegrable f volume a b) (hg : ∀ a b, IntervalIntegrable g volume a b)
    (I : ℂ) (J X : ℝ)
    (HF : Tendsto (fun A => ∫ x in (1 : ℝ)..A, f x) atTop (𝓝 I))
    (HG : Tendsto (fun A => ∫ x in (1 : ℝ)..A, g x) atTop (𝓝 J))
    (Hdom : ∀ u, 1 ≤ u → ‖f u‖ ≤ g u) (HX : 1 ≤ X) :
    ‖I - ∫ x in (1 : ℝ)..X, f x‖ ≤ J - ∫ x in (1 : ℝ)..X, g x := by
  have hl : Tendsto (fun A => ‖(∫ x in (1 : ℝ)..A, f x) - ∫ x in (1 : ℝ)..X, f x‖) atTop
      (𝓝 ‖I - ∫ x in (1 : ℝ)..X, f x‖) := (HF.sub_const _).norm
  have hr : Tendsto (fun A => (∫ x in (1 : ℝ)..A, g x) - ∫ x in (1 : ℝ)..X, g x) atTop
      (𝓝 (J - ∫ x in (1 : ℝ)..X, g x)) := HG.sub_const _
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [eventually_ge_atTop X] with A hA
  rw [intervalIntegral.integral_interval_sub_left (hf 1 A) (hf 1 X),
    intervalIntegral.integral_interval_sub_left (hg 1 A) (hg 1 X)]
  refine (intervalIntegral.norm_integral_le_integral_norm hA).trans ?_
  exact intervalIntegral.integral_mono_on hA (hf X A).norm (hg X A)
    fun u hu => Hdom u (HX.trans hu.1)

/-- **Beyond Rocq.** The complex tail bound: for `Re z ≤ 2` and `X ≥ 1`,
`‖TC z − ∫₁^X wkerC z‖ ≤ Cc e^{−πX}/π`. -/
theorem TC_tail_bound (z : ℂ) (hz : z.re ≤ 2) (X : ℝ) (HX : 1 ≤ X) :
    ‖TC z - ∫ u in (1 : ℝ)..X, wkerC z u‖ ≤ Cc * Real.exp (-(π * X)) / π := by
  have h := improper_tail_le_norm (wkerC z) (fun u => Cc * edk u)
    (fun a b => (cont_wkerC z).intervalIntegrable a b)
    (fun a b => (edk_int a b).const_mul Cc) (TC z) _ X
    (CImproperIntegral.CImp_of_integrableOn (integrableOn_wkerC z)) dom_tendsto
    (norm_wkerC_le z hz) HX
  rwa [dom_tail X HX] at h

/-- `crit t / 2 − 1 = −3/4 + (t/2) i`. -/
theorem crit_half_sub_one (t : ℝ) :
    crit t / 2 - 1 = -3 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [crit]; norm_num

/-- **Beyond Rocq.** Riemann's `Ξ(t) = ξ(½ + it)` in terms of `Re TC` on the critical line:
`Ξ(t) = ½ − (t² + ¼) · Re TC(½ + it)`. -/
theorem xir_eq_ReTC (t : ℝ) : xir t = 1 / 2 - (t ^ 2 + 1 / 4) * (TC (crit t)).re := by
  have h1 := CoherenceSingularity.xir_eq_xi t
  rw [TDLean.FE.xi_critical_formula] at h1
  have h2 : xir t = TDLean.FE.Zline t := (Complex.ofReal_injective h1).symm
  rw [h2, TDLean.FE.Zline, ThetaTailEntire.TC_eq_mellinTail, crit_half_sub_one]

/-- **Beyond Rocq.** `Ξ(t)` is computable from a finite integral to within
`(t² + ¼) Cc e^{−πX}/π`. -/
theorem xir_approx (t X : ℝ) (HX : 1 ≤ X) :
    |xir t - (1 / 2 - (t ^ 2 + 1 / 4) * ∫ u in (1 : ℝ)..X, (wkerC (crit t) u).re)| ≤
      (t ^ 2 + 1 / 4) * (Cc * Real.exp (-(π * X)) / π) := by
  rw [xir_eq_ReTC]
  have hp : 0 ≤ t ^ 2 + 1 / 4 := by positivity
  rw [show 1 / 2 - (t ^ 2 + 1 / 4) * (TC (crit t)).re -
      (1 / 2 - (t ^ 2 + 1 / 4) * ∫ u in (1 : ℝ)..X, (wkerC (crit t) u).re) =
      -((t ^ 2 + 1 / 4) * ((TC (crit t)).re - ∫ u in (1 : ℝ)..X, (wkerC (crit t) u).re))
      by ring, abs_neg, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (ReTC_tail_bound t X HX) hp

end TDLean.Spectral.ReTCTailBound
