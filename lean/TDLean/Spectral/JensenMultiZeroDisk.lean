/-
  TDLean.Spectral.JensenMultiZeroDisk

  ORACLE: spectral-theory/JensenMultiZeroDisk.v

  WHAT IS PROVED. Jensen's formula for finitely many zeros with a cofactor that is holomorphic
  and zero-free only on a disc (`jensen_multi_zero_D`): for `G` holomorphic and zero-free on
  `|z| < R₂`, `0 < R < R₂`, and a list `l` of points with `‖ρ‖ < R`, every Riemann witness
  `pr` of `t ↦ ln |prodfac l (R e^{it}) · G (R e^{it})|` on `[0, 2π]` has
  `RiemannInt pr = 2π (#l · ln R + ln |G 0|)`. Helpers: holomorphy on a set `D` makes `F ∘ g`
  continuous along every continuous path in `D` (`holo_ccont_path_dom`), in particular along
  the circle `|z| = R < R₂` (`holo_arc_ccont_disk`). All 3 Rocq results are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `is_Cderiv` is `HasDerivAt`, `Cmod` the norm, `Ccont` is
  `Continuous` (`CIntegral2.Ccont_iff`), `arc` is `CPathIntegral.arc` (`= circleMap 0 R`),
  `prodfac` is `JensenMultiZero.prodfac`, `RiemannInt pr` is the interval integral
  (`RiemannInt.RiemannInt_eq`, every witness); Rocq's `ln` is `Real.log` (all arguments are
  moduli of non-vanishing numbers).

  MATHLIB IDENTIFICATIONS. `integral_log_norm_multi_zero_disk` is the interval-integral form
  with only `DifferentiableOn ℂ G (ball 0 R₂)` and `G ≠ 0` there;
  `circleAverage_log_norm_multi_zero_disk` is the circle-average form
  `circleAverage (log ‖prodfac l · G‖) 0 R = #l · log R + log ‖G 0‖`, the finite-zero case of
  mathlib's Jensen formula (`Mathlib.Analysis.Complex.JensenFormula`).

  FINDINGS. True as stated, not vacuous (`jensen_multi_zero_D_one_sub`). The hypothesis that
  `Gp` is holomorphic is redundant, as is the named derivative `Gp` itself. The header's
  "Hadamard keystone" and `n(r) = O(r)` for `ξ` are not in this file: the theorem is about an
  abstract disc-holomorphic zero-free `G` and a finite list of points; nothing about `ζ` or
  `ξ` appears. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JensenMultiZero
import TDLean.Spectral.ZeroFreeMVPDisk

namespace TDLean.Spectral.JensenMultiZeroDisk

open Complex Real Metric Set TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.RiemannInt TDLean.Spectral.JensenMultiZero

/-- ORACLE: spectral-theory/JensenMultiZeroDisk.v : holo_ccont_path_dom.
Holomorphy on `D` makes `F ∘ g` continuous along every continuous path `g` inside `D`. -/
theorem holo_ccont_path_dom (F : ℂ → ℂ) (D : ℂ → Prop) (g : ℝ → ℂ)
    (Hhol : ∀ z, D z → ∃ d, HasDerivAt F d z) (HD : ∀ u, D (g u)) (Hg : Continuous g) :
    Continuous fun u => F (g u) := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨d, hd⟩ := Hhol (g u) (HD u)
  exact hd.continuousAt.comp Hg.continuousAt

/-- ORACLE: spectral-theory/JensenMultiZeroDisk.v : holo_arc_ccont_disk. -/
theorem holo_arc_ccont_disk (G : ℂ → ℂ) (R2 Rr : ℝ) (HR : 0 < Rr) (HRR2 : Rr < R2)
    (Hhol : ∀ z, ‖z‖ < R2 → ∃ d, HasDerivAt G d z) : Continuous fun t => G (arc Rr t) :=
  holo_ccont_path_dom G (fun z => ‖z‖ < R2) (arc Rr) Hhol
    (fun u => by change ‖arc Rr u‖ < R2; rw [norm_arc Rr u HR]; exact HRR2) (continuous_arc Rr)

/-- **Finite-zero Jensen on a disc, interval-integral form**: for `G` holomorphic and
zero-free on `ball 0 R₂`, `0 < R < R₂`, all `‖ρ‖ < R`:
`∫₀^{2π} log ‖prodfac l (R e^{it}) · G (R e^{it})‖ dt = 2π (#l · log R + log ‖G 0‖)`. -/
theorem integral_log_norm_multi_zero_disk {G : ℂ → ℂ} {R2 Rr : ℝ}
    (hG : DifferentiableOn ℂ G (ball 0 R2)) (hne : ∀ z ∈ ball (0 : ℂ) R2, G z ≠ 0)
    (HR : 0 < Rr) (HRR2 : Rr < R2) (l : List ℂ) (Hin : ∀ rho ∈ l, ‖rho‖ < Rr) :
    ∫ t in (0 : ℝ)..2 * π, Real.log ‖prodfac l (arc Rr t) * G (arc Rr t)‖
      = 2 * π * ((l.length : ℝ) * Real.log Rr + Real.log ‖G 0‖) := by
  have harc : ∀ t, arc Rr t ∈ ball (0 : ℂ) R2 := fun t => by
    rw [mem_ball_zero_iff, norm_arc Rr t HR]; exact HRR2
  have hGc : Continuous fun t => G (arc Rr t) :=
    holo_ccont_path_dom G (· ∈ ball (0 : ℂ) R2) (arc Rr)
      (fun z hz => ⟨_, ((hG z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt⟩)
      harc (continuous_arc Rr)
  induction l with
  | nil =>
    simp only [prodfac, one_mul, List.length_nil, Nat.cast_zero, zero_mul, zero_add]
    exact ZeroFreeMVPDisk.integral_log_norm_disk hG hne (by rwa [abs_of_pos HR])
  | cons ρ l ih =>
    have Hl : ∀ r ∈ l, ‖r‖ < Rr := fun r hr => Hin r (by simp [hr])
    have Hρ : ‖ρ‖ < Rr := Hin ρ (by simp)
    have hrest : ∀ t, prodfac l (arc Rr t) * G (arc Rr t) ≠ 0 := fun t =>
      mul_ne_zero (prodfac_arc_ne0 Rr l HR Hl t) (hne _ (harc t))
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

/-- ORACLE: spectral-theory/JensenMultiZeroDisk.v : jensen_multi_zero_D.
**Jensen's formula for finitely many zeros, disc cofactor**: `G` holomorphic and zero-free on
`|z| < R₂`, `0 < R < R₂`, all `‖ρ‖ < R`; every witness `pr` gives
`RiemannInt pr = 2π (#l ln R + ln |G 0|)`. (`HGphol` is unused.) -/
theorem jensen_multi_zero_D (G Gp : ℂ → ℂ) (R2 Rr : ℝ) (HR : 0 < Rr) (HRR2 : Rr < R2)
    (HGhol : ∀ z, ‖z‖ < R2 → HasDerivAt G (Gp z) z)
    (_HGphol : ∀ z, ‖z‖ < R2 → ∃ d, HasDerivAt Gp d z)
    (HGne0 : ∀ z, ‖z‖ < R2 → G z ≠ 0) (l : List ℂ) (Hin : ∀ rho ∈ l, ‖rho‖ < Rr)
    (pr : Riemann_integrable
      (fun t => Real.log ‖prodfac l (arc Rr t) * G (arc Rr t)‖) 0 (2 * π)) :
    RiemannInt pr = 2 * π * ((l.length : ℝ) * Real.log Rr + Real.log ‖G 0‖) := by
  rw [RiemannInt_eq]
  refine integral_log_norm_multi_zero_disk (R2 := R2) (fun z hz => ?_) (fun z hz => ?_) HR
    HRR2 l Hin
  · rw [mem_ball_zero_iff] at hz
    exact (HGhol z hz).differentiableAt.differentiableWithinAt
  · rw [mem_ball_zero_iff] at hz
    exact HGne0 z hz

/-- **Circle-average form** (finite-zero case of mathlib's Jensen formula, disc cofactor):
`circleAverage (log ‖prodfac l · G‖) 0 R = #l · log R + log ‖G 0‖`. -/
theorem circleAverage_log_norm_multi_zero_disk {G : ℂ → ℂ} {R2 Rr : ℝ}
    (hG : DifferentiableOn ℂ G (ball 0 R2)) (hne : ∀ z ∈ ball (0 : ℂ) R2, G z ≠ 0)
    (HR : 0 < Rr) (HRR2 : Rr < R2) (l : List ℂ) (Hin : ∀ rho ∈ l, ‖rho‖ < Rr) :
    Real.circleAverage (fun z => Real.log ‖prodfac l z * G z‖) 0 Rr
      = (l.length : ℝ) * Real.log Rr + Real.log ‖G 0‖ := by
  have h := integral_log_norm_multi_zero_disk hG hne HR HRR2 l Hin
  rw [arc_eq_circleMap] at h
  rw [Real.circleAverage_def, smul_eq_mul, h, ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- A genuine witness: `G z = 1 − z` (zero-free on `|z| < 1`, not entire-and-zero-free),
zeros `[0]`, `R = 1/2`. -/
noncomputable def witness_one_sub :
    Riemann_integrable
      (fun t => Real.log ‖prodfac [0] (arc (1 / 2) t) * (1 - arc (1 / 2) t)‖) 0 (2 * π) :=
  ln_cmod_int _ ((prodfac_arc_ccont _ [0]).mul (continuous_const.sub (continuous_arc _)))
    fun t => mul_ne_zero (prodfac_arc_ne0 _ [0] (by norm_num) (by simp) t) (by
      rw [sub_ne_zero]
      intro h
      have := norm_arc (1 / 2) t (by norm_num)
      rw [← h] at this
      norm_num at this)

/-- Non-vacuity: `jensen_multi_zero_D` for `G z = 1 − z` on `|z| < 1`, zeros `[0]`,
`R = 1/2`: the integral is `2π · log (1/2)`. -/
theorem jensen_multi_zero_D_one_sub :
    RiemannInt witness_one_sub = 2 * π * Real.log (1 / 2) := by
  rw [jensen_multi_zero_D (fun z => 1 - z) (fun _ => -1) 1 (1 / 2) (by norm_num) (by norm_num)
    (fun z _ => by simpa using (hasDerivAt_id z).const_sub 1)
    (fun _ _ => ⟨0, hasDerivAt_const _ _⟩)
    (fun z hz => by rw [sub_ne_zero]; rintro rfl; simp at hz) [0] (by simp)]
  simp

end TDLean.Spectral.JensenMultiZeroDisk
