/-
  TDLean.Spectral.CAnalyticTowerF

  ORACLE: spectral-theory/CAnalyticTowerF.v

  What the Rocq file proves. For Rocq's derivative tower `fₖ = k!/(2πi) · Ψₖ₊₁`
  (`CAnalyticTower.fseq`, `Ψₘ(w) = ∫₀^{2π} g(z)/(z − w)ᵐ z' du`, origin-clamped):
  * `fseq0_eq`: if `F` is continuous and differentiable on `|z| < R + 1`, then `f₀ = F` on
    `|w| < R/2` (Cauchy's formula, `cauchy_interior_dom`);
  * `fseq_cont`: each `fₖ` is ε-δ continuous at every point (from `PhiN_ptcont_uncond`), with
    the helper `scal_eps` (`0 ≤ B`, `X < ε/(B+1)` ⟹ `B X < ε`);
  * `fseq_bd`: each `fₖ` is bounded on every circle `|z| = r` with `0 ≤ r < R/2` (ML bound);
  * `Cpow1`: `x¹ = x`.

  Mathlib identifications. `fₖ = g⁽ᵏ⁾ = iteratedDeriv k g` on `|w| < R/2` for `g` continuous
  and holomorphic on the disc (`CAnalyticTower.fseq_eq_iteratedDeriv`), so `fseq0_eq` is
  `iteratedDeriv_zero`; `fseq_cont` is `Continuous (fseq g R k)` (`continuous_fseq`).

  Findings. All true as stated. The header's "holomorphic ⇒ analytic step" is not proved
  here: the file proves level-0 Cauchy, continuity and circle bounds of the tower.
  Redundant hypotheses: in `fseq0_eq`, `HFc` follows from `HFptc`, and the larger disc
  `R + 1` is not needed (`fseq0_eq_of_differentiableOn`: continuity plus holomorphy on
  `|z| < R`). In `fseq_cont` the bound `Mg` is not needed (`continuous_fseq`). `fseq_bd` is a
  property of any continuous function: it holds for every radius `r` with no bound on `g`
  (`fseq_bd'`), via compactness of the closed disc.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CAnalyticTower
import TDLean.Spectral.CFEChainCont
import TDLean.Spectral.CRemovableExtDom

namespace TDLean.Spectral.CAnalyticTowerF

open Complex Metric TDLean.Spectral.CSegInt TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CCauchyAnalytic TDLean.Spectral.CAnalyticTower

/-- ORACLE: spectral-theory/CAnalyticTowerF.v : Cpow1. -/
theorem Cpow1 (x : ℂ) : x ^ 1 = x := pow_one x

/-- `f₀ = F` on `|w| < R/2` for `F` continuous and holomorphic on `|z| < R`. -/
theorem fseq0_eq_of_differentiableOn {F : ℂ → ℂ} {Rr : ℝ} (HFc : Continuous F)
    (HFd : DifferentiableOn ℂ F (ball 0 Rr)) {w : ℂ} (Hw : ‖w‖ < Rr / 2) :
    fseq F Rr 0 w = F w := by
  rw [fseq_eq_iteratedDeriv HFc HFd 0 Hw, iteratedDeriv_zero]

/-- ORACLE: spectral-theory/CAnalyticTowerF.v : fseq0_eq.
`f₀ = F` on `|w| < R/2` (Rocq's `fseq F R HR HFc 0`). -/
theorem fseq0_eq (F : ℂ → ℂ) (Rr : ℝ) (_HR : 0 < Rr) (_HFc : CcontC F)
    (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFhol : ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt F d z) :
    ∀ w, ‖w‖ < Rr / 2 → fseq F Rr 0 w = F w := by
  intro w Hw
  have hc : Continuous F :=
    continuous_iff_continuousAt.2 fun z => (CPtcontPath.ptcont_hyp_iff F z).1 (HFptc z)
  refine fseq0_eq_of_differentiableOn hc (fun z hz => ?_) Hw
  have hz' : ‖z‖ < Rr + 1 := by rw [mem_ball_zero_iff] at hz; linarith
  obtain ⟨d, hd⟩ := HFhol z hz'
  exact hd.differentiableAt.differentiableWithinAt

/-- ORACLE: spectral-theory/CAnalyticTowerF.v : scal_eps. -/
theorem scal_eps (B X eps : ℝ) (HB : 0 ≤ B) (HX : 0 ≤ X) (_He : 0 < eps)
    (HX' : X < eps / (B + 1)) : B * X < eps := by
  have hB1 : 0 < B + 1 := by linarith
  rw [lt_div_iff₀ hB1] at HX'
  nlinarith

/-- Each level `fₖ` of the tower is continuous (no bound on `g` needed). -/
theorem continuous_fseq {g : ℂ → ℂ} {Rr : ℝ} (HR : 0 < Rr) (Hg : CcontC g) (k : ℕ) :
    Continuous (fseq g Rr k) := by
  have h := CFEChainCont.continuous_PhiN g Rr 0 (k + 1) HR (by simpa using HR) Hg
  exact continuous_const.mul (continuous_const.mul h)

/-- ORACLE: spectral-theory/CAnalyticTowerF.v : fseq_cont.
Each `fₖ` is ε-δ continuous at every point. -/
theorem fseq_cont (g : ℂ → ℂ) (Rr : ℝ) (HR : 0 < Rr) (Hg : CcontC g) (Mg : ℝ)
    (_Hgb : ∀ u, ‖g (arc Rr u)‖ ≤ Mg) :
    ∀ k w2 eps, 0 < eps → ∃ del, 0 < del ∧ ∀ w, ‖w - w2‖ < del →
      ‖fseq g Rr k w - fseq g Rr k w2‖ < eps := by
  intro k w2 eps heps
  obtain ⟨del, hdel, h⟩ := Metric.continuous_iff.1 (continuous_fseq HR Hg k) w2 eps heps
  exact ⟨del, hdel, fun w hw => by
    simpa [dist_eq_norm] using h w (by simpa [dist_eq_norm] using hw)⟩

/-- Honest form of `fseq_bd`: `fₖ` is bounded on every circle `|z| = r`, any `r`. -/
theorem fseq_bd' {g : ℂ → ℂ} {Rr : ℝ} (HR : 0 < Rr) (Hg : CcontC g) (Re : ℝ) (k : ℕ) :
    ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq g Rr k (arc Re u)‖ ≤ Mf := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) |Re|).exists_bound_of_continuousOn
    (continuous_fseq HR Hg k).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun u => (hC _ ?_).trans (le_max_left _ _)⟩
  rw [mem_closedBall, dist_zero_right, arc_eq_circleMap, norm_circleMap_zero]

/-- ORACLE: spectral-theory/CAnalyticTowerF.v : fseq_bd.
`fₖ` is bounded on the circle `|z| = r`, `0 ≤ r < R/2`. -/
theorem fseq_bd (g : ℂ → ℂ) (Rr Re : ℝ) (HR : 0 < Rr) (Hg : CcontC g) (Mg : ℝ)
    (_HMg : 0 ≤ Mg) (_Hgb : ∀ u, ‖g (arc Rr u)‖ ≤ Mg) (_HRe0 : 0 ≤ Re) (_HRe : Re < Rr / 2) :
    ∀ k, ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖fseq g Rr k (arc Re u)‖ ≤ Mf :=
  fun k => fseq_bd' HR Hg Re k

end TDLean.Spectral.CAnalyticTowerF
