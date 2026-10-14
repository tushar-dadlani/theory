/-
  TDLean.Spectral.CFEChainCont

  ORACLE: spectral-theory/CFEChainCont.v

  WHAT IS PROVED. Despite the name ("FE chain brick 2"), nothing here concerns a functional
  equation: the file is about the Cauchy-power integral `Φ(p) = ∫₀^{2π} Kwn g R (m+1) p`,
  i.e. `∮_{|z|=R} g(z)/(z − p)^{m+1} dz`.
  * `pole_lipschitz`: for poles `‖p₁‖, ‖p₂‖ ≤ ρ < R` and `‖g‖ ≤ M_g` on the circle,
    `‖Φ(p₁) − Φ(p₂)‖ ≤ 2·(M_g·L·R)·2π·‖p₁ − p₂‖` with
    `L = (m+1)(R+ρ)^m/((R−ρ)^{m+1}(R−ρ)^{m+1})` (from `CCauchyCont.Cinv_pow_diff_bound` and the
    ML bound), with the helpers `kdiff`, `rmul3`, `arc_p_lb`, `arc_p_ub`;
  * `PhiN_ptcont`: the clamped integral `PhiN g R w₀ (m+1)` (`CCauchyAnalytic.PhiN`) is ε-δ
    continuous at every point, given that the clamp is; `PhiN_ptcont_uncond` discharges that
    hypothesis with `CClampCont.clampw_ptcont`.
  All 7 Rocq results are ported.

  TRANSCRIPTION. `Cintf f H 0 (2π)` is `∫ u in 0..2π, f u` (`CIntegral2.Cintf_eq`); Rocq's
  continuity witnesses `H1 H2 : Ccont (Kwn …)` are not arguments in Lean (they follow from
  `CcontC g` and the pole being inside, `CCauchyAnalytic.Kwn_cont`); `INR (S m)` is
  `((m + 1 : ℕ) : ℝ)`; `PhiN`'s proof arguments `HR Hw0 Hg` are dropped (Lean's `PhiN` is total).

  MATHLIB IDENTIFICATIONS. `Φ(p)` is the mathlib circle integral
  `∮ z in C(0, R), g z * ((z − p)^{m+1})⁻¹` (`CCauchyAnalytic.Kwn_integral_eq`), and
  `pole_lipschitzOnWith` is the bundled `LipschitzOnWith` on `closedBall 0 ρ` (sharp constant
  `M_g·L·R·2π`); `PhiN_ptcont_uncond` is `Metric.continuous_iff` for `Continuous PhiN`
  (`continuous_PhiN`).

  FINDINGS. All true as stated.
  * The factor `2` in `pole_lipschitz` is the `Cintf_ML` artifact (`DICTIONARY.md`):
    `pole_lipschitz_sharp` has constant `M_g·L·R·2π`.
  * The section hypotheses `0 ≤ M_g` (implied by `‖g(arc u)‖ ≤ M_g`) and `0 ≤ ρ` are not used
    by the sharp bound. In `PhiN_ptcont`/`PhiN_ptcont_uncond` the bound `M_g` always exists
    (`CCauchyAnalytic.bound_exists`), so `continuous_PhiN` drops it, and holds for every
    exponent `n` (including `n = 0`).
  * In Lean the clamp is unnecessary (`CCauchyAnalytic.cauchy_integral_holo_noclamp`); `PhiN`
    is kept only to state the Rocq results.
  Rocq "standard classical-Reals"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CClampCont
import TDLean.Spectral.CCauchyCont
import TDLean.Spectral.CLeibniz
import TDLean.Spectral.RootsOfUnity

namespace TDLean.Spectral.CFEChainCont

open Complex Metric TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.CWindingOffCenter TDLean.Spectral.CCauchyAnalytic TDLean.Spectral.CCauchyCont
  TDLean.Spectral.CClampCont

/-- ORACLE: spectral-theory/CFEChainCont.v : kdiff. -/
theorem kdiff (gg A B ap : ℂ) : gg * A * ap - gg * B * ap = gg * (A - B) * ap := by ring

/-- ORACLE: spectral-theory/CFEChainCont.v : rmul3. -/
theorem rmul3 (x y w z : ℝ) : x * (y * w) * z = x * y * z * w := by ring

/-- The Lipschitz constant of `p ↦ (z − p)^{−(m+1)}` on the annulus. -/
noncomputable def Lc (Rr rho : ℝ) (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * (Rr + rho) ^ m / ((Rr - rho) ^ (m + 1) * (Rr - rho) ^ (m + 1))

section PoleLip

variable {g : ℂ → ℂ} {Rr rho : ℝ}

/-- ORACLE: spectral-theory/CFEChainCont.v : arc_p_lb. -/
theorem arc_p_lb (HR : 0 < Rr) (p : ℂ) (u : ℝ) (hp : ‖p‖ ≤ rho) :
    Rr - rho ≤ ‖arc Rr u - p‖ := by
  have := norm_sub_norm_le (arc Rr u) p
  rw [norm_arc HR] at this; linarith

/-- ORACLE: spectral-theory/CFEChainCont.v : arc_p_ub. -/
theorem arc_p_ub (HR : 0 < Rr) (p : ℂ) (u : ℝ) (hp : ‖p‖ ≤ rho) :
    ‖arc Rr u - p‖ ≤ Rr + rho := by
  have := norm_sub_le (arc Rr u) p
  rw [norm_arc HR] at this; linarith

theorem arc_p_ne (HR : 0 < Rr) (HrhoR : rho < Rr) (p : ℂ) (hp : ‖p‖ ≤ rho) (u : ℝ) :
    arc Rr u - p ≠ 0 := fun h => by
  have := arc_p_lb HR p u hp; rw [h, norm_zero] at this; linarith

theorem Lc_nonneg (Hrho : 0 ≤ rho) (HrhoR : rho < Rr) (m : ℕ) : 0 ≤ Lc Rr rho m := by
  have : 0 < Rr - rho := by linarith
  have : 0 ≤ Rr + rho := by linarith
  unfold Lc; positivity

/-- The sharp form of `pole_lipschitz` (constant `M_g·L·R·2π`, no factor 2). -/
theorem pole_lipschitz_sharp (HR : 0 < Rr) (_Hrho : 0 ≤ rho) (HrhoR : rho < Rr)
    (Hg : CcontC g) (Mg : ℝ) (Hgb : ∀ u, ‖g (arc Rr u)‖ ≤ Mg) (m : ℕ) (p1 p2 : ℂ)
    (hp1 : ‖p1‖ ≤ rho) (hp2 : ‖p2‖ ≤ rho) :
    ‖(∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr (m + 1) p1 u) -
        ∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr (m + 1) p2 u‖
      ≤ Mg * Lc Rr rho m * Rr * (2 * Real.pi) * ‖p1 - p2‖ := by
  have hc1 := Kwn_cont (n := m + 1) Hg p1 (arc_p_ne HR HrhoR p1 hp1)
  have hc2 := Kwn_cont (n := m + 1) Hg p2 (arc_p_ne HR HrhoR p2 hp2)
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hbd := CIntegral2.Cintf_ML_sharp (fun u => Kwn g Rr (m + 1) p1 u - Kwn g Rr (m + 1) p2 u)
    0 (2 * Real.pi) (Mg * Lc Rr rho m * Rr * ‖p1 - p2‖) hpi fun u _ _ => by
      simp only [Kwn]
      rw [kdiff, norm_mul, norm_mul, norm_arc' HR]
      have hab : ‖(arc Rr u - p1) - (arc Rr u - p2)‖ = ‖p1 - p2‖ := by
        rw [show (arc Rr u - p1) - (arc Rr u - p2) = -(p1 - p2) by ring, norm_neg]
      have hL := Cinv_pow_diff_bound (arc Rr u - p1) (arc Rr u - p2) (Rr - rho) (Rr + rho) m
        (by linarith) (arc_p_lb HR p1 u hp1) (arc_p_lb HR p2 u hp2) (arc_p_ub HR p1 u hp1)
        (arc_p_ub HR p2 u hp2)
      rw [hab] at hL
      have hMg : 0 ≤ Mg := (norm_nonneg _).trans (Hgb u)
      calc ‖g (arc Rr u)‖ * ‖((arc Rr u - p1) ^ (m + 1))⁻¹ - ((arc Rr u - p2) ^ (m + 1))⁻¹‖ * Rr
          ≤ Mg * (Lc Rr rho m * ‖p1 - p2‖) * Rr := by
            gcongr
            · exact Hgb u
            · exact hL
        _ = Mg * Lc Rr rho m * Rr * ‖p1 - p2‖ := by ring
  refine hbd.trans (le_of_eq ?_)
  ring

/-- ORACLE: spectral-theory/CFEChainCont.v : pole_lipschitz.
The Cauchy-power integral is Lipschitz in the pole on `‖p‖ ≤ ρ < R` (Rocq's constant, with
the ML factor `2`). -/
theorem pole_lipschitz (HR : 0 < Rr) (Hrho : 0 ≤ rho) (HrhoR : rho < Rr) (Hg : CcontC g)
    (Mg : ℝ) (_HMg : 0 ≤ Mg) (Hgb : ∀ u, ‖g (arc Rr u)‖ ≤ Mg) (m : ℕ) (p1 p2 : ℂ)
    (hp1 : ‖p1‖ ≤ rho) (hp2 : ‖p2‖ ≤ rho) :
    ‖(∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr (m + 1) p1 u) -
        ∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr (m + 1) p2 u‖
      ≤ 2 * (Mg * (((m + 1 : ℕ) : ℝ) * (Rr + rho) ^ m /
          ((Rr - rho) ^ (m + 1) * (Rr - rho) ^ (m + 1))) * Rr) * (2 * Real.pi) *
          ‖p1 - p2‖ := by
  have h := pole_lipschitz_sharp HR Hrho HrhoR Hg Mg Hgb m p1 p2 hp1 hp2
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (Hgb 0)
  have hL := Lc_nonneg Hrho HrhoR m
  have : 0 ≤ Mg * Lc Rr rho m * Rr * (2 * Real.pi) * ‖p1 - p2‖ := by positivity
  unfold Lc at h this
  nlinarith

/-- Bundled form over mathlib's circle integral: `p ↦ ∮_{|z|=R} g z/(z − p)^{m+1}` is
`LipschitzOnWith` on `closedBall 0 ρ`, constant `M_g·L·R·2π`. -/
theorem pole_lipschitzOnWith (HR : 0 < Rr) (Hrho : 0 ≤ rho) (HrhoR : rho < Rr)
    (Hg : CcontC g) (Mg : ℝ) (Hgb : ∀ u, ‖g (arc Rr u)‖ ≤ Mg) (m : ℕ) :
    LipschitzOnWith (Real.toNNReal (Mg * Lc Rr rho m * Rr * (2 * Real.pi)))
      (fun p => ∮ z in C(0, Rr), g z * ((z - p) ^ (m + 1))⁻¹) (closedBall 0 rho) := by
  refine LipschitzOnWith.of_dist_le' fun p1 hp1 p2 hp2 => ?_
  rw [mem_closedBall, dist_zero_right] at hp1 hp2
  rw [dist_eq_norm, dist_eq_norm,
    ← Kwn_integral_eq (m + 1) HR (hp1.trans_lt HrhoR) Hg,
    ← Kwn_integral_eq (m + 1) HR (hp2.trans_lt HrhoR) Hg]
  exact pole_lipschitz_sharp HR Hrho HrhoR Hg Mg Hgb m p1 p2 hp1 hp2

end PoleLip

/-! ## Continuity of `PhiN` -/

/-- ORACLE: spectral-theory/CFEChainCont.v : PhiN_ptcont.
If the clamp is ε-δ continuous, so is `PhiN g R w₀ (m+1)`. -/
theorem PhiN_ptcont (g : ℂ → ℂ) (Rr : ℝ) (w0 : ℂ) (m : ℕ) (HR : 0 < Rr) (Hw0 : ‖w0‖ < Rr)
    (Hg : CcontC g) (Mg : ℝ) (Hgb : ∀ u, ‖g (arc Rr u)‖ ≤ Mg)
    (Hclampcont : ∀ w2 e, 0 < e → ∃ del, 0 < del ∧ ∀ w, ‖w - w2‖ < del →
      ‖clampw Rr w0 w - clampw Rr w0 w2‖ < e) :
    ∀ w2 eps, 0 < eps → ∃ del, 0 < del ∧ ∀ w, ‖w - w2‖ < del →
      ‖PhiN g Rr w0 (m + 1) w - PhiN g Rr w0 (m + 1) w2‖ < eps := by
  intro w2 eps heps
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (Hgb 0)
  have hr0 : 0 ≤ rho Rr w0 := (rho_pos HR).le
  have hrR := rho_lt (w0 := w0) Hw0
  set C := Mg * Lc Rr (rho Rr w0) m * Rr * (2 * Real.pi) with hC
  have hC0 : 0 ≤ C := by have := Lc_nonneg hr0 hrR m; positivity
  obtain ⟨del, hdel, hcl⟩ := Hclampcont w2 (eps / (C + 1)) (by positivity)
  refine ⟨del, hdel, fun w hw => ?_⟩
  have hpl := pole_lipschitz_sharp HR hr0 hrR Hg Mg Hgb m (clampw Rr w0 w) (clampw Rr w0 w2)
    (clampw_mod HR w) (clampw_mod HR w2)
  have hX := hcl w hw
  have hX0 := norm_nonneg (clampw Rr w0 w - clampw Rr w0 w2)
  simp only [PhiN]
  refine hpl.trans_lt ?_
  rw [lt_div_iff₀ (by linarith)] at hX
  nlinarith

/-- ORACLE: spectral-theory/CFEChainCont.v : PhiN_ptcont_uncond.
`PhiN g R w₀ (m+1)` is ε-δ continuous at every point. -/
theorem PhiN_ptcont_uncond (g : ℂ → ℂ) (Rr : ℝ) (w0 : ℂ) (m : ℕ) (HR : 0 < Rr)
    (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) (Mg : ℝ) (Hgb : ∀ u, ‖g (arc Rr u)‖ ≤ Mg) :
    ∀ w2 eps, 0 < eps → ∃ del, 0 < del ∧ ∀ w, ‖w - w2‖ < del →
      ‖PhiN g Rr w0 (m + 1) w - PhiN g Rr w0 (m + 1) w2‖ < eps :=
  PhiN_ptcont g Rr w0 m HR Hw0 Hg Mg Hgb (clampw_ptcont Rr w0 HR)

/-- `PhiN` is continuous, for every exponent `n`, with no bound hypothesis on `g`. -/
theorem continuous_PhiN (g : ℂ → ℂ) (Rr : ℝ) (w0 : ℂ) (n : ℕ) (HR : 0 < Rr)
    (Hw0 : ‖w0‖ < Rr) (Hg : CcontC g) : Continuous (PhiN g Rr w0 n) := by
  cases n with
  | zero =>
    have : PhiN g Rr w0 0 = fun _ => ∫ u in (0 : ℝ)..2 * Real.pi, Kwn g Rr 0 0 u := by
      funext w; simp [PhiN, Kwn]
    rw [this]; exact continuous_const
  | succ m =>
    obtain ⟨Mg, -, Hgb⟩ := bound_exists Hg Rr
    refine Metric.continuous_iff.2 fun w2 eps heps => ?_
    obtain ⟨del, hdel, h⟩ := PhiN_ptcont_uncond g Rr w0 m HR Hw0 Hg Mg Hgb w2 eps heps
    exact ⟨del, hdel, fun w hw => by rw [dist_eq_norm] at hw ⊢; exact h w hw⟩

end TDLean.Spectral.CFEChainCont
