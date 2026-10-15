/-
  TDLean.Spectral.CAnalyticTower

  ORACLE: spectral-theory/CAnalyticTower.v

  What the Rocq file proves. For `0 < R`, `g` continuous along paths (`CcontC`) and bounded on
  the circle `|z| = R`, the origin-clamped Cauchy power integrals
  `Ψₘ(w) = PhiN g R 0 m w = ∫₀^{2π} g(z)/(z − w)ᵐ z' du` (`z = arc R u`) satisfy
  `Ψₘ' (w) = m Ψₘ₊₁(w)` for `‖w‖ < R/2` (`Psi_step`), so `fₖ = k!/(2πi) · Ψₖ₊₁` is a
  derivative tower `fₖ' = fₖ₊₁` there (`fseq_chain`). Helpers: a scalar reassociation (`scal3`),
  the derivative of a scalar multiple (`Cderiv_scal`), `arc R u ≠ w` for `‖w‖ < R`
  (`arc_ne_pt`), `‖0‖ < R` (`H0R`), `Dn = m · Kwnₘ₊₁` (`Dn_eq_scal`), `(k+1)! = (k+1) k!`
  (`fact_S_RtoC`).

  mathlib identifications. `Ψₘ(w) = ∮_{|z|=R} g z/(z − w)ᵐ` for `‖w‖ < R/2`
  (`Psi_eq_circleIntegral`), so `fₖ` is the unclamped tower
  `cauchyTower g R k w = k!/(2πi) ∮ g z/(z − w)^{k+1}` (`fseq_eq_cauchyTower`). The tower holds
  on the whole disc `‖w‖ < R` (`cauchyTower_hasDerivAt`), and for `g` continuous and
  holomorphic on the disc it is Cauchy's formula for all derivatives at every interior point,
  `iteratedDeriv k g w = k!/(2πi) ∮ g z/(z − w)^{k+1}` (`iteratedDeriv_eq_cauchyTower`;
  mathlib has this only at the centre, `DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul`,
  and marks the off-centre version TODO). Hence `fₖ = g⁽ᵏ⁾` on `‖w‖ < R/2`
  (`fseq_eq_iteratedDeriv`).

  Findings. All true as stated. The bound hypothesis `Hgb` is redundant (`g ∘ arc` is
  continuous and periodic; `CCauchyAnalytic.bound_exists`): `Psi_step'`, `fseq_chain'`. The
  restriction `‖w‖ < R/2` is an artefact of the clamp; the unclamped tower holds on `‖w‖ < R`.
  The file proves a derivative tower, not "holomorphic ⇒ analytic"; analyticity of the Cauchy
  integral is `CCauchyAnalytic.cauchy_integral_analyticOnNhd`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CCauchyAnalytic
import TDLean.Spectral.PerronRemovable
import TDLean.Spectral.CLeibniz
import TDLean.Spectral.RootsOfUnity

namespace TDLean.Spectral.CAnalyticTower

open Complex Metric TDLean.Spectral.CSegInt TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CCauchyAnalytic

/-- ORACLE: spectral-theory/CAnalyticTower.v : scal3. -/
theorem scal3 (A c B D : ℂ) : A * (c * B) * D = c * (A * B * D) := by ring

/-- ORACLE: spectral-theory/CAnalyticTower.v : Cderiv_scal. -/
theorem Cderiv_scal (k : ℂ) (F : ℂ → ℂ) (z d : ℂ) (hF : HasDerivAt F d z) :
    HasDerivAt (fun w => k * F w) (k * d) z := hF.const_mul k

/-- ORACLE: spectral-theory/CAnalyticTower.v : arc_ne_pt. -/
theorem arc_ne_pt (Rr : ℝ) (w : ℂ) (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (u : ℝ) :
    arc Rr u - w ≠ 0 := arc_w0_ne HR Hw u

/-- ORACLE: spectral-theory/CAnalyticTower.v : H0R. -/
theorem H0R {Rr : ℝ} (HR : 0 < Rr) : ‖(0 : ℂ)‖ < Rr := by rwa [norm_zero]

/-- ORACLE: spectral-theory/CAnalyticTower.v : Psi.
The origin-clamped Cauchy power integral (total in `w`). -/
noncomputable def Psi (g : ℂ → ℂ) (Rr : ℝ) (m : ℕ) : ℂ → ℂ := PhiN g Rr 0 m

/-- ORACLE: spectral-theory/CAnalyticTower.v : Dn_eq_scal. -/
theorem Dn_eq_scal (g : ℂ → ℂ) (Rr : ℝ) (z : ℂ) (m : ℕ) (u : ℝ) :
    Dn g Rr z m u = (m : ℂ) * Kwn g Rr (m + 1) z u := by
  simp only [Dn, Kwn]; ring

/-- The origin clamp is the identity on `‖w‖ < R/2`. -/
theorem clampw_zero_id {Rr : ℝ} {w : ℂ} (Hw : ‖w‖ < Rr / 2) : clampw Rr 0 w = w :=
  clampw_id w (by simpa using Hw)

/-- `Ψₘ` is the circle integral `∮ g z/(z − w)ᵐ` on `‖w‖ < R/2`. -/
theorem Psi_eq_circleIntegral {g : ℂ → ℂ} {Rr : ℝ} (m : ℕ) (Hg : CcontC g) {w : ℂ}
    (Hw : ‖w‖ < Rr / 2) : Psi g Rr m w = ∮ z in C(0, Rr), g z * ((z - w) ^ m)⁻¹ := by
  have HR : 0 < Rr := by linarith [norm_nonneg w]
  rw [Psi, PhiN, clampw_zero_id Hw]
  exact Kwn_integral_eq m HR (by linarith) Hg

section Tower

variable {g : ℂ → ℂ} {Rr : ℝ}

/-- ORACLE: spectral-theory/CAnalyticTower.v : Psi_step.
`Ψₘ' (z) = m Ψₘ₊₁(z)` for `‖z‖ < R/2`. (`Hgb` is redundant: `Psi_step'`.) -/
theorem Psi_step (HR : 0 < Rr) (Hg : CcontC g)
    (Hgb : ∃ Mg, 0 ≤ Mg ∧ ∀ u, ‖g (arc Rr u)‖ ≤ Mg) (m : ℕ) (z : ℂ) (Hz : ‖z‖ < Rr / 2) :
    HasDerivAt (Psi g Rr m) ((m : ℂ) * Psi g Rr (m + 1) z) z := by
  have hz0 := norm_nonneg z
  have HzR : ‖z‖ < Rr := by linarith
  have Hd := cauchy_integral_holo (n := m) HR HzR Hg Hgb
  have Hval : ∫ u in (0 : ℝ)..2 * Real.pi, Dn g Rr z m u = (m : ℂ) * Psi g Rr (m + 1) z := by
    rw [Psi, PhiN, clampw_zero_id Hz]
    exact (intervalIntegral.integral_congr fun u _ => Dn_eq_scal g Rr z m u).trans
      (intervalIntegral.integral_const_mul _ _)
  rw [Hval] at Hd
  refine PerronRemovable.is_Cderiv_congr _ _ z _ (Rr / 2 - ‖z‖) (by linarith)
    (fun w hw => ?_) Hd
  have hwm : ‖w‖ < Rr / 2 := by
    have := norm_le_insert' w z; linarith
  simp only [Psi, PhiN]
  rw [clampw_zero_id hwm, clampw_id w (by linarith)]

/-- `Psi_step` without the redundant bound hypothesis. -/
theorem Psi_step' (HR : 0 < Rr) (Hg : CcontC g) (m : ℕ) (z : ℂ) (Hz : ‖z‖ < Rr / 2) :
    HasDerivAt (Psi g Rr m) ((m : ℂ) * Psi g Rr (m + 1) z) z :=
  Psi_step HR Hg (bound_exists Hg Rr) m z Hz

/-- ORACLE: spectral-theory/CAnalyticTower.v : cc. `(2πi)⁻¹`, written `(mkC 0 (2π))⁻¹`. -/
noncomputable def cc : ℂ := (⟨0, 2 * Real.pi⟩ : ℂ)⁻¹

theorem cc_eq : cc = (2 * Real.pi * I)⁻¹ := by
  rw [cc]; congr 1; apply Complex.ext <;> simp

variable (g Rr) in
/-- ORACLE: spectral-theory/CAnalyticTower.v : fseq. `fₖ = k! · (2πi)⁻¹ · Ψₖ₊₁`. -/
noncomputable def fseq (k : ℕ) : ℂ → ℂ :=
  fun w => ((k.factorial : ℕ) : ℂ) * (cc * Psi g Rr (k + 1) w)

/-- ORACLE: spectral-theory/CAnalyticTower.v : fact_S_RtoC. -/
theorem fact_S_RtoC (k : ℕ) :
    (((k + 1).factorial : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ) := by
  rw [Nat.factorial_succ]; push_cast; ring

/-- ORACLE: spectral-theory/CAnalyticTower.v : fseq_chain.
`fₖ' = fₖ₊₁` on `‖z‖ < R/2`. (`Hgb` is redundant: `fseq_chain'`.) -/
theorem fseq_chain (HR : 0 < Rr) (Hg : CcontC g)
    (Hgb : ∃ Mg, 0 ≤ Mg ∧ ∀ u, ‖g (arc Rr u)‖ ≤ Mg) (k : ℕ) (z : ℂ) (Hz : ‖z‖ < Rr / 2) :
    HasDerivAt (fseq g Rr k) (fseq g Rr (k + 1) z) z := by
  have H := ((Psi_step HR Hg Hgb (k + 1) z Hz).const_mul cc).const_mul
    ((k.factorial : ℕ) : ℂ)
  convert H using 1
  simp only [fseq, fact_S_RtoC]; push_cast; ring

/-- `fseq_chain` without the redundant bound hypothesis. -/
theorem fseq_chain' (HR : 0 < Rr) (Hg : CcontC g) (k : ℕ) (z : ℂ) (Hz : ‖z‖ < Rr / 2) :
    HasDerivAt (fseq g Rr k) (fseq g Rr (k + 1) z) z :=
  fseq_chain HR Hg (bound_exists Hg Rr) k z Hz

end Tower

/-! ## The unclamped tower and Cauchy's formula for derivatives -/

/-- The unclamped tower `k!/(2πi) ∮_{|z|=R} g z/(z − w)^{k+1}`. -/
noncomputable def cauchyTower (g : ℂ → ℂ) (Rr : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  ((k.factorial : ℕ) : ℂ) * ((2 * Real.pi * I)⁻¹ * ∮ z in C(0, Rr), g z * ((z - w) ^ (k + 1))⁻¹)

/-- On `‖w‖ < R/2`, Rocq's `fseq` is the unclamped tower. -/
theorem fseq_eq_cauchyTower {g : ℂ → ℂ} {Rr : ℝ} (Hg : CcontC g) (k : ℕ) {w : ℂ}
    (Hw : ‖w‖ < Rr / 2) : fseq g Rr k w = cauchyTower g Rr k w := by
  rw [fseq, cauchyTower, Psi_eq_circleIntegral (k + 1) Hg Hw, cc_eq]

/-- The tower `fₖ' = fₖ₊₁` on the whole open disc `‖w‖ < R`. -/
theorem cauchyTower_hasDerivAt {g : ℂ → ℂ} {Rr : ℝ} (Hg : Continuous g) (k : ℕ) {w : ℂ}
    (Hw : ‖w‖ < Rr) : HasDerivAt (cauchyTower g Rr k) (cauchyTower g Rr (k + 1) w) w := by
  have H := ((hasDerivAt_circleIntegral (k + 1) Hg Hw).const_mul (2 * Real.pi * I)⁻¹).const_mul
    ((k.factorial : ℕ) : ℂ)
  convert H using 1
  simp only [cauchyTower, fact_S_RtoC]; push_cast; ring

/-- Cauchy's formula for all derivatives at every interior point: for `g` continuous and
holomorphic on `‖w‖ < R`, `g⁽ᵏ⁾(w) = k!/(2πi) ∮_{|z|=R} g z/(z − w)^{k+1}`. -/
theorem iteratedDeriv_eq_cauchyTower {g : ℂ → ℂ} {Rr : ℝ} (Hg : Continuous g)
    (Hd : DifferentiableOn ℂ g (ball 0 Rr)) (k : ℕ) {w : ℂ} (Hw : w ∈ ball (0 : ℂ) Rr) :
    iteratedDeriv k g w = cauchyTower g Rr k w := by
  induction k generalizing w with
  | zero =>
    rw [iteratedDeriv_zero, cauchyTower]
    have h := cauchy_integral_formula ⟨Hd, Hg.continuousOn⟩ Hw
    simp only [zero_add, pow_one, h, Nat.factorial_zero, Nat.cast_one, one_mul]
    field_simp [two_pi_I_ne_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k g =ᶠ[nhds w] cauchyTower g Rr k :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds Hw) fun v hv => ih hv
    rw [hev.deriv_eq]
    have Hw' : ‖w‖ < Rr := by simpa using Hw
    exact (cauchyTower_hasDerivAt Hg k Hw').deriv

/-- Rocq's tower is the tower of derivatives: `fₖ = g⁽ᵏ⁾` on `‖w‖ < R/2`, for `g` continuous
and holomorphic on the disc. -/
theorem fseq_eq_iteratedDeriv {g : ℂ → ℂ} {Rr : ℝ} (Hg : Continuous g)
    (Hd : DifferentiableOn ℂ g (ball 0 Rr)) (k : ℕ) {w : ℂ} (Hw : ‖w‖ < Rr / 2) :
    fseq g Rr k w = iteratedDeriv k g w := by
  have hR : 0 < Rr := by linarith [norm_nonneg w]
  rw [fseq_eq_cauchyTower (CcontC_of_continuous Hg) k Hw,
    iteratedDeriv_eq_cauchyTower Hg Hd k (by rw [mem_ball_zero_iff]; linarith)]

end TDLean.Spectral.CAnalyticTower
