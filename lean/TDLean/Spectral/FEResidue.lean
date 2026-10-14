/-
  TDLean.Spectral.FEResidue

  ORACLE: spectral-theory/FEResidue.v

  WHAT THE ROCQ FILE PROVES. With `piR := constructive_pi` (the Wallis limit) and
  `GammaHalf := constructive_sqrt_pi` (its bisection square root), both from earlier files:
  `GammaHalf² = piR` (`Gamma_half_selfdual`), `1 ≤ GammaHalf` (`GammaHalf_pos`), hence
  `positive_sqrt GammaHalf piR` (`Gamma_half_is_sqrt_pi`), where
  `positive_sqrt r x := r·r = x ∧ 1 ≤ r`; and `fe_fixed_point := critical = 1/2` is the
  fixed point of `s ↦ 1 − s` (`residue_at_the_critical_line`). All four are restatements of
  `ConstructiveSqrtPi.gamma_half_sq_eq_pi`, `gamma_half_pos` and `FEInvolution.refl_fixed`.

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * `piR = π` and `GammaHalf = √π = Γ(1/2)` (`piR_eq_pi`, `GammaHalf_eq_sqrt_pi`,
    `GammaHalf_eq_Gamma_half`), via `ConstructivePi.constructive_pi_eq_pi` and
    `ConstructiveSqrtPi.constructive_sqrt_pi_eq_Gamma_half` (mathlib `Real.Gamma_one_half_eq`).
  * `positive_sqrt r x ↔ 1 ≤ x ∧ r = √x` (`positive_sqrt_iff`).
  * Where `Γ(1/2)` actually sits in the functional equation. In the repository's completed
    zeta `Λ(s) = π^{−s/2} Γ(s/2) ζ(s)` (`TDLean.FE.completedZeta_eq`, `Re s > 1`) the factor
    `Γ(1/2)` is the gamma factor at `s = 1`, and `π^{−1/2} Γ(1/2) = 1`
    (`gammaFactor_at_one`). Correspondingly the residue of `Λ` at `s = 1` is `1`:
    `(s − 1) Λ(s) → 1` as `s → 1` (`completedZeta_residue_one`, from `TDLean.FE.xi`), the
    same residue as `ζ`. At the self-dual point `s = 1/2` the gamma factor is
    `π^{−1/4} Γ(1/4)`, not `Γ(1/2)`.

  FINDINGS.
  * True as stated. Nothing analytic is proved in the Rocq file: the "residue" is the
    number `√π` (a Wallis/bisection limit), and `residue_at_the_critical_line` is
    `1 − 1/2 = 1/2`.
  * Mis-stated interpretation: the header places `Γ(1/2) = √π` "at the functional equation's
    fixed point `s = 1/2`". In `Λ(s) = π^{−s/2}Γ(s/2)ζ(s)`, `Γ(1/2)` occurs at `s = 1` (the
    pole), as above; that is what is proved here.
  * `positive_sqrt` asks `1 ≤ r`, not `0 < r`: it has no solution for `x < 1`.
  * The header says identifying this `√π` with the Gaussian integral is "NOT formalized";
    it is (`ConstructiveSqrtPi.constructive_sqrt_pi_eq_integral_gaussian`).
  AXIOMS. Rocq: closed under the global context (constructive `CReal`). Lean: the
  classical shadow, `[propext, Classical.choice, Quot.sound]` (LEDGER §2).
-/
import TDLean.Spectral.CRealCv
import TDLean.Spectral.ConstructivePi
import TDLean.Spectral.ConstructiveSqrtPi
import TDLean.Spectral.FEInvolution
import TDLean.FE.Xi

namespace TDLean.Spectral.FEResidue

open Filter Topology TDLean.Spectral.ConstructivePi TDLean.Spectral.ConstructiveSqrtPi
  TDLean.Spectral.FEInvolution

/-- ORACLE (definition): spectral-theory/FEResidue.v : piR. The Wallis `π`. -/
noncomputable def piR : ℝ := constructive_pi

/-- ORACLE (definition): spectral-theory/FEResidue.v : GammaHalf. Its bisection root. -/
noncomputable def GammaHalf : ℝ := constructive_sqrt_pi

/-- ORACLE: spectral-theory/FEResidue.v : Gamma_half_selfdual. `GammaHalf² = piR`. -/
theorem Gamma_half_selfdual : GammaHalf * GammaHalf = piR := gamma_half_sq_eq_pi

/-- ORACLE: spectral-theory/FEResidue.v : GammaHalf_pos. `1 ≤ GammaHalf`. -/
theorem GammaHalf_pos : ((1 : ℚ) : ℝ) ≤ GammaHalf := gamma_half_pos

/-- ORACLE (definition): spectral-theory/FEResidue.v : positive_sqrt.
    `r·r = x` and `1 ≤ r` (note: `1 ≤ r`, not `0 < r`). -/
def positive_sqrt (r x : ℝ) : Prop := r * r = x ∧ ((1 : ℚ) : ℝ) ≤ r

/-- ORACLE: spectral-theory/FEResidue.v : Gamma_half_is_sqrt_pi. -/
theorem Gamma_half_is_sqrt_pi : positive_sqrt GammaHalf piR :=
  ⟨Gamma_half_selfdual, GammaHalf_pos⟩

/-- ORACLE (definition): spectral-theory/FEResidue.v : fe_fixed_point. -/
def fe_fixed_point : ℚ := critical

/-- ORACLE: spectral-theory/FEResidue.v : residue_at_the_critical_line.
    `fe_fixed_point = 1/2` and it is fixed by `s ↦ 1 − s` (no residue is involved). -/
theorem residue_at_the_critical_line :
    fe_fixed_point = 1 / 2 ∧ refl fe_fixed_point = fe_fixed_point :=
  ⟨rfl, refl_fixed⟩

/-! ## Identifications -/

/-- `piR` is mathlib's `π`. -/
theorem piR_eq_pi : piR = Real.pi := constructive_pi_eq_pi

/-- `GammaHalf` is `√π`. -/
theorem GammaHalf_eq_sqrt_pi : GammaHalf = Real.sqrt Real.pi := constructive_sqrt_pi_eq_sqrt_pi

/-- `GammaHalf` is mathlib's `Γ(1/2)`. -/
theorem GammaHalf_eq_Gamma_half : GammaHalf = Real.Gamma (1 / 2) :=
  constructive_sqrt_pi_eq_Gamma_half

/-- `positive_sqrt r x` says exactly `1 ≤ x` and `r = √x`. -/
theorem positive_sqrt_iff (r x : ℝ) : positive_sqrt r x ↔ 1 ≤ x ∧ r = Real.sqrt x := by
  unfold positive_sqrt
  push_cast
  constructor
  · rintro ⟨h, h1⟩
    subst h
    exact ⟨by nlinarith, (Real.sqrt_mul_self (by linarith)).symm⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨Real.mul_self_sqrt (by linarith), by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1⟩

/-- Where `Γ(1/2)` sits in `Λ(s) = π^{−s/2}Γ(s/2)ζ(s)`: the gamma factor at `s = 1` is `1`. -/
theorem gammaFactor_at_one :
    ((Real.pi : ℝ) : ℂ) ^ (-(1 : ℂ) / 2) * Complex.Gamma ((1 : ℂ) / 2) = 1 := by
  rw [Complex.Gamma_one_half_eq, neg_div, Complex.cpow_neg]
  have h : ((Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => Real.pi_ne_zero (by exact_mod_cast h.1)
  exact inv_mul_cancel₀ h

/-- The residue of the repository's completed zeta at `s = 1` is `1`:
    `(s − 1) Λ(s) → 1` as `s → 1`, `s ≠ 1`. -/
theorem completedZeta_residue_one :
    Tendsto (fun s => (s - 1) * TDLean.FE.completedZeta s) (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
  have hc : ContinuousAt (fun s => 2 * TDLean.FE.xi s / s) 1 :=
    ((continuousAt_const.mul TDLean.FE.differentiable_xi.continuous.continuousAt).div
      continuousAt_id one_ne_zero)
  have ht : Tendsto (fun s => 2 * TDLean.FE.xi s / s) (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
    simpa using this
  refine ht.congr' ?_
  have h0 : ∀ᶠ s in 𝓝[≠] (1 : ℂ), s ≠ 0 :=
    nhdsWithin_le_nhds ((isOpen_ne).mem_nhds one_ne_zero)
  filter_upwards [h0, self_mem_nhdsWithin] with s hs0 hs1
  rw [TDLean.FE.xi_eq hs0 hs1]
  field_simp

end TDLean.Spectral.FEResidue
