/-
  TDLean.Spectral.CDerivCoeffDom

  ORACLE: spectral-theory/CDerivCoeffDom.v

  What the Rocq file proves. `CDerivCoeff.coeff_recur` with the derivative hypothesis
  restricted to the disc `‖z‖ < R + 1` (`Hgd_disk`) instead of all of `ℂ`; `g`, `gd` still
  continuous along paths (`CcontC`). The pieces are re-proved under the weaker hypothesis:
  `arc_ne0_D`, `arcpow_ne0_D`, `Cpow_arc_cont_D`, `H_deriv_D` (now with `‖z‖ < R + 1`),
  `kAi_D`, `kBi_D`, `HcA_D`, `HcB_D`, and
    `coeff_recur_D : ∫₀^{2π} gd(z)/z^{m+1} · z' du = (m+1) ∫₀^{2π} g(z)/z^{m+2} · z' du`,
  `z = arc R u`.

  mathlib identifications.
  * `kAi_D`, `kBi_D` are `CDerivCoeff.kAi`, `kBi` (definitionally); the full-turn arc
    integral is `circleIntegral`, so `coeff_recur_D` reads
    `∮_{|z|=R} gd z / z^{m+1} = (m+1) ∮_{|z|=R} g z / z^{m+2}`
    (`coeff_recur_D_circleIntegral`).
  * With the domain-restricted hypothesis, mathlib's Cauchy formula for derivatives
    (`DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul`) gives
    `∮_{|z|=R} g z / z^{n+1} = 2πi/n! · iteratedDeriv n g 0` for `g` differentiable on the
    disc of radius `R + 1` (`coeff_eq_iteratedDeriv_D`), extending
    `CDerivCoeff.coeff_eq_iteratedDeriv` (entire `g`).

  Findings. All true as stated. Both continuity hypotheses are redundant: on the open disc
  `‖z‖ < R + 1`, `g` is differentiable, so `g` is continuous there and `gd = deriv g` is
  continuous there (holomorphic functions are `C^∞`); the circle `‖z‖ = R` lies inside. The
  circle-integral form `coeff_recur_D_circleIntegral` is proved from `Hgd_disk` alone.
  Axioms: Rocq "axiom-clean" (classical Reals); Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CDerivCoeff

namespace TDLean.Spectral.CDerivCoeffDom

open Complex Set Metric TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CPathFTC TDLean.Spectral.CSegInt TDLean.Spectral.CWindingOffCenter
open TDLean.Spectral.CDerivCoeff

section CoeffRecurDom

variable (Rr : ℝ) (g gd : ℂ → ℂ)

/-- ORACLE: spectral-theory/CDerivCoeffDom.v : kAi_D. `gd(z)/z^{m+1} · z'`. -/
noncomputable def kAi_D (m : ℕ) (u : ℝ) : ℂ :=
  gd (arc Rr u) * (arc Rr u ^ (m + 1))⁻¹ * arc' Rr u

/-- ORACLE: spectral-theory/CDerivCoeffDom.v : kBi_D. `g(z)/z^{m+2} · z'`. -/
noncomputable def kBi_D (m : ℕ) (u : ℝ) : ℂ :=
  g (arc Rr u) * (arc Rr u ^ (m + 2))⁻¹ * arc' Rr u

theorem kAi_D_eq : kAi_D Rr gd = kAi Rr gd := rfl
theorem kBi_D_eq : kBi_D Rr g = kBi Rr g := rfl

variable {Rr g gd}

/-- ORACLE: spectral-theory/CDerivCoeffDom.v : arc_ne0_D. -/
theorem arc_ne0_D (HR : 0 < Rr) (u : ℝ) : arc Rr u ≠ 0 := arc_ne0 HR u

/-- ORACLE: spectral-theory/CDerivCoeffDom.v : arcpow_ne0_D. -/
theorem arcpow_ne0_D (HR : 0 < Rr) (k : ℕ) (u : ℝ) : arc Rr u ^ k ≠ 0 := arcpow_ne0 HR k u

/-- ORACLE: spectral-theory/CDerivCoeffDom.v : Cpow_arc_cont_D. -/
theorem Cpow_arc_cont_D (k : ℕ) : Continuous fun u => arc Rr u ^ k := Cpow_arc_cont k

/-- ORACLE: spectral-theory/CDerivCoeffDom.v : H_deriv_D.
`(g/z^{m+1})' = gd/z^{m+1} − (m+1) g/z^{m+2}` at `0 < ‖z‖ < R + 1`. -/
theorem H_deriv_D (Hgd_disk : ∀ z, ‖z‖ < Rr + 1 → HasDerivAt g (gd z) z) (m : ℕ) (z : ℂ)
    (hzd : ‖z‖ < Rr + 1) (hz : z ≠ 0) :
    HasDerivAt (fun z0 => g z0 * (z0 ^ (m + 1))⁻¹)
      (gd z * (z ^ (m + 1))⁻¹ - ((m + 1 : ℕ) : ℂ) * (g z * (z ^ (m + 2))⁻¹)) z := by
  have hp : z ^ (m + 1) ≠ 0 := pow_ne_zero _ hz
  have h2 : HasDerivAt (fun z0 => (z0 ^ (m + 1))⁻¹)
      (-(((m + 1 : ℕ) : ℂ) * z ^ m) / (z ^ (m + 1)) ^ 2) z := (Cderiv_Cpow m z).inv hp
  have h := (Hgd_disk z hzd).mul h2
  convert h using 1
  field_simp
  ring

/-- ORACLE: spectral-theory/CDerivCoeffDom.v : HcA_D. -/
theorem HcA_D (HR : 0 < Rr) (Hgdcc : CcontC gd) (m : ℕ) : Continuous (kAi_D Rr gd m) :=
  HcA HR Hgdcc m

/-- ORACLE: spectral-theory/CDerivCoeffDom.v : HcB_D. -/
theorem HcB_D (HR : 0 < Rr) (Hgcc : CcontC g) (m : ℕ) : Continuous (kBi_D Rr g m) :=
  HcB HR Hgcc m

/-- The recurrence from continuity of `g`, `gd` along the circle only. -/
theorem coeff_recur_D_core (HR : 0 < Rr)
    (Hgd_disk : ∀ z, ‖z‖ < Rr + 1 → HasDerivAt g (gd z) z)
    (hgc : Continuous fun u => g (arc Rr u)) (hgdc : Continuous fun u => gd (arc Rr u))
    (m : ℕ) :
    ∫ u in (0 : ℝ)..2 * Real.pi, kAi_D Rr gd m u =
      ((m + 1 : ℕ) : ℂ) * ∫ u in (0 : ℝ)..2 * Real.pi, kBi_D Rr g m u := by
  set c : ℂ := ((m + 1 : ℕ) : ℂ)
  have hA : Continuous (kAi_D Rr gd m) :=
    (hgdc.mul ((Cpow_arc_cont _).inv₀ (arcpow_ne0 HR _))).mul (continuous_arc' Rr)
  have hB : Continuous (kBi_D Rr g m) :=
    (hgc.mul ((Cpow_arc_cont _).inv₀ (arcpow_ne0 HR _))).mul (continuous_arc' Rr)
  have e : (fun u => (fun z => gd z * (z ^ (m + 1))⁻¹ - c * (g z * (z ^ (m + 2))⁻¹))
      (arc Rr u) * arc' Rr u) = fun u => kAi_D Rr gd m u - c * kBi_D Rr g m u := by
    funext u; simp only [kAi_D, kBi_D]; ring
  have hL : Continuous fun u => (fun z => gd z * (z ^ (m + 1))⁻¹ - c * (g z * (z ^ (m + 2))⁻¹))
      (arc Rr u) * arc' Rr u := by
    rw [e]; exact hA.sub (continuous_const.mul hB)
  have hloop := pathint_primitive_loop (fun z => g z * (z ^ (m + 1))⁻¹)
    (fun z => gd z * (z ^ (m + 1))⁻¹ - c * (g z * (z ^ (m + 2))⁻¹)) (arc Rr) (arc' Rr) hL 0
    (2 * Real.pi) (by positivity) (arc_closed Rr).symm
    (fun s _ _ => H_deriv_D Hgd_disk m _ (by rw [norm_arc HR]; linarith) (arc_ne0 HR s))
    (fun s _ _ => arc_Re_deriv Rr s) (fun s _ _ => arc_Im_deriv Rr s)
  rw [e, intervalIntegral.integral_sub (f := kAi_D Rr gd m)
    (g := fun u => c * kBi_D Rr g m u) (hA.intervalIntegrable _ _)
    ((continuous_const.mul hB).intervalIntegrable _ _)] at hloop
  have hc : ∫ u in (0 : ℝ)..2 * Real.pi, c * kBi_D Rr g m u =
      c * ∫ u in (0 : ℝ)..2 * Real.pi, kBi_D Rr g m u := intervalIntegral.integral_const_mul c _
  rw [hc] at hloop
  exact sub_eq_zero.1 hloop

/-- ORACLE: spectral-theory/CDerivCoeffDom.v : coeff_recur_D.
`∫₀^{2π} gd(z)/z^{m+1} z' du = (m+1) ∫₀^{2π} g(z)/z^{m+2} z' du` on `z = arc R u`, with `g`
differentiable only on `‖z‖ < R + 1`. -/
theorem coeff_recur_D (HR : 0 < Rr) (Hgd_disk : ∀ z, ‖z‖ < Rr + 1 → HasDerivAt g (gd z) z)
    (Hgcc : CcontC g) (Hgdcc : CcontC gd) (m : ℕ) :
    ∫ u in (0 : ℝ)..2 * Real.pi, kAi_D Rr gd m u =
      ((m + 1 : ℕ) : ℂ) * ∫ u in (0 : ℝ)..2 * Real.pi, kBi_D Rr g m u :=
  coeff_recur_D_core HR Hgd_disk (continuous_comp_arc Hgcc) (continuous_comp_arc Hgdcc) m

/-! ## Without the continuity hypotheses, as circle integrals -/

/-- On the disc, `gd` is `deriv g`, hence continuous along the circle `‖z‖ = R`. -/
theorem continuous_comp_arc_of_disk (HR : 0 < Rr)
    (Hgd_disk : ∀ z, ‖z‖ < Rr + 1 → HasDerivAt g (gd z) z) :
    (Continuous fun u => g (arc Rr u)) ∧ Continuous fun u => gd (arc Rr u) := by
  have hball : ∀ u, arc Rr u ∈ ball (0 : ℂ) (Rr + 1) := fun u => by
    rw [mem_ball_zero_iff, norm_arc HR]; linarith
  have hdiff : DifferentiableOn ℂ g (ball 0 (Rr + 1)) := fun z hz =>
    (Hgd_disk z (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt
  have hcd : ContinuousOn (deriv g) (ball 0 (Rr + 1)) :=
    (hdiff.deriv isOpen_ball).continuousOn
  refine ⟨hdiff.continuousOn.comp_continuous (continuous_arc Rr) hball, ?_⟩
  have : (fun u => gd (arc Rr u)) = fun u => deriv g (arc Rr u) := funext fun u =>
    ((Hgd_disk _ (mem_ball_zero_iff.1 (hball u))).deriv).symm
  rw [this]; exact hcd.comp_continuous (continuous_arc Rr) hball

/-- `coeff_recur_D` as circle integrals, from `Hgd_disk` alone:
`∮_{|z|=R} gd z / z^{m+1} = (m+1) ∮_{|z|=R} g z / z^{m+2}`. -/
theorem coeff_recur_D_circleIntegral (HR : 0 < Rr)
    (Hgd_disk : ∀ z, ‖z‖ < Rr + 1 → HasDerivAt g (gd z) z) (m : ℕ) :
    (∮ z in C(0, Rr), gd z * (z ^ (m + 1))⁻¹) =
      ((m + 1 : ℕ) : ℂ) * ∮ z in C(0, Rr), g z * (z ^ (m + 2))⁻¹ := by
  obtain ⟨hgc, hgdc⟩ := continuous_comp_arc_of_disk HR Hgd_disk
  have hA : Continuous (kAi Rr gd m) :=
    (hgdc.mul ((Cpow_arc_cont _).inv₀ (arcpow_ne0 HR _))).mul (continuous_arc' Rr)
  have hB : Continuous (kBi Rr g m) :=
    (hgc.mul ((Cpow_arc_cont _).inv₀ (arcpow_ne0 HR _))).mul (continuous_arc' Rr)
  rw [← pathint_arc_eq_circleIntegral Rr _ hA, ← pathint_arc_eq_circleIntegral Rr _ hB,
    pathint_eq (gam := arc Rr) (gam' := arc' Rr) (f := fun z => gd z * (z ^ (m + 1))⁻¹)
      ((Ccont_iff _).2 hA),
    pathint_eq (gam := arc Rr) (gam' := arc' Rr) (f := fun z => g z * (z ^ (m + 2))⁻¹)
      ((Ccont_iff _).2 hB)]
  exact coeff_recur_D_core HR Hgd_disk hgc hgdc m

end CoeffRecurDom

/-- Cauchy's formula for derivatives with `g` differentiable only on `‖z‖ < R + 1`:
`∮_{|z|=R} g z / z^{n+1} = 2πi/n! · iteratedDeriv n g 0`. -/
theorem coeff_eq_iteratedDeriv_D {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 (R + 1))) (n : ℕ) :
    (∮ z in C(0, R), g z * (z ^ (n + 1))⁻¹) =
      2 * Real.pi * I / n.factorial * iteratedDeriv n g 0 := by
  have hcl : DiffContOnCl ℂ g (ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hR.ne']
    exact hg.mono (closedBall_subset_ball (by linarith))
  have h := hcl.circleIntegral_one_div_sub_center_pow_smul hR n
  simp only [sub_zero, smul_eq_mul, one_div] at h
  rw [← h]; congr 1; funext z; ring

end TDLean.Spectral.CDerivCoeffDom
