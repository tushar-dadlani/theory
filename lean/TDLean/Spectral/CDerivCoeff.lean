/-
  TDLean.Spectral.CDerivCoeff

  ORACLE: spectral-theory/CDerivCoeff.v

  What the Rocq file proves.
  * `Cderiv_Cpow`: `d/dz z^{n+1} = (n+1) zⁿ`.
  * For `0 < R`, `g` with derivative `gd` everywhere and `g`, `gd` continuous: the arc never
    vanishes (`arc_ne0`, `arcpow_ne0`), `u ↦ arc(u)ᵏ` is continuous (`Cpow_arc_cont`),
    `H = g/z^{m+1}` has derivative `gd/z^{m+1} − (m+1) g/z^{m+2}` off `0` (`H_deriv`), the
    integrands `kAi`, `kBi` are continuous (`HcA`, `HcB`), and the coefficient recurrence
    (`coeff_recur`), by the loop integral of `H'` vanishing:
      `∫₀^{2π} gd(z)/z^{m+1} · z' du = (m+1) ∫₀^{2π} g(z)/z^{m+2} · z' du`,  `z = arc R u`.
  The header's consequence `aₙ = 2πi f⁽ⁿ⁾(0)/n!` is not proved in the Rocq file.

  mathlib identifications.
  * `Cderiv_Cpow` is `hasDerivAt_pow`; the full-turn arc integral is `circleIntegral`
    (`CPathIntegral.pathint_arc_eq_circleIntegral`), so `coeff_recur` reads
    `∮_{|z|=R} gd z / z^{m+1} = (m+1) ∮_{|z|=R} g z / z^{m+2}` (`coeff_recur_circleIntegral`).
  * The header's target is mathlib's Cauchy formula for derivatives
    (`DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul`): for `g` entire,
    `∮_{|z|=R} g z / z^{n+1} = 2πi/n! · iteratedDeriv n g 0` (`coeff_eq_iteratedDeriv`), the
    `n`-th coefficient of mathlib's `cauchyPowerSeries`; hence all these integrals vanish iff
    all derivatives of `g` vanish at `0` (`coeff_zero_iff`).

  Findings. All true as stated. The hypothesis that `g` is continuous (`Hgcc`) is redundant:
  `g` is differentiable everywhere. `gd` is kept as Rocq's `CcontC gd` (continuity along
  continuous paths), which is all that is used.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CWindingOffCenter
import TDLean.Spectral.CTaylor
import Mathlib.Analysis.Complex.CauchyIntegral

namespace TDLean.Spectral.CDerivCoeff

open Complex Set Metric TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CPathFTC TDLean.Spectral.CSegInt TDLean.Spectral.CWindingOffCenter

/-- ORACLE: spectral-theory/CDerivCoeff.v : Cderiv_Cpow. `d/dz z^{n+1} = (n+1) zⁿ`. -/
theorem Cderiv_Cpow (n : ℕ) (z : ℂ) :
    HasDerivAt (fun z0 => z0 ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * z ^ n) z := by
  simpa using hasDerivAt_pow (n + 1) z

section CoeffRecur

variable (Rr : ℝ) (g gd : ℂ → ℂ)

/-- ORACLE: spectral-theory/CDerivCoeff.v : kAi. `gd(z)/z^{m+1} · z'`. -/
noncomputable def kAi (m : ℕ) (u : ℝ) : ℂ :=
  gd (arc Rr u) * (arc Rr u ^ (m + 1))⁻¹ * arc' Rr u

/-- ORACLE: spectral-theory/CDerivCoeff.v : kBi. `g(z)/z^{m+2} · z'`. -/
noncomputable def kBi (m : ℕ) (u : ℝ) : ℂ :=
  g (arc Rr u) * (arc Rr u ^ (m + 2))⁻¹ * arc' Rr u

variable {Rr g gd}

/-- ORACLE: spectral-theory/CDerivCoeff.v : arc_ne0. -/
theorem arc_ne0 (HR : 0 < Rr) (u : ℝ) : arc Rr u ≠ 0 := by
  intro h; have := norm_arc HR u; rw [h, norm_zero] at this; linarith

/-- ORACLE: spectral-theory/CDerivCoeff.v : arcpow_ne0. -/
theorem arcpow_ne0 (HR : 0 < Rr) (k : ℕ) (u : ℝ) : arc Rr u ^ k ≠ 0 :=
  pow_ne_zero k (arc_ne0 HR u)

/-- ORACLE: spectral-theory/CDerivCoeff.v : Cpow_arc_cont. -/
theorem Cpow_arc_cont (k : ℕ) : Continuous fun u => arc Rr u ^ k :=
  (continuous_arc Rr).pow k

/-- ORACLE: spectral-theory/CDerivCoeff.v : H_deriv.
`(g/z^{m+1})' = gd/z^{m+1} − (m+1) g/z^{m+2}` at `z ≠ 0`. -/
theorem H_deriv (Hgd : ∀ z, HasDerivAt g (gd z) z) (m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun z0 => g z0 * (z0 ^ (m + 1))⁻¹)
      (gd z * (z ^ (m + 1))⁻¹ - ((m + 1 : ℕ) : ℂ) * (g z * (z ^ (m + 2))⁻¹)) z := by
  have hp : z ^ (m + 1) ≠ 0 := pow_ne_zero _ hz
  have h2 : HasDerivAt (fun z0 => (z0 ^ (m + 1))⁻¹)
      (-(((m + 1 : ℕ) : ℂ) * z ^ m) / (z ^ (m + 1)) ^ 2) z := (Cderiv_Cpow m z).inv hp
  have h := (Hgd z).mul h2
  convert h using 1
  field_simp
  ring

/-- Continuity of `gd` along the arc, from Rocq's `CcontC gd`. -/
theorem continuous_comp_arc (Hgdcc : CcontC gd) : Continuous fun u => gd (arc Rr u) :=
  (Ccont_iff _).1 (Hgdcc _ ((Ccont_iff _).2 (continuous_arc Rr)))

/-- ORACLE: spectral-theory/CDerivCoeff.v : HcA. -/
theorem HcA (HR : 0 < Rr) (Hgdcc : CcontC gd) (m : ℕ) : Continuous (kAi Rr gd m) :=
  ((continuous_comp_arc Hgdcc).mul ((Cpow_arc_cont _).inv₀ (arcpow_ne0 HR _))).mul
    (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CDerivCoeff.v : HcB. -/
theorem HcB (HR : 0 < Rr) (Hgcc : CcontC g) (m : ℕ) : Continuous (kBi Rr g m) :=
  ((continuous_comp_arc Hgcc).mul ((Cpow_arc_cont _).inv₀ (arcpow_ne0 HR _))).mul
    (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CDerivCoeff.v : coeff_recur.
`∫₀^{2π} gd(z)/z^{m+1} z' du = (m+1) ∫₀^{2π} g(z)/z^{m+2} z' du` on `z = arc R u`. -/
theorem coeff_recur (HR : 0 < Rr) (Hgd : ∀ z, HasDerivAt g (gd z) z) (Hgcc : CcontC g)
    (Hgdcc : CcontC gd) (m : ℕ) :
    ∫ u in (0 : ℝ)..2 * Real.pi, kAi Rr gd m u =
      ((m + 1 : ℕ) : ℂ) * ∫ u in (0 : ℝ)..2 * Real.pi, kBi Rr g m u := by
  set c : ℂ := ((m + 1 : ℕ) : ℂ)
  have hA := HcA HR Hgdcc m
  have hB := HcB HR Hgcc m
  have hL : Continuous fun u => (fun z => gd z * (z ^ (m + 1))⁻¹ - c * (g z * (z ^ (m + 2))⁻¹))
      (arc Rr u) * arc' Rr u := by
    have : (fun u => (fun z => gd z * (z ^ (m + 1))⁻¹ - c * (g z * (z ^ (m + 2))⁻¹))
        (arc Rr u) * arc' Rr u) = fun u => kAi Rr gd m u - c * kBi Rr g m u := by
      funext u; simp only [kAi, kBi]; ring
    rw [this]; exact hA.sub (continuous_const.mul hB)
  have hloop := pathint_primitive_loop (fun z => g z * (z ^ (m + 1))⁻¹)
    (fun z => gd z * (z ^ (m + 1))⁻¹ - c * (g z * (z ^ (m + 2))⁻¹)) (arc Rr) (arc' Rr) hL 0
    (2 * Real.pi) (by positivity) (arc_closed Rr).symm
    (fun s _ _ => H_deriv Hgd m _ (arc_ne0 HR s)) (fun s _ _ => arc_Re_deriv Rr s)
    (fun s _ _ => arc_Im_deriv Rr s)
  have hsplit : ∫ u in (0 : ℝ)..2 * Real.pi,
      (fun z => gd z * (z ^ (m + 1))⁻¹ - c * (g z * (z ^ (m + 2))⁻¹)) (arc Rr u) * arc' Rr u =
      (∫ u in (0 : ℝ)..2 * Real.pi, kAi Rr gd m u) -
        c * ∫ u in (0 : ℝ)..2 * Real.pi, kBi Rr g m u := by
    have e : (fun u => (fun z => gd z * (z ^ (m + 1))⁻¹ - c * (g z * (z ^ (m + 2))⁻¹))
        (arc Rr u) * arc' Rr u) = fun u => kAi Rr gd m u - c * kBi Rr g m u := by
      funext u; simp only [kAi, kBi]; ring
    rw [e, intervalIntegral.integral_sub (f := kAi Rr gd m) (g := fun u => c * kBi Rr g m u)
      (hA.intervalIntegrable _ _)
      ((continuous_const.mul hB).intervalIntegrable _ _)]
    congr 1
    exact intervalIntegral.integral_const_mul c _
  rw [hsplit] at hloop
  exact sub_eq_zero.1 hloop

/-- `coeff_recur` as an identity of mathlib circle integrals:
`∮_{|z|=R} gd z / z^{m+1} = (m+1) ∮_{|z|=R} g z / z^{m+2}`. -/
theorem coeff_recur_circleIntegral (HR : 0 < Rr) (Hgd : ∀ z, HasDerivAt g (gd z) z)
    (Hgdcc : CcontC gd) (m : ℕ) :
    (∮ z in C(0, Rr), gd z * (z ^ (m + 1))⁻¹) =
      ((m + 1 : ℕ) : ℂ) * ∮ z in C(0, Rr), g z * (z ^ (m + 2))⁻¹ := by
  have Hgcc : CcontC g := CcontC_of_continuous (continuous_iff_continuousAt.2 fun z =>
    (Hgd z).continuousAt)
  rw [← pathint_arc_eq_circleIntegral Rr _ (HcA HR Hgdcc m),
    ← pathint_arc_eq_circleIntegral Rr _ (HcB HR Hgcc m),
    pathint_eq (gam := arc Rr) (gam' := arc' Rr) (f := fun z => gd z * (z ^ (m + 1))⁻¹)
      ((Ccont_iff _).2 (HcA HR Hgdcc m)),
    pathint_eq (gam := arc Rr) (gam' := arc' Rr) (f := fun z => g z * (z ^ (m + 2))⁻¹)
      ((Ccont_iff _).2 (HcB HR Hgcc m))]
  exact coeff_recur HR Hgd Hgcc Hgdcc m

end CoeffRecur

/-! ## The header's target: Cauchy coefficients are derivatives (mathlib) -/

/-- For `g` entire: `∮_{|z|=R} g z / z^{n+1} = 2πi/n! · g⁽ⁿ⁾(0)`. -/
theorem coeff_eq_iteratedDeriv {g : ℂ → ℂ} (hg : Differentiable ℂ g) {R : ℝ} (hR : 0 < R)
    (n : ℕ) :
    (∮ z in C(0, R), g z * (z ^ (n + 1))⁻¹) =
      2 * Real.pi * I / n.factorial * iteratedDeriv n g 0 := by
  have h := hg.differentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := 0) hR n
  simp only [sub_zero, smul_eq_mul, one_div] at h
  rw [← h]; congr 1; funext z; ring

/-- All Cauchy coefficient integrals vanish iff all derivatives vanish at `0`. -/
theorem coeff_zero_iff {g : ℂ → ℂ} (hg : Differentiable ℂ g) {R : ℝ} (hR : 0 < R) :
    (∀ n : ℕ, (∮ z in C(0, R), g z * (z ^ (n + 1))⁻¹) = 0) ↔
      ∀ n : ℕ, iteratedDeriv n g 0 = 0 := by
  have hc : ∀ n : ℕ, 2 * (Real.pi : ℂ) * I / n.factorial ≠ 0 := fun n => by
    have := two_pi_I_ne_zero
    exact div_ne_zero this (by exact_mod_cast n.factorial_ne_zero)
  simp only [coeff_eq_iteratedDeriv hg hR, mul_eq_zero, hc, false_or]

end TDLean.Spectral.CDerivCoeff
