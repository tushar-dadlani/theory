/-
  TDLean.Spectral.MellinHead

  ORACLE: spectral-theory/MellinHead.v

  What is proved. The head integral of Riemann's Mellin argument, already folded onto
  `[1, ∞)`: with the clamped kernel `hker s u = ψ(1/max 1 u) · (max 1 u)^{−s/2−1}`
  (continuous on `ℝ`: `cont_hker`, `hker_int`), the theta transformation `RiemannPsi.Psi_FE`
  expands it pointwise on `[1, ∞)` (`hker_eq_expand`) as
    `wker (1−s) u + ½ u^{−(s+1)/2} − ½ u^{−s/2−1}`,
  and integrating term by term (`MellinTail.T_spec`, `MellinElem.eker_improper`) gives, for
  real `s > 1`,
    `∫₁^∞ ψ(1/u) u^{−s/2−1} du = Hu s := T(1−s) − 1/s + 1/(s−1)`   (`Hu_spec`).
  All 4 Rocq results (and the definitions `hker`, `Hu`) are ported with their names.

  Transcription. `ImproperCv1` is `ImproperCv1.ImproperCv1` (the limit of `∫₁^A`, exact
  bridge `ImproperCv1_iff`); Rocq's `Riemann_integrable` witness is interval integrability;
  `Rpower` is `rpow` (exact on the positive base `max 1 u`); `/ x` is `x⁻¹`.

  mathlib / repository identifications (beyond Rocq).
  * `Hu_eq_integral_Ioi`: `Hu s` is the Lebesgue integral `∫_{(1,∞)} hker s` (`s > 1`).
  * `Hu_eq_head`: unfolding `u = 1/t`, `Hu s = ∫₀¹ t^{s/2−1} ψ(t) dt` — the head half of the
    Mellin transform of `ψ`, the change of variable Rocq never performs
    (`TDLean.FE.integral_Ioo_eq_integral_Ioi_inv`).
  * `T_add_Hu`: `T s + Hu s = TDLean.FE.completedZeta s` for **every** real `s` (both sides
    use `x/0 = 0` at `s ∈ {0, 1}`), and so (`T_add_Hu_eq_zeta`) for `s > 1` it is
    `π^{−s/2} Γ(s/2) ζ(s)` (`TDLean.FE.completedZeta_eq`).

  Findings. All true as stated, none vacuous; "the sole place theta_transform is consumed"
  is accurate (via `Psi_FE`). Axioms: the standard three.
-/
import TDLean.Spectral.MellinTail
import TDLean.FE.Mellin.FunctionalEquation

namespace TDLean.Spectral.MellinHead

open Real Filter Topology MeasureTheory Set
open TDLean.Spectral.ImproperCv1 (ImproperCv1 ImproperCv1_iff)
open TDLean.Spectral.MellinElem (clamp clamp_ge1 clamp_pos clamp_id cont_clamp eker eker_pos
  cont_eker eker_int)
open TDLean.Spectral.MellinTail (wker cont_wker wker_int T T_spec)
open TDLean.Spectral.RiemannPsi (Psi Psi_nonneg Psi_FE)

/-- ORACLE (definition): spectral-theory/MellinHead.v : hker.
The clamped head integrand `ψ(1/max 1 u) · (max 1 u)^{−s/2−1}`. -/
noncomputable def hker (s u : ℝ) : ℝ := Psi (clamp u)⁻¹ * clamp u ^ (-(s / 2) - 1)

/-- ORACLE: spectral-theory/MellinHead.v : cont_hker. -/
theorem cont_hker (s : ℝ) : Continuous (hker s) := by
  have h1 : Continuous fun u => (clamp u)⁻¹ := cont_clamp.inv₀ fun u => (clamp_pos u).ne'
  exact (RiemannPsiCont.Psi_continuousOn.comp_continuous h1
    fun u => mem_Ioi.2 (inv_pos.2 (clamp_pos u))).mul (cont_eker (-(s / 2) - 1))

/-- ORACLE: spectral-theory/MellinHead.v : hker_int.
(Rocq: Riemann integrable on every interval; here interval integrability.) -/
theorem hker_int (s x y : ℝ) : IntervalIntegrable (hker s) volume x y :=
  (cont_hker s).intervalIntegrable x y

/-- ORACLE: spectral-theory/MellinHead.v : hker_eq_expand.
On `[1, ∞)`, `hker s = wker (1−s) + ½ eker (−(s+1)/2) − ½ eker (−s/2−1)` (by `Psi_FE`). -/
theorem hker_eq_expand (s u : ℝ) (Hu : 1 ≤ u) :
    hker s u = wker (1 - s) u + (1 / 2) * eker (-(s + 1) / 2) u
      + (-(1 / 2)) * eker (-(s / 2) - 1) u := by
  have Hu0 : 0 < u := by linarith
  have Hsqrt : Real.sqrt u * u ^ (-(s / 2) - 1) = u ^ (-(s + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Hu0]; congr 1; ring
  have Hwk : wker (1 - s) u = u ^ (-(s + 1) / 2) * Psi u := by
    rw [wker, clamp_id u Hu]; congr 2; ring
  rw [hker, eker, eker, clamp_id u Hu, Psi_FE u Hu0 (inv_pos.2 Hu0), Hwk, ← Hsqrt]
  ring

/-- ORACLE (definition): spectral-theory/MellinHead.v : Hu.
`T(1−s) − 1/s + 1/(s−1)`. -/
noncomputable def Hu (s : ℝ) : ℝ := T (1 - s) - s⁻¹ + (s - 1)⁻¹

/-- ORACLE: spectral-theory/MellinHead.v : Hu_spec.
For `s > 1`, `∫₁^∞ ψ(1/u) u^{−s/2−1} du = T(1−s) − 1/s + 1/(s−1)`. -/
theorem Hu_spec (s : ℝ) (Hs : 1 < s) : ImproperCv1 (hker s) (Hu s) := by
  set a1 := -(s / 2) - 1
  set a2 := -(s + 1) / 2
  have Ha1 : a1 < -1 := by simp only [a1]; linarith
  have Ha2 : a2 < -1 := by simp only [a2]; linarith
  have hT := (ImproperCv1_iff _ _).1 (T_spec (1 - s))
  have hE1 := (ImproperCv1_iff _ _).1 (MellinElem.eker_improper a1 Ha1)
  have hE2 := (ImproperCv1_iff _ _).1 (MellinElem.eker_improper a2 Ha2)
  have StepA := ImproperCv1.improper_linear _ _ (1 / 2) (wker_int (1 - s)) (eker_int a2) hT hE2
  have hA : ∀ x y, IntervalIntegrable (fun u => wker (1 - s) u + 1 / 2 * eker a2 u) volume x y :=
    fun x y => (wker_int (1 - s) x y).add ((eker_int a2 x y).const_mul _)
  have StepB := ImproperCv1.improper_linear _ _ (-(1 / 2)) hA (eker_int a1) StepA hE1
  have Hval : T (1 - s) + 1 / 2 * -(a2 + 1)⁻¹ + -(1 / 2) * -(a1 + 1)⁻¹ = Hu s := by
    have h1 : s - 1 ≠ 0 := by linarith
    have h0 : s ≠ 0 := by linarith
    have h2 : 1 - s ≠ 0 := by linarith
    have e1 : a1 + 1 = -(s / 2) := by simp only [a1]; ring
    have e2 : a2 + 1 = (1 - s) / 2 := by simp only [a2]; ring
    rw [e1, e2, Hu, inv_div, inv_neg, inv_div,
      show (s - 1)⁻¹ = -(1 - s)⁻¹ by rw [← inv_neg, neg_sub]]
    ring
  rw [ImproperCv1_iff, ← Hval]
  exact ImproperCv1.improper_ext _ _ (fun x hx => (hker_eq_expand s x hx).symm) StepB

/-! ## Beyond Rocq -/

/-- `Hu s` is the Lebesgue integral of `hker s` over `(1, ∞)` (for `s > 1`). -/
theorem Hu_eq_integral_Ioi (s : ℝ) (Hs : 1 < s) :
    IntegrableOn (hker s) (Ioi 1) ∧ ∫ x in Ioi (1 : ℝ), hker s x = Hu s :=
  (ImproperCv1.ImproperCv1_iff_integral_Ioi (hker_int s)
    (fun x _ => mul_nonneg (Psi_nonneg _) (Real.rpow_nonneg (clamp_pos x).le _)) _).1
    (Hu_spec s Hs)

/-- **The head half of the Mellin transform**: `Hu s = ∫₀¹ t^{s/2−1} ψ(t) dt` for `s > 1`,
with `ψ = TDLean.FE.psiTheta` (the change of variable `u = 1/t`). -/
theorem Hu_eq_head (s : ℝ) (Hs : 1 < s) :
    (Hu s : ℂ) = ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ ((s : ℂ) / 2 - 1) * TDLean.FE.psiTheta t := by
  rw [TDLean.FE.integral_Ioo_eq_integral_Ioi_inv, ← (Hu_eq_integral_Ioi s Hs).2,
    ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
  have hu0 : (0 : ℝ) ≤ u := by linarith
  rw [hker, clamp_id u hu1, Complex.ofReal_mul, Complex.ofReal_cpow hu0,
    RiemannPsi.Psi_eq_psiNat, TDLean.FE.psiTheta_eq_psiNat, one_div, mul_comm]
  push_cast; ring_nf

/-- **`T s + Hu s` is the repository's completed zeta**, for every real `s`. -/
theorem T_add_Hu (s : ℝ) : ((T s + Hu s : ℝ) : ℂ) = TDLean.FE.completedZeta s := by
  have hT : ∀ r : ℝ, (T r : ℂ) =
      ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ ((r : ℂ) / 2 - 1) * TDLean.FE.psiTheta u := fun r => by
    rw [MellinTail.T_eq_psiNat]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [TDLean.FE.psiTheta_eq_psiNat]
  have hsplit : (∫ u in Ioi (1 : ℝ), ((u : ℂ) ^ ((s : ℂ) / 2 - 1)
      + (u : ℂ) ^ ((1 - (s : ℂ)) / 2 - 1)) * TDLean.FE.psiTheta u)
      = (∫ u in Ioi (1 : ℝ), (u : ℂ) ^ ((s : ℂ) / 2 - 1) * TDLean.FE.psiTheta u)
        + ∫ u in Ioi (1 : ℝ), (u : ℂ) ^ ((1 - (s : ℂ)) / 2 - 1) * TDLean.FE.psiTheta u := by
    rw [← integral_add (TDLean.FE.integrableOn_cpow_mul_psiTheta _)
      (TDLean.FE.integrableOn_cpow_mul_psiTheta _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    ring
  rw [TDLean.FE.completedZeta, hsplit, Hu]
  push_cast
  rw [hT, hT]
  push_cast
  ring

/-- For `s > 1`, `T s + Hu s = π^{−s/2} Γ(s/2) ζ(s)`. -/
theorem T_add_Hu_eq_zeta (s : ℝ) (Hs : 1 < s) :
    ((T s + Hu s : ℝ) : ℂ) = ((π : ℝ) : ℂ) ^ (-(s : ℂ) / 2) * Complex.Gamma ((s : ℂ) / 2) *
      TDLean.Zeta.zetaSeries s := by
  rw [T_add_Hu, TDLean.FE.completedZeta_eq (by simpa using Hs)]

end TDLean.Spectral.MellinHead
