import TDLean.Millennium.BSDLOneInt
import TDLean.Millennium.BSDTheta

/-!
# BSD-3: `L(y² = x³ − x, 1) = 2S > 0` (classical)

The entire continuation `Lcont` of `L(E, s)` (`BSDTheta`) is evaluated at the centre `s = 1`:

`Λ(1) = ∫₀^∞ φ = 2 ∫₁^∞ φ` (the functional equation `φ(1/x) = x² φ(x)`, `integral_split_feq`)
`= 2S/α` (termwise, `integral_Ioi_one_lattice`), and `Lcont(1) = Λ(1) · (2/√32) · π / Γ(1) = 2S`
since `(2/√32) π = α`. With the certificate `S_pos` this gives **`L(E, 1) ≠ 0`**: the analytic
rank of `y² = x³ − x` is `0`.

Since `Lcont` is entire, the value does not depend on the continuation: every entire `G`
agreeing with the L-series on `Re s > 3/2` has `G 1 = 2S` (identity theorem).
-/

namespace TDLean.Millennium.BSD.LOne

open Real Complex Filter Topology Asymptotics Set MeasureTheory

/-- The theta series `φ(t) = F(t/√32)` is the lattice series `Σ tc · e^{−α N t}`. -/
lemma hasSum_phi {t : ℝ} (ht : 0 < t) :
    HasSum (fun x => tc x * rexp (-α * nrm x * t)) (Theta.phi t) := by
  have h := Theta.hasSum_F (y := t / Real.sqrt 32) (div_pos ht Theta.sqrt32_pos)
  refine h.congr_fun fun x => ?_
  simp only [Theta.term, Theta.tc, Theta.nrm, tc, nrm, α]
  congr 2
  ring

lemma mellinConvergent_one : MellinConvergent Theta.phiC 1 :=
  mellinConvergent_of_isBigO_rpow (a := 2) (b := 0) Theta.phiC_int
    (Theta.phiC_of_real (Theta.phi_isBigO _)) (by norm_num)
    (Theta.phiC_of_real (Theta.phi_isBigO_zero _)) (by norm_num)

lemma integrableOn_phi : IntegrableOn Theta.phi (Ioi 0) := by
  have h := mellinConvergent_one
  unfold MellinConvergent at h
  have h' : IntegrableOn (fun t : ℝ => (Theta.phi t : ℂ)) (Ioi 0) := by
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [Theta.phiC]
  simpa using h'.re

/-- `Λ(1) = 2S/α`. -/
theorem Lambda_one : Theta.Lambda 1 = ((2 * (S / α) : ℝ) : ℂ) := by
  have h1 : Theta.Lambda 1 = ((∫ t in Ioi 0, Theta.phi t : ℝ) : ℂ) := by
    rw [Theta.Lambda, mellin, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [Theta.phiC]
  rw [h1, integral_split_feq integrableOn_phi (fun x hx => Theta.phi_feq hx),
    integral_Ioi_one_lattice (fun t ht => hasSum_phi ht)]

lemma cq_mul_pi : Theta.cq * π = α := by
  simp only [Theta.cq, α]; ring

/-- **`L(E, 1) = 2S`** for the continuation `Lcont` of `L(y² = x³ − x, s)`. -/
theorem Lcont_one : Theta.Lcont 1 = ((2 * S : ℝ) : ℂ) := by
  have hα : α ≠ 0 := alpha_pos.ne'
  rw [Theta.Lcont, Lambda_one, Complex.cpow_one, Complex.cpow_one, Complex.Gamma_one, inv_one,
    mul_one, mul_assoc, ← Complex.ofReal_mul, cq_mul_pi, ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- **`L(E, 1) ≠ 0`**. -/
theorem Lcont_one_ne_zero : Theta.Lcont 1 ≠ 0 := by
  rw [Lcont_one, Ne, Complex.ofReal_eq_zero]
  linarith [S_pos]

/-- **The analytic rank of `y² = x³ − x` is `0`**: `L(E, s)` does not vanish at `s = 1`. -/
theorem analyticOrderAt_Lcont_one : analyticOrderAt Theta.Lcont 1 = 0 :=
  analyticOrderAt_eq_zero.mpr (Or.inr Lcont_one_ne_zero)

/-- The value is intrinsic: every entire continuation of `L(E, s)` from `Re s > 3/2` takes the
value `2S > 0` at `s = 1`. -/
theorem L_W32_one {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGL : ∀ s : ℂ, 3 / 2 < s.re → G s = L CF.W32 s) : G 1 = ((2 * S : ℝ) : ℂ) ∧ 0 < S := by
  have hA : AnalyticOnNhd ℂ G univ := fun z _ => hG.analyticAt z
  have hB : AnalyticOnNhd ℂ Theta.Lcont univ := fun z _ => Theta.differentiable_Lcont.analyticAt z
  have hev : G =ᶠ[𝓝 (2 : ℂ)] Theta.Lcont := by
    have hU : {s : ℂ | 3 / 2 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hU] with s hs
    rw [hGL s hs, Theta.Lcont_eq hs]
  rw [hA.eq_of_eventuallyEq hB hev]
  exact ⟨Lcont_one, S_pos⟩

end TDLean.Millennium.BSD.LOne
