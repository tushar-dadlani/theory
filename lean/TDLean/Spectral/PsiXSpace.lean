/-
  TDLean.Spectral.PsiXSpace

  ORACLE: spectral-theory/PsiXSpace.v

  What is proved. `ThetaTailSharp.Psi_sharp`'s upper bound carries the factor
  `1/(1 − e^{−πu})`; for `u ≥ 1` it is replaced by the constant `2`:
    `e^{−πu} + e^{−4πu} ≤ ψ(u) ≤ e^{−πu} + e^{−4πu} + 2e^{−9πu}`  (`Psi_simple`),
  and the same at `u = e^x`, `x ≥ 0` (`Psi_xspace`). The chain: `e ≥ 2` (`exp_ge_2`),
  `e³ ≥ 8` (`exp_3_ge_8`), `π ≥ 3` (via `CertifiedPi.PI_lower`), so `e^{−πu} ≤ 1/8`
  (`exp_neg_pi_small`). All 5 Rocq results are ported with their names.

  Transcription. `Psi` is `RiemannPsi.Psi` (`ψ(t) = Σ_{n≥1} e^{−πn²t}`, equal to the
  repository's `TDLean.FE.psiNat`, `RiemannPsi.Psi_eq_psiNat`); `PI` is `Real.pi`.

  Beyond Rocq. `Psi_xspace_abs`: the remainder form `|ψ(e^x) − e^{−πe^x} − e^{−4πe^x}| ≤
  2e^{−9πe^x}`, and `Psi_xspace_psiNat`, the lower bound stated for `TDLean.FE.psiNat`.

  Findings. All true as stated, none vacuous. The header's numerics (relative enclosure
  `~1e-11`, the "sign change" of stage 4c) are commentary: the file bounds `ψ` only.
  Axioms: the standard three.
-/
import TDLean.Spectral.ThetaTailSharp
import TDLean.Spectral.CertifiedPi

namespace TDLean.Spectral.PsiXSpace

open Real TDLean.Spectral.RiemannPsi

/-- ORACLE: spectral-theory/PsiXSpace.v : exp_ge_2. -/
theorem exp_ge_2 : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- ORACLE: spectral-theory/PsiXSpace.v : exp_3_ge_8. -/
theorem exp_3_ge_8 : (8 : ℝ) ≤ Real.exp 3 := by
  have h : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have := exp_ge_2
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) this 3]

/-- ORACLE: spectral-theory/PsiXSpace.v : exp_neg_pi_small. `e^{−πu} ≤ 1/8` for `u ≥ 1`. -/
theorem exp_neg_pi_small (u : ℝ) (Hu : 1 ≤ u) : Real.exp (-(π * u)) ≤ 8⁻¹ := by
  have HPI : (3 : ℝ) ≤ π := by linarith [CertifiedPi.PI_lower]
  have Hle : -(π * u) ≤ -3 := by nlinarith
  refine (Real.exp_le_exp.2 Hle).trans ?_
  rw [Real.exp_neg]
  exact inv_anti₀ (by norm_num) exp_3_ge_8

/-- ORACLE: spectral-theory/PsiXSpace.v : Psi_simple.
`e^{−πu} + e^{−4πu} ≤ ψ(u) ≤ e^{−πu} + e^{−4πu} + 2e^{−9πu}` for `u ≥ 1`. -/
theorem Psi_simple (u : ℝ) (Hu : 1 ≤ u) :
    Real.exp (-(π * u)) + Real.exp (-(π * 4 * u)) ≤ Psi u ∧
      Psi u ≤ Real.exp (-(π * u)) + Real.exp (-(π * 4 * u)) +
        2 * Real.exp (-(9 * (π * u))) := by
  obtain ⟨hlo, hhi⟩ := ThetaTailSharp.Psi_sharp u (by linarith)
  refine ⟨hlo, hhi.trans ?_⟩
  have hsm := exp_neg_pi_small u Hu
  have hden : 0 < 1 - Real.exp (-(π * u)) := by linarith
  have hnum := Real.exp_pos (-(9 * (π * u)))
  have : Real.exp (-(9 * (π * u))) / (1 - Real.exp (-(π * u))) ≤
      2 * Real.exp (-(9 * (π * u))) := by
    rw [div_le_iff₀ hden]; nlinarith
  linarith

/-- ORACLE: spectral-theory/PsiXSpace.v : Psi_xspace. `Psi_simple` at `u = e^x`, `x ≥ 0`. -/
theorem Psi_xspace (x : ℝ) (Hx : 0 ≤ x) :
    Real.exp (-(π * Real.exp x)) + Real.exp (-(π * 4 * Real.exp x)) ≤ Psi (Real.exp x) ∧
      Psi (Real.exp x) ≤ Real.exp (-(π * Real.exp x)) + Real.exp (-(π * 4 * Real.exp x)) +
        2 * Real.exp (-(9 * (π * Real.exp x))) :=
  Psi_simple _ (Real.one_le_exp Hx)

/-! ## Beyond Rocq -/

/-- Remainder form: `|ψ(e^x) − e^{−πe^x} − e^{−4πe^x}| ≤ 2e^{−9πe^x}` for `x ≥ 0`. -/
theorem Psi_xspace_abs (x : ℝ) (Hx : 0 ≤ x) :
    |Psi (Real.exp x) - Real.exp (-(π * Real.exp x)) - Real.exp (-(π * 4 * Real.exp x))| ≤
      2 * Real.exp (-(9 * (π * Real.exp x))) := by
  obtain ⟨h1, h2⟩ := Psi_xspace x Hx
  rw [abs_of_nonneg (by linarith)]; linarith

/-- The same enclosure for the repository's `TDLean.FE.psiNat` (real part; it is real). -/
theorem Psi_xspace_psiNat (x : ℝ) (Hx : 0 ≤ x) :
    TDLean.FE.psiNat (Real.exp x) = ((Psi (Real.exp x) : ℝ) : ℂ) ∧
      Real.exp (-(π * Real.exp x)) + Real.exp (-(π * 4 * Real.exp x)) ≤ Psi (Real.exp x) :=
  ⟨(Psi_eq_psiNat _).symm, (Psi_xspace x Hx).1⟩

end TDLean.Spectral.PsiXSpace
