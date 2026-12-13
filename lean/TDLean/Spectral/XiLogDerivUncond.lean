/-
  TDLean.Spectral.XiLogDerivUncond

  ORACLE: spectral-theory/XiLogDerivUncond.v

  WHAT THE ROCQ FILE PROVES. `xi_logderiv_uncond`: there are an enumeration `ρ` (the greedy
  `XiGreedyEnum.grho`), a cofactor family `Gseq`, `HZ : ZeroEnumG ρ Gseq` and `Hl`, such that
  every `ρₙ` is a zero of `ξ = XiC`, every zero of `ξ` is some `ρₙ` (`XiEnumOnto.grho_onto`),
  and off the zeros `Σ_{n ≤ N} (1/(z − ρₙ) + 1/ρₙ) → ξ'/ξ (z) − Hglob'/Hglob (z)`
  (`XiLogDerivZeros.xi_logderiv_zeros`). Ported with its name.

  BEYOND ROCQ. `xi_logderiv_const`: the cofactor term is a CONSTANT. Since
  `Hglob = e^{A+Bz}` (`XiHadamardGlue.Hglob_eq_exp`), `Hglob'/Hglob = B`, so off the zeros
  `Σ_{n ≤ N} (1/(z − ρₙ) + 1/ρₙ) → ξ'(z)/ξ(z) − B` for one `B : ℂ`, with `ξ'` mathlib's `deriv`.

  FINDINGS. True as stated, none vacuous. As the Rocq header says, this is the zero side of an
  explicit formula only (no prime side, no test-function transform), and it says nothing about
  where the zeros lie. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiLogDerivZeros
import TDLean.Spectral.XiHadamardUncond

namespace TDLean.Spectral.XiLogDerivUncond

open Filter Topology
open TDLean.Spectral.CSeries (Cpsum)
open TDLean.Spectral.CSpecDet (lterm)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiHcof (ZeroEnumG)
open TDLean.Spectral.XiHadamardGlue (Hglob)
open TDLean.Spectral.CDerivGlobal (Fderiv)
open TDLean.Spectral.XiGreedyEnum (grho)

/-- ORACLE: spectral-theory/XiLogDerivUncond.v : xi_logderiv_uncond.
`ξ'/ξ` as a sum over the zeros, with no hypotheses left. -/
theorem xi_logderiv_uncond :
    ∃ (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (HZ : ZeroEnumG rho Gseq) (Hl : ∀ n, 1 ≤ ‖rho n‖),
      (∀ n, XiC (rho n) = 0) ∧ (∀ z, XiC z = 0 → ∃ n, z = rho n) ∧
      ∀ z, (∀ n, z ≠ rho n) → ∃ dxi, HasDerivAt XiC dxi z ∧
        Tendsto (Cpsum (lterm rho z)) atTop
          (𝓝 (dxi * (XiC z)⁻¹ - Fderiv (Hglob rho Gseq HZ Hl) z * (Hglob rho Gseq HZ Hl z)⁻¹)) := by
  obtain ⟨Gseq, HZ⟩ := XiGseqSkolem.ZeroEnum_to_ZeroEnumG grho XiGreedyEnum.xi_zero_enum
  exact ⟨grho, Gseq, HZ, XiHadamardUncond.enumG_Hlow grho Gseq HZ, XiEnumOnto.grho_zero,
    XiEnumOnto.grho_onto,
    XiLogDerivZeros.xi_logderiv_zeros grho Gseq HZ (XiHadamardUncond.enumG_Hlow grho Gseq HZ)⟩

/-! ## Beyond Rocq: the cofactor term is a constant -/

/-- **`ξ'/ξ (z) = B + Σₙ (1/(z − ρₙ) + 1/ρₙ)`** off the zeros, for the greedy enumeration of
the zeros of `ξ` and one constant `B`. -/
theorem xi_logderiv_const :
    (∀ z, XiC z = 0 ↔ ∃ n, grho n = z) ∧ ∃ B : ℂ, ∀ z, (∀ n, z ≠ grho n) →
      Tendsto (Cpsum (lterm grho z)) atTop (𝓝 (deriv XiC z / XiC z - B)) := by
  obtain ⟨Gseq, HZ⟩ := XiGseqSkolem.ZeroEnum_to_ZeroEnumG grho XiGreedyEnum.xi_zero_enum
  set Hl := XiHadamardUncond.enumG_Hlow grho Gseq HZ
  obtain ⟨A, B, -, hexp⟩ := XiHadamardGlue.Hglob_eq_exp grho Gseq HZ Hl
  have hHf : Hglob grho Gseq HZ Hl = fun z => Complex.exp (A + B * z) := funext hexp
  refine ⟨(XiHadamardUncond.xi_hadamard_unconditional_strong).2.1, B, fun z hz => ?_⟩
  obtain ⟨dxi, hdxi, hcv⟩ := XiLogDerivZeros.xi_logderiv_zeros grho Gseq HZ Hl z hz
  have hd : HasDerivAt (fun w => Complex.exp (A + B * w)) (Complex.exp (A + B * z) * B) z := by
    have := ((hasDerivAt_id z).const_mul B).const_add A
    simpa using this.cexp
  have hF : Fderiv (Hglob grho Gseq HZ Hl) z = Complex.exp (A + B * z) * B := by
    have h1 := XiHadamardOrderOne.Hgp_spec grho Gseq HZ Hl z
    rw [hHf] at h1 ⊢
    exact h1.unique hd
  rw [hdxi.deriv]
  convert hcv using 2
  rw [hF, hexp z]
  have := Complex.exp_ne_zero (A + B * z)
  field_simp

end TDLean.Spectral.XiLogDerivUncond
