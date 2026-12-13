/-
  TDLean.Spectral.XiHadamardOrderOne

  ORACLE: spectral-theory/XiHadamardOrderOne.v

  WHAT THE ROCQ FILE PROVES. For the global cofactor `Hg = XiHadamardGlue.Hglob`:
  * `Hg_holo`, `Hg_ptc`; the derivative as a function `Hgp = CDerivGlobal.Fderiv Hg`,
    `Hgp_spec`, `Hgp_holo`; `Hlogd_cont` (the logarithmic derivative is `CcontC`);
  * `xi_hadamard_factor : SubQuadLog Hg → ∃ A b, A ≠ 0 ∧ ∀ z, ξ z = A e^{bz} · Pinf z`
    (`CBorelBound.order_one_step_uncond`).
  All 6 results are ported with their names (`Hgp` is the notation `Fderiv Hg` here too).
  The hypothesis `SubQuadLog Hg` is discharged in `XiSubQuadLog.xi_subquadlog`.

  FINDINGS. True as stated, none vacuous. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiHadamardGlue
import TDLean.Spectral.CBorelBound
import TDLean.Spectral.CDerivGlobal

namespace TDLean.Spectral.XiHadamardOrderOne

open TDLean.Spectral.CSegInt (CcontC CcontC_of_continuous)
open TDLean.Spectral.CZeroListFactor (ptcont ptcont_iff)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiHcof (ZeroEnumG)
open TDLean.Spectral.XiHadamardLocal (Pinf)
open TDLean.Spectral.XiHadamardGlue (Hglob Hglob_holo Hglob_ne0 Hglob_id Hglob_differentiable)
open TDLean.Spectral.CDerivGlobal (Fderiv)

section OrderOne

variable (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (HZ : ZeroEnumG rho Gseq) (Hlow : ∀ n, 1 ≤ ‖rho n‖)

/-- ORACLE: spectral-theory/XiHadamardOrderOne.v : Hg_holo. -/
theorem Hg_holo (z : ℂ) : ∃ d, HasDerivAt (Hglob rho Gseq HZ Hlow) d z :=
  Hglob_holo rho Gseq HZ Hlow z

/-- ORACLE: spectral-theory/XiHadamardOrderOne.v : Hg_ptc. -/
theorem Hg_ptc : ptcont (Hglob rho Gseq HZ Hlow) :=
  (ptcont_iff _).2 (Hglob_differentiable rho Gseq HZ Hlow).continuous

/-- ORACLE: spectral-theory/XiHadamardOrderOne.v : Hgp_spec. `Hg' = Fderiv Hg` everywhere. -/
theorem Hgp_spec (z : ℂ) :
    HasDerivAt (Hglob rho Gseq HZ Hlow) (Fderiv (Hglob rho Gseq HZ Hlow) z) z :=
  CDerivGlobal.Fderiv_spec (Hg_ptc rho Gseq HZ Hlow) (Hg_holo rho Gseq HZ Hlow) z

/-- ORACLE: spectral-theory/XiHadamardOrderOne.v : Hgp_holo. -/
theorem Hgp_holo (z : ℂ) : ∃ d, HasDerivAt (Fderiv (Hglob rho Gseq HZ Hlow)) d z :=
  CDerivGlobal.Fderiv_holo (Hg_ptc rho Gseq HZ Hlow) (Hg_holo rho Gseq HZ Hlow) z

/-- ORACLE: spectral-theory/XiHadamardOrderOne.v : Hlogd_cont. -/
theorem Hlogd_cont :
    CcontC fun w => Fderiv (Hglob rho Gseq HZ Hlow) w * (Hglob rho Gseq HZ Hlow w)⁻¹ := by
  apply CcontC_of_continuous
  have h1 : Continuous (Fderiv (Hglob rho Gseq HZ Hlow)) :=
    (CDerivGlobal.differentiable_Fderiv (Hglob_differentiable rho Gseq HZ Hlow)).continuous
  exact h1.mul ((Hglob_differentiable rho Gseq HZ Hlow).continuous.inv₀
    (Hglob_ne0 rho Gseq HZ Hlow))

/-- ORACLE: spectral-theory/XiHadamardOrderOne.v : xi_hadamard_factor.
Given `SubQuadLog Hg`: `ξ z = A e^{bz} · Pinf z` with `A ≠ 0`. -/
theorem xi_hadamard_factor (Hsq : COrderOne.SubQuadLog (Hglob rho Gseq HZ Hlow)) :
    ∃ A b : ℂ, A ≠ 0 ∧ ∀ z, XiC z = A * Complex.exp (b * z) * Pinf rho Gseq HZ Hlow z := by
  obtain ⟨A, b, hA, hform⟩ := CBorelBound.order_one_step_uncond _ _
    (Hgp_spec rho Gseq HZ Hlow) (Hgp_holo rho Gseq HZ Hlow) (Hglob_ne0 rho Gseq HZ Hlow)
    (Hlogd_cont rho Gseq HZ Hlow) Hsq
  exact ⟨A, b, hA, fun z => by rw [Hglob_id rho Gseq HZ Hlow z, hform z]⟩

end OrderOne

end TDLean.Spectral.XiHadamardOrderOne
