/-
  TDLean.Spectral.XiHadamardUncond

  ORACLE: spectral-theory/XiHadamardUncond.v

  WHAT THE ROCQ FILE PROVES.
  * `enum_Hlow`: every term of a `ZeroEnum` has modulus `≥ 1` (`XiHlow.xi_zero_mod_ge1` via
    `XiZeroModulus.enum_term_is_zero`); `enumG_Hlow`, the same for `ZeroEnumG`;
  * `xi_hadamard_unconditional`: the Hadamard factorisation of `ξ = XiC` with no hypotheses,
      `∃ ρ Gseq (HZ : ZeroEnumG ρ Gseq) (Hl : ∀ n, 1 ≤ ‖ρₙ‖) A b, A ≠ 0 ∧
         ∀ z, ξ z = A · e^{bz} · Pinf ρ Gseq HZ Hl z`,
    where `Pinf z = lim_N ∏_{n ≤ N} (1 − z/ρₙ) e^{z/ρₙ}`; the witnesses are
    `XiGreedyEnum.xi_zero_enumG_exists` and `enumG_Hlow`, the identity is
    `XiSubQuadLog.xi_hadamard_final`.
  All 3 results are ported with their names. (`enum_Hlow` duplicates
  `XiZeroModulus.enum_Hlow`, which carries no ORACLE line for this file.)

  BEYOND ROCQ. `xi_hadamard_unconditional_strong`: the same, with the enumeration the greedy
  one (`grho`), onto the zero set, every zero listed exactly `Mult` times in each disc, and
  `Pinf = hadProd ρ` (mathlib `tprod`); `xi_hadamard_unconditional_FE`: the statement for the
  repository's `ξ`, `TDLean.FE.xi` (`RiemannXiEntire.XiC_eq_xi`), whose zeros off `{0, 1}` are
  exactly those of `TDLean.FE.completedZeta` (`XiC_eq_zero_iff`).

  FINDINGS. True as stated. Not new mathematics for Lean: `XiProdFactor.xi_hadamard` (on any
  `ZeroEnum`) and `XiProdFactor.xi_hadamard_exists` already proved Hadamard's factorisation
  of this `ξ` by a different route (splitting the zeros at `2R`, no minimum-modulus circle);
  this file reaches it along the Rocq chain
  (`XiHadamardGlue` → `XiHDiskBound` → `XiSubQuadLog` → `XiHadamardOrderOne`).
  Nothing here concerns where the zeros lie. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiSubQuadLog
import TDLean.Spectral.XiEnumOnto
import TDLean.Spectral.XiZeroModulus
import TDLean.Spectral.XiProdFactor

namespace TDLean.Spectral.XiHadamardUncond

open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.XiZeroEnum (ZeroEnum takeN)
open TDLean.Spectral.XiHadamardProd (hadProd)
open TDLean.Spectral.XiHcof (ZeroEnumG ZeroEnumG_ZeroEnum)
open TDLean.Spectral.XiHadamardLocal (Pinf Pinf_eq_hadProd)
open TDLean.Spectral.XiMultiplicity (Mult)
open TDLean.Spectral.XiGreedyEnum (grho)

/-- ORACLE: spectral-theory/XiHadamardUncond.v : enum_Hlow. -/
theorem enum_Hlow (rho : ℕ → ℂ) (He : ZeroEnum rho) (n : ℕ) : 1 ≤ ‖rho n‖ :=
  XiHlow.xi_zero_mod_ge1 _ (XiZeroModulus.enum_term_is_zero rho He n)

/-- ORACLE: spectral-theory/XiHadamardUncond.v : enumG_Hlow. -/
theorem enumG_Hlow (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (HG : ZeroEnumG rho Gseq) (n : ℕ) :
    1 ≤ ‖rho n‖ :=
  enum_Hlow rho (ZeroEnumG_ZeroEnum rho Gseq HG) n

/-- ORACLE: spectral-theory/XiHadamardUncond.v : xi_hadamard_unconditional.
**Hadamard's factorisation of `ξ`, with no hypotheses**:
`ξ z = A · e^{bz} · ∏ₙ (1 − z/ρₙ) e^{z/ρₙ}`, `A ≠ 0`. -/
theorem xi_hadamard_unconditional :
    ∃ (rho : ℕ → ℂ) (Gseq : ℕ → ℂ → ℂ) (HZ : ZeroEnumG rho Gseq) (Hl : ∀ n, 1 ≤ ‖rho n‖)
      (A b : ℂ), A ≠ 0 ∧ ∀ z, XiC z = A * Complex.exp (b * z) * Pinf rho Gseq HZ Hl z := by
  obtain ⟨rho, Gseq, HZ⟩ := XiGreedyEnum.xi_zero_enumG_exists
  obtain ⟨A, b, hA, hid⟩ :=
    XiSubQuadLog.xi_hadamard_final rho Gseq HZ (enumG_Hlow rho Gseq HZ)
  exact ⟨rho, Gseq, HZ, enumG_Hlow rho Gseq HZ, A, b, hA, hid⟩

/-! ## Beyond Rocq -/

/-- **The unconditional factorisation, with the enumeration made explicit**: along the greedy
enumeration `grho` (every zero of `ξ` listed, each exactly `Mult` times in every disc),
`ξ z = A e^{bz} · hadProd grho z`, `A ≠ 0`. -/
theorem xi_hadamard_unconditional_strong :
    (∀ n, XiC (grho n) = 0) ∧ (∀ z, XiC z = 0 ↔ ∃ n, grho n = z) ∧
      (∀ R : ℝ, 0 < R → ∃ N, ∀ z, ‖z‖ < R → XiC z = 0 → (takeN grho N).count z = Mult z) ∧
      ∃ A b : ℂ, A ≠ 0 ∧ ∀ z, XiC z = A * Complex.exp (b * z) * hadProd grho z := by
  obtain ⟨Gseq, HZ⟩ := XiGseqSkolem.ZeroEnum_to_ZeroEnumG grho XiGreedyEnum.xi_zero_enum
  obtain ⟨A, b, hA, hid⟩ :=
    XiSubQuadLog.xi_hadamard_final grho Gseq HZ (enumG_Hlow grho Gseq HZ)
  refine ⟨XiGreedyEnum.cond_i, fun z => ⟨fun hz => ?_, ?_⟩, XiGreedyEnum.cond_iv,
    A, b, hA, fun z => by rw [hid z, Pinf_eq_hadProd]⟩
  · obtain ⟨n, hn⟩ := XiEnumOnto.grho_onto z hz
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩; exact XiGreedyEnum.cond_i n

/-- **For the repository's `ξ`** (`TDLean.FE.xi`, the completed zeta times `s(s−1)/2`):
`ξ s = A e^{bs} · hadProd grho s` with `A ≠ 0`, the zeros of `ξ` exactly the `grho n`. -/
theorem xi_hadamard_unconditional_FE :
    (∀ z, TDLean.FE.xi z = 0 ↔ ∃ n, grho n = z) ∧
      ∃ A b : ℂ, A ≠ 0 ∧ ∀ z, TDLean.FE.xi z = A * Complex.exp (b * z) * hadProd grho z := by
  obtain ⟨-, hiff, -, A, b, hA, hid⟩ := xi_hadamard_unconditional_strong
  rw [← RiemannXiEntire.XiC_eq_xi]
  exact ⟨hiff, A, b, hA, hid⟩

end TDLean.Spectral.XiHadamardUncond
