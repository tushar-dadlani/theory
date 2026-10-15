/-
  TDLean.Spectral.RiemannThetaFE

  ORACLE: spectral-theory/RiemannThetaFE.v

  WHAT THE ROCQ FILE PROVES. With `T` the θ-tail Mellin integral (`MellinTail.T`) it defines
    `J s := T s + T (1−s) − 1/s + 1/(s−1)`   (real `s`)
  and proves two identities of field algebra:
  * `J_symmetric`: `J s = J (1−s)` for `s ≠ 0, 1` — the `T`-part is symmetric by construction
    and the pole pair `−1/s + 1/(s−1)` is fixed by `s ↦ 1−s`;
  * `xi_eq_J`: `Hu s + T s = J s` for `s > 1`, by unfolding `MellinHead.Hu`.
  Both Rocq results and the definition `J` are ported with their names.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `J_eq_completedZeta`: `J s = TDLean.FE.completedZeta s` (`Λ`) for **every** real `s`
    (`MellinHead.T_add_Hu`), so for `s > 1` it is `π^{−s/2} Γ(s/2) ζ(s)` (`J_eq_zeta`).
  * `J_symmetric_completedZeta`: through that identification `J_symmetric` is the functional
    equation `Λ(1−s) = Λ(s)` on the real line (all of `ℂ`: `TDLean.FE.completedZeta_symm`).

  FINDINGS.
  * `J_symmetric` holds with no hypothesis (`J_symmetric_all`): with `0⁻¹ = 0` both sides at
    `s ∈ {0, 1}` equal `T 0 + T 1 − 1`. It is algebra in `T`: it says nothing about ζ until
    `J` is identified with `Λ` (the identification is the `MellinHead` theta transform work).
  * `xi_eq_J` is true by unfolding, for every real `s` (`xi_eq_J_all`); the hypothesis `s > 1`
    is unused. Its name is a misnomer: `Hu s + T s` is the completed zeta `Λ(s)`, not `ξ(s)`
    (`ξ = s(s−1)/2 · Λ`, `RiemannXiEntire`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MellinHead

namespace TDLean.Spectral.RiemannThetaFE

open Real
open TDLean.Spectral.MellinTail (T)
open TDLean.Spectral.MellinHead (Hu)

/-- ORACLE (definition): spectral-theory/RiemannThetaFE.v : J.
`T s + T (1−s) − 1/s + 1/(s−1)`. -/
noncomputable def J (s : ℝ) : ℝ := T s + T (1 - s) - s⁻¹ + (s - 1)⁻¹

/-- `J_symmetric` with no hypothesis (`0⁻¹ = 0`). -/
theorem J_symmetric_all (s : ℝ) : J s = J (1 - s) := by
  rw [J, J, show (1 : ℝ) - (1 - s) = s by ring, show (1 : ℝ) - s - 1 = -s by ring,
    show s - 1 = -(1 - s) by ring, inv_neg, inv_neg]
  ring

/-- ORACLE: spectral-theory/RiemannThetaFE.v : J_symmetric.
`J s = J (1−s)` (`s ≠ 0, 1`; the hypotheses are unnecessary, `J_symmetric_all`). -/
theorem J_symmetric (s : ℝ) (_Hs0 : s ≠ 0) (_Hs1 : s ≠ 1) : J s = J (1 - s) :=
  J_symmetric_all s

/-- `xi_eq_J` for every real `s`. -/
theorem xi_eq_J_all (s : ℝ) : Hu s + T s = J s := by
  rw [Hu, J]; ring

/-- ORACLE: spectral-theory/RiemannThetaFE.v : xi_eq_J.
`Hu s + T s = J s` for `s > 1` (true by unfolding for all `s`; `Hu s + T s` is `Λ(s)`). -/
theorem xi_eq_J (s : ℝ) (_Hs : 1 < s) : Hu s + T s = J s := xi_eq_J_all s

/-- **`J` is the completed zeta** `Λ = TDLean.FE.completedZeta` on the real line. -/
theorem J_eq_completedZeta (s : ℝ) : (J s : ℂ) = TDLean.FE.completedZeta s := by
  rw [← xi_eq_J_all, add_comm, MellinHead.T_add_Hu]

/-- For `s > 1`, `J s = π^{−s/2} Γ(s/2) ζ(s)`. -/
theorem J_eq_zeta (s : ℝ) (Hs : 1 < s) :
    (J s : ℂ) = ((π : ℝ) : ℂ) ^ (-(s : ℂ) / 2) * Complex.Gamma ((s : ℂ) / 2) *
      TDLean.Zeta.zetaSeries s := by
  rw [← xi_eq_J_all, add_comm, MellinHead.T_add_Hu_eq_zeta s Hs]

/-- `J_symmetric` transported to `Λ`: `Λ(1−s) = Λ(s)` for real `s` (the complex statement is
`TDLean.FE.completedZeta_symm`). -/
theorem J_symmetric_completedZeta (s : ℝ) :
    TDLean.FE.completedZeta (1 - (s : ℂ)) = TDLean.FE.completedZeta s := by
  rw [show (1 : ℂ) - s = ((1 - s : ℝ) : ℂ) by push_cast; rfl, ← J_eq_completedZeta,
    ← J_eq_completedZeta, ← J_symmetric_all]

end TDLean.Spectral.RiemannThetaFE
