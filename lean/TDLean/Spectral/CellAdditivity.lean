/-
  TDLean.Spectral.CellAdditivity

  ORACLE: spectral-theory/CellAdditivity.v

  WHAT THE ROCQ FILE PROVES. Finite additivity of the complex integral of a continuous `K`
  over a partition: `∫_{p 0}^{p (J+1)} K = Σ_{k ≤ J} ∫_{p k}^{p (k+1)} K` for any breakpoints
  `p` (`Cintf_partition`, by `Cintf_additive`), instantiated at `p n = log (n+1)`
  (`logpart_additive`, from `0 = log 1`) and at `p n = n + 1` (`upart_additive`, from `1`);
  and the definition `step_transform J K := Σ_{k ≤ J} cell_contrib (k+1) K` with its
  unfolding step (`step_transform_S`).

  TRANSCRIPTION (DICTIONARY). `Cintf K HK a b` is `∫ t in a..b, K t` with `Continuous K`
  (`CIntegral2.Cintf_eq`); `Cpsum a J` is `∑ k ∈ range (J+1), a k` (`CSeries.Cpsum_eq`);
  `ln (INR (S n))` is `Real.log (n+1)`; `cell_contrib` is PiecewiseTransform's (no witness).

  MATHLIB IDENTIFICATIONS. `Cintf_partition` is
  `intervalIntegral.sum_integral_adjacent_intervals`. Beyond Rocq, the identity the Rocq
  comment above `step_transform` asserts but does not prove:
  `step_transform J K = ∫₀^{log (J+2)} ψ(eᵗ) K(t) dt` (`step_transform_eq_integral`, from
  `PiecewiseTransform.transform_eq_sum_cell_contrib`, ψ = `TDLean.PNT.psi`).

  FINDINGS. All true as stated. `Cintf_partition` and its instances need only interval
  integrability on each cell, not continuity (`Cintf_partition_of_intervalIntegrable`).
  "Newman A3" names an intended use; nothing here concerns ζ.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PiecewiseTransform
import TDLean.Spectral.CSeries

namespace TDLean.Spectral.CellAdditivity

open Finset MeasureTheory TDLean.Spectral.PiecewiseTransform TDLean.Spectral.ChebyshevPsiR

/-- Partition additivity for any `K` integrable on each cell. -/
theorem Cintf_partition_of_intervalIntegrable (K : ℝ → ℂ) (p : ℕ → ℝ) (J : ℕ)
    (hK : ∀ k < J + 1, IntervalIntegrable K volume (p k) (p (k + 1))) :
    ∫ t in p 0..p (J + 1), K t = ∑ k ∈ range (J + 1), ∫ t in p k..p (k + 1), K t :=
  (intervalIntegral.sum_integral_adjacent_intervals hK).symm

/-- ORACLE: spectral-theory/CellAdditivity.v : Cintf_partition. -/
theorem Cintf_partition (K : ℝ → ℂ) (HK : Continuous K) (p : ℕ → ℝ) (J : ℕ) :
    ∫ t in p 0..p (J + 1), K t = ∑ k ∈ range (J + 1), ∫ t in p k..p (k + 1), K t :=
  Cintf_partition_of_intervalIntegrable K p J fun _ _ => HK.intervalIntegrable _ _

/-- ORACLE: spectral-theory/CellAdditivity.v : logpart_additive. -/
theorem logpart_additive (K : ℝ → ℂ) (HK : Continuous K) (J : ℕ) :
    ∫ t in (0 : ℝ)..Real.log ((J + 2 : ℕ) : ℝ), K t =
      ∑ k ∈ range (J + 1),
        ∫ t in Real.log ((k + 1 : ℕ) : ℝ)..Real.log ((k + 2 : ℕ) : ℝ), K t := by
  have h := Cintf_partition K HK (fun n => Real.log ((n + 1 : ℕ) : ℝ)) J
  simpa [add_assoc, one_add_one_eq_two] using h

/-- ORACLE: spectral-theory/CellAdditivity.v : upart_additive. -/
theorem upart_additive (K : ℝ → ℂ) (HK : Continuous K) (J : ℕ) :
    ∫ t in (1 : ℝ)..((J + 2 : ℕ) : ℝ), K t =
      ∑ k ∈ range (J + 1), ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), K t := by
  have h := Cintf_partition K HK (fun n => ((n + 1 : ℕ) : ℝ)) J
  simpa [add_assoc, one_add_one_eq_two] using h

/-- ORACLE: spectral-theory/CellAdditivity.v : step_transform. `Σ_{k ≤ J} cell_contrib (k+1) K`
(the continuity witness of Rocq's `cell_contrib` is dropped, as in PiecewiseTransform). -/
noncomputable def step_transform (J : ℕ) (K : ℝ → ℂ) : ℂ :=
  ∑ k ∈ range (J + 1), cell_contrib (k + 1) K

/-- ORACLE: spectral-theory/CellAdditivity.v : step_transform_S. -/
theorem step_transform_S (J : ℕ) (K : ℝ → ℂ) :
    step_transform (J + 1) K = step_transform J K + cell_contrib (J + 2) K := by
  rw [step_transform, sum_range_succ]; rfl

/-- Beyond Rocq (its comment's claim): the truncated step transform is the integral
`∫₀^{log (J+2)} ψ(eᵗ) K(t) dt`, for continuous `K`. -/
theorem step_transform_eq_integral (J : ℕ) (K : ℝ → ℂ) (hK : Continuous K) :
    step_transform J K =
      ∫ t in (0 : ℝ)..Real.log ((J + 2 : ℕ) : ℝ), (psiR (Real.exp t) : ℂ) * K t := by
  rw [transform_eq_sum_cell_contrib K hK (J + 2) (by omega), step_transform,
    sum_Ico_eq_sum_range]
  simp only [show J + 2 - 1 = J + 1 by omega, add_comm 1]

end TDLean.Spectral.CellAdditivity
