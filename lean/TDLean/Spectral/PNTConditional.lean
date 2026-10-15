/-
  TDLean.Spectral.PNTConditional

  ORACLE: spectral-theory/PNTConditional.v

  WHAT THE ROCQ FILE PROVES. The prime number theorem `π(N)/(N/ln N) → 1` *conditional* on
  `θ(N)/N → 1` (`pi_asymp_of_theta`, squeezing `ThetaPiBound.pi_lower_of_theta` and
  `PiUpperAssembly.pi_upper_of_theta` at `ε/2`), and conditional on `ψ(N)/N → 1`
  (`pi_asymp_of_psi`, via `ThetaLimit.theta_asymp_of_psi`). Both Rocq theorems are ported
  with their names, in the `Tendsto` form of Rocq's `Un_cv` (exact: `CoqReals.Un_cv_iff`; the
  literal `Un_cv` forms are `pi_asymp_of_theta_coq`, `pi_asymp_of_psi_coq`).

  THE HYPOTHESES ARE THEOREMS HERE. The repository proves PNT unconditionally
  (`TDLean.PNT.tendsto_psi`, `tendsto_theta`, `tendsto_piCount`); `ThetaLimit.psi_asymp` is
  `ψ(N)/N → 1` along the integers. So `pi_asymp` is the prime number theorem
  `π(N)/(N/ln N) → 1` with no hypothesis, and `pi_asymp_PNT` states it for the repository's
  real-variable `TDLean.PNT.piCount` (the Rocq `pi_count` agrees at integers,
  `PrimePowerReindex.pi_count_eq_piCount`). `pi_asymp_eq_piCount_mul_log` identifies the
  Rocq ratio with `π(N)·ln N/N`, the form of `TDLean.PNT.tendsto_piCount` (which is the
  real-variable strengthening of this file, built independently in `TDLean.PNT.PiCount`).

  FINDINGS. Both true as stated, none vacuous. The header's "conditional on ψ ~ x, the single
  remaining input being the Erdős–Selberg argument" is out of date for this repository: the
  input is discharged (here by `TDLean.PNT`'s analytic proof, not Erdős–Selberg).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ThetaPiBound
import TDLean.Spectral.PiUpperAssembly
import TDLean.Spectral.ThetaLimit

namespace TDLean.Spectral.PNTConditional

open Filter Topology
open TDLean.Spectral.Chebyshev (psi)
open TDLean.Spectral.ChebyshevPrime (theta)
open TDLean.Spectral.PrimePowerReindex (pi_count pi_count_eq_piCount)

/-- ORACLE: spectral-theory/PNTConditional.v : pi_asymp_of_theta.
If `θ(N)/N → 1` then `π(N)/(N/ln N) → 1`. -/
theorem pi_asymp_of_theta (Hth : Tendsto (fun N : ℕ => theta N / N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => pi_count N / (N / Real.log N)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨Nlo, Hlo⟩ := ThetaPiBound.pi_lower_of_theta Hth (eps / 2) (by linarith)
  obtain ⟨Nhi, Hhi⟩ := PiUpperAssembly.pi_upper_of_theta Hth (eps / 2) (by linarith)
  refine ⟨max (max Nlo Nhi) 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hlo := Hlo N (le_trans (le_max_left _ _) (le_of_max_le_left hN))
  have hhi := Hhi N (le_trans (le_max_right _ _) (le_of_max_le_left hN))
  have hln := ChebyshevPrime.ln_INR_pos N hN2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpos : 0 < (N : ℝ) / Real.log N := div_pos hNpos hln
  have h1 : 1 - eps / 2 ≤ pi_count N / (N / Real.log N) := by rwa [le_div_iff₀ hpos]
  have h2 : pi_count N / (N / Real.log N) ≤ 1 + eps / 2 := by rwa [div_le_iff₀ hpos]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- ORACLE: spectral-theory/PNTConditional.v : pi_asymp_of_psi.
If `ψ(N)/N → 1` then `π(N)/(N/ln N) → 1`. -/
theorem pi_asymp_of_psi (Hpsi : Tendsto (fun N : ℕ => psi N / N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => pi_count N / (N / Real.log N)) atTop (𝓝 1) :=
  pi_asymp_of_theta (ThetaLimit.theta_asymp_of_psi Hpsi)

/-- `pi_asymp_of_theta` with Rocq's literal `Un_cv`. -/
theorem pi_asymp_of_theta_coq (Hth : CoqReals.Un_cv (fun N => theta N / N) 1) :
    CoqReals.Un_cv (fun N => pi_count N / (N / Real.log N)) 1 :=
  (CoqReals.Un_cv_iff _ _).2 (pi_asymp_of_theta ((CoqReals.Un_cv_iff _ _).1 Hth))

/-- `pi_asymp_of_psi` with Rocq's literal `Un_cv`. -/
theorem pi_asymp_of_psi_coq (Hpsi : CoqReals.Un_cv (fun N => psi N / N) 1) :
    CoqReals.Un_cv (fun N => pi_count N / (N / Real.log N)) 1 :=
  (CoqReals.Un_cv_iff _ _).2 (pi_asymp_of_psi ((CoqReals.Un_cv_iff _ _).1 Hpsi))

/-! ## Beyond Rocq: the hypothesis is discharged -/

/-- **The prime number theorem**, unconditionally: `π(N)/(N/ln N) → 1` (the hypothesis
`ψ(N)/N → 1` of `pi_asymp_of_psi` is `ThetaLimit.psi_asymp`, from `TDLean.PNT.tendsto_psi`). -/
theorem pi_asymp : Tendsto (fun N : ℕ => pi_count N / (N / Real.log N)) atTop (𝓝 1) :=
  pi_asymp_of_psi ThetaLimit.psi_asymp

/-- `pi_asymp` with Rocq's literal `Un_cv`. -/
theorem pi_asymp_coq : CoqReals.Un_cv (fun N => pi_count N / (N / Real.log N)) 1 :=
  (CoqReals.Un_cv_iff _ _).2 pi_asymp

/-- The Rocq ratio is `π(N)·ln N/N` (the form of `TDLean.PNT.tendsto_piCount`), every `N`. -/
theorem pi_asymp_eq_piCount_mul_log (N : ℕ) :
    pi_count N / (N / Real.log N) = TDLean.PNT.piCount N * Real.log N / N := by
  rw [pi_count_eq_piCount, div_div_eq_mul_div]

/-- `pi_asymp` for the repository's `TDLean.PNT.piCount` at integers. -/
theorem pi_asymp_PNT :
    Tendsto (fun N : ℕ => TDLean.PNT.piCount N / (N / Real.log N)) atTop (𝓝 1) := by
  simpa [pi_count_eq_piCount] using pi_asymp

end TDLean.Spectral.PNTConditional
