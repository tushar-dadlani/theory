/-
  TDLean.Spectral.ThetaPiBound

  ORACLE: spectral-theory/ThetaPiBound.v

  WHAT IS PROVED. All three Rocq results: `θ(N) ≤ π(N) log N` for `N ≥ 2`
  (`theta_le_picount_lnN`, via `θ ≤ ψ ≤ π log N`), `θ(N)/log N ≤ π(N)`
  (`pi_count_ge_theta_div`), and the conditional lower half of the prime number theorem:
  if `θ(N)/N → 1` then for every `ε > 0`, eventually `(1 − ε) N / log N ≤ π(N)`
  (`pi_lower_of_theta`).

  REPOSITORY IDENTIFICATIONS. The hypothesis of `pi_lower_of_theta` is a theorem here:
  `theta_div_tendsto_one` is the repository's `TDLean.PNT.tendsto_theta` along the integers.
  So `pi_lower` is the lower half unconditionally, and the full prime number theorem
  `π(N) log N / N → 1` is `pi_count_tendsto` (from `TDLean.PNT.tendsto_piCount`, which
  `TDLean.PNT.PiCount` builds from `TDLean.PNT.theta_le_piCount_mul_log`, the real-variable
  form of `theta_le_picount_lnN`).

  FINDINGS. All true as stated, none vacuous; the hypothesis `θ ~ N` is discharged.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ChebyshevPrime
import TDLean.PNT.Transfer

namespace TDLean.Spectral.ThetaPiBound

open Filter Topology
open TDLean.Spectral.ChebyshevPrime (theta theta_le_psi theta_eq_PNT_theta ln_INR_pos)
open TDLean.Spectral.PrimePowerReindex (pi_count psi_le_picount_lnN pi_count_eq_piCount)

/-- ORACLE: spectral-theory/ThetaPiBound.v : theta_le_picount_lnN. `θ(N) ≤ π(N) log N`. -/
theorem theta_le_picount_lnN (N : ℕ) (hN : 2 ≤ N) : theta N ≤ pi_count N * Real.log N :=
  (theta_le_psi N).trans (psi_le_picount_lnN N hN)

/-- ORACLE: spectral-theory/ThetaPiBound.v : pi_count_ge_theta_div. -/
theorem pi_count_ge_theta_div (N : ℕ) (hN : 2 ≤ N) : theta N / Real.log N ≤ pi_count N := by
  rw [div_le_iff₀ (ln_INR_pos N hN)]; exact theta_le_picount_lnN N hN

/-- ORACLE: spectral-theory/ThetaPiBound.v : pi_lower_of_theta. If `θ(N)/N → 1`, then
eventually `(1 − ε) N / log N ≤ π(N)`. -/
theorem pi_lower_of_theta (Hth : Tendsto (fun N : ℕ => theta N / N) atTop (𝓝 1))
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → (1 - eps) * (N / Real.log N) ≤ pi_count N := by
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 Hth eps heps
  refine ⟨max N1 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hln := ln_INR_pos N hN2
  have h := hN1 N (le_of_max_le_left hN)
  rw [Real.dist_eq, abs_lt] at h
  have hth : (1 - eps) * N ≤ theta N := by
    have := h.1
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hn0] at this
    nlinarith
  calc (1 - eps) * (N / Real.log N) = (1 - eps) * N / Real.log N := by ring
    _ ≤ theta N / Real.log N := div_le_div_of_nonneg_right hth hln.le
    _ ≤ pi_count N := pi_count_ge_theta_div N hN2

/-- `θ(N)/N → 1`: the repository's PNT (`TDLean.PNT.tendsto_theta`) along the integers. -/
theorem theta_div_tendsto_one : Tendsto (fun N : ℕ => theta N / N) atTop (𝓝 1) := by
  refine (TDLean.PNT.tendsto_theta.comp tendsto_natCast_atTop_atTop).congr fun N => ?_
  simp [Function.comp, theta_eq_PNT_theta]

/-- **Lower half of PNT, unconditionally**: eventually `(1 − ε) N / log N ≤ π(N)`. -/
theorem pi_lower (eps : ℝ) (heps : 0 < eps) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → (1 - eps) * (N / Real.log N) ≤ pi_count N :=
  pi_lower_of_theta theta_div_tendsto_one eps heps

/-- The prime number theorem for `pi_count`: `π(N) log N / N → 1`. -/
theorem pi_count_tendsto :
    Tendsto (fun N : ℕ => pi_count N * Real.log N / N) atTop (𝓝 1) := by
  refine (TDLean.PNT.tendsto_piCount.comp tendsto_natCast_atTop_atTop).congr fun N => ?_
  simp [Function.comp, pi_count_eq_piCount]

end TDLean.Spectral.ThetaPiBound
