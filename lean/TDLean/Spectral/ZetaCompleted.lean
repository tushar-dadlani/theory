/-
  TDLean.Spectral.ZetaCompleted

  ORACLE: spectral-theory/ZetaCompleted.v

  WHAT THE ROCQ FILE PROVES. For real `s > 1`,
    `π^{−s/2} · Γ(s/2) · ζ(s) = J(s)`                         (`zeta_completed_eq_J`)
  with `Γ = GammaReal.Gam`, `ζ = Ell2ZetaCont.zeta_cont` and `J = RiemannThetaFE.J`. Route,
  kept here: per term `(π(k+1)²)^{−s/2} = π^{−s/2} (k+1)^{−s}` (`per_n_pow`), so
  `gnl s k + gtl s k = π^{−s/2} Γ(s/2) (k+1)^{−s}` (`per_n_val`, from
  `MellinKernel.mellin_scale`); the head and tail series (`MellinHeadSeries.head_series`,
  `MellinTailSeries.tail_series`) sum to `Hu s + T s = J s` (`RiemannThetaFE.xi_eq_J`); and
  `Σ_{k≤N} (k+1)^{−s} → zeta_cont s` (`zeta_hookup`). All 4 Rocq results are ported.

  TRANSCRIPTION. `Rpower x y` is `x ^ y` (`Real.rpow`, all bases here are positive);
  `INR (S k)` is `(k : ℝ) + 1`; `Un_cv` is `Tendsto`; the proof arguments of `Gam` and
  `zeta_cont` are dropped (the Lean functions take none); `Hs2 : 0 < s/2` is kept.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `zeta_completed_eq_Gamma_zetaSeries`: the same identity with mathlib's `Real.Gamma` and
    `Re ζ(s)` for the repository's Dirichlet series `TDLean.Zeta.zetaSeries`.
  * `zeta_completed_eq_completedZeta`: the left side is `Λ(s)` (`TDLean.FE.completedZeta`).
  * `zeta_completed_eq_J_one_sub`: with `RiemannThetaFE.J_symmetric_all` it is also `J(1−s)`.

  FINDINGS. True; nothing vacuous. The analytic content is the head and tail interchanges and
  the θ-transformation inside `MellinHead.Hu_spec`; `J s = J (1 − s)` itself is algebra on
  the definition of `J`. The Rocq statement is only for real `s > 1`; the complex identity
  `∫₀^∞ ψ(t) t^{s/2−1} dt = π^{−s/2}Γ(s/2)ζ(s)` (`Re s > 1`) is `TDLean.FE.mellin_psiTheta`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaReal
import TDLean.Spectral.MellinKernel
import TDLean.Spectral.MellinTail
import TDLean.Spectral.MellinHead
import TDLean.Spectral.RiemannThetaFE
import TDLean.Spectral.MellinTailSeries
import TDLean.Spectral.MellinHeadSeries
import TDLean.Spectral.ImproperCv1
import TDLean.Spectral.Ell2ZetaCont
import TDLean.Spectral.ZetaContinuation
import TDLean.Spectral.HagedornTransition

namespace TDLean.Spectral.ZetaCompleted

open Real Filter Topology Finset
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.MellinTail (T)
open TDLean.Spectral.MellinHead (Hu)
open TDLean.Spectral.MellinTailSeries (gtl tail_series PIn2_pos)
open TDLean.Spectral.MellinHeadSeries (gnl head_series)
open TDLean.Spectral.RiemannThetaFE (J)
open TDLean.Spectral.HagedornTransition (Zpart Zpart_cv)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-- ORACLE: spectral-theory/ZetaCompleted.v : per_n_pow.
`(π (k+1)²)^{−s/2} = π^{−s/2} · (k+1)^{−s}`. -/
theorem per_n_pow (s : ℝ) (k : ℕ) :
    (π * ((k : ℝ) + 1) ^ 2) ^ (-(s / 2)) = π ^ (-(s / 2)) * ((k : ℝ) + 1) ^ (-s) := by
  have hn : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [mul_rpow pi_pos.le (by positivity), ← rpow_natCast, ← rpow_mul hn.le]
  congr 2
  push_cast; ring

/-- ORACLE: spectral-theory/ZetaCompleted.v : per_n_val.
`gnl s k + gtl s k = π^{−s/2} · Γ(s/2) · (k+1)^{−s}` (the `k`-th Mellin term, `s > 0`). -/
theorem per_n_val (s : ℝ) (Hs2 : 0 < s / 2) (k : ℕ) :
    gnl s k + gtl s k = π ^ (-(s / 2)) * Gam (s / 2) * ((k : ℝ) + 1) ^ (-s) := by
  have Heq : gnl s k + gtl s k = GammaReal.mellin (s / 2) (π * ((k : ℝ) + 1) ^ 2) := rfl
  rw [Heq, MellinKernel.mellin_scale _ _ Hs2 (PIn2_pos k), per_n_pow]
  ring

/-- ORACLE: spectral-theory/ZetaCompleted.v : zeta_hookup.
For `s > 1`, `Σ_{k≤N} (k+1)^{−s} → zeta_cont s`. -/
theorem zeta_hookup (s : ℝ) (_Hs0 : 0 < s) (_Hs1 : s ≠ 1) (Hs : 1 < s) :
    Tendsto (Zpart s) atTop (𝓝 (zeta_cont s)) := by
  obtain ⟨Z, HZ⟩ := Zpart_cv s Hs
  have : Z = zeta_cont s :=
    tendsto_nhds_unique (ZetaContinuation.zeta_continuation_extends s Z Hs HZ)
      (Ell2ZetaCont.zeta_cont_series s (by linarith) Hs.ne')
  rw [← this]; exact HZ

/-- ORACLE: spectral-theory/ZetaCompleted.v : zeta_completed_eq_J.
**`π^{−s/2} · Γ(s/2) · ζ(s) = J(s)`** for real `s > 1`. -/
theorem zeta_completed_eq_J (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) (Hs2 : 0 < s / 2)
    (Hs : 1 < s) : π ^ (-(s / 2)) * Gam (s / 2) * zeta_cont s = J s := by
  set C := π ^ (-(s / 2)) * Gam (s / 2)
  have Hsum : Tendsto (fun M => ∑ k ∈ range (M + 1), gnl s k + ∑ k ∈ range (M + 1), gtl s k)
      atTop (𝓝 (Hu s + T s)) := (head_series s Hs).add (tail_series s)
  have Heq : ∀ M, ∑ k ∈ range (M + 1), gnl s k + ∑ k ∈ range (M + 1), gtl s k
      = C * Zpart s M := by
    intro M
    rw [← sum_add_distrib, Zpart, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [per_n_val s Hs2 k]
    push_cast; ring
  have Hlim2 : Tendsto (fun M => ∑ k ∈ range (M + 1), gnl s k + ∑ k ∈ range (M + 1), gtl s k)
      atTop (𝓝 (C * zeta_cont s)) := by
    simp_rw [Heq]
    exact (zeta_hookup s Hs0 Hs1 Hs).const_mul C
  rw [← RiemannThetaFE.xi_eq_J s Hs, tendsto_nhds_unique Hlim2 Hsum]

/-! ## Beyond Rocq -/

/-- With mathlib's `Real.Gamma` and the repository's Dirichlet series: for real `s > 1`,
`π^{−s/2} Γ(s/2) Re ζ(s) = J(s)`. -/
theorem zeta_completed_eq_Gamma_zetaSeries (s : ℝ) (Hs : 1 < s) :
    π ^ (-(s / 2)) * Real.Gamma (s / 2) * (TDLean.Zeta.zetaSeries s).re = J s := by
  rw [← Gam_eq_Gamma _ (by linarith), ← Ell2ZetaCont.zeta_cont_eq_zetaSeries Hs]
  exact zeta_completed_eq_J s (by linarith) Hs.ne' (by linarith) Hs

/-- The left side of `zeta_completed_eq_J` is the completed zeta `Λ(s)`
(`TDLean.FE.completedZeta`), for real `s > 1`. -/
theorem zeta_completed_eq_completedZeta (s : ℝ) (Hs : 1 < s) :
    ((π ^ (-(s / 2)) * Gam (s / 2) * zeta_cont s : ℝ) : ℂ) = TDLean.FE.completedZeta s := by
  rw [zeta_completed_eq_J s (by linarith) Hs.ne' (by linarith) Hs,
    RiemannThetaFE.J_eq_completedZeta]

/-- With `J s = J (1 − s)`: for real `s > 1`, `π^{−s/2} Γ(s/2) ζ(s) = J(1 − s)`. -/
theorem zeta_completed_eq_J_one_sub (s : ℝ) (Hs : 1 < s) :
    π ^ (-(s / 2)) * Gam (s / 2) * zeta_cont s = J (1 - s) := by
  rw [zeta_completed_eq_J s (by linarith) Hs.ne' (by linarith) Hs,
    RiemannThetaFE.J_symmetric_all]

end TDLean.Spectral.ZetaCompleted
