/-
  TDLean.Spectral.RiemannPsiCont

  ORACLE: spectral-theory/RiemannPsiCont.v

  WHAT IS PROVED. Continuity of `ψ(t) = Σ_{n≥1} e^{−πn²t}` (`RiemannPsi.Psi`) on `(0, ∞)`:
  the terms and partial sums are continuous (`cont_theta_term`, `cont_theta_partial`), `ψ` is
  the limit of the partial sums (`Psi_eq_proj`), on `[a, ∞)` the `k`-th term is dominated by
  `q_a^{k+1}`, `q_a = e^{−πa}` (`theta_term_dom`), so by the Weierstrass M-test `ψ` is
  continuous at every `t₀ > 0` (`Psi_cont`), and so is `u ↦ ψ(1/u)` (`Psi_recip_cont`). All 6
  Rocq results ported with their names.

  TRANSCRIPTION. `continuity_pt f x` / `continuity f` are `ContinuousAt f x` / `Continuous f`
  (`CoqReals.continuity_pt_iff`, `continuity_iff`). `Psi_eq_proj`'s `proj1_sig` of the
  convergence witness is stated as `theta_partial t → Psi t` (the limit it names). Rocq's
  `CVU`/`CVU_continuity` is mathlib's `continuousOn_tsum` (uniform M-test).

  BEYOND ROCQ.
  * `Psi_continuousOn : ContinuousOn Psi (Ioi 0)`.
  * `tendsto_Psi_zero : ψ(t) → +∞` as `t → 0⁺` (from `RiemannPsi.Psi_FE`), hence
    `Psi_not_continuousAt_zero`: `(0, ∞)` is where continuity holds — the total `Psi`
    (`= 0` on `t ≤ 0`) is discontinuous at `0`.

  FINDINGS. All true as stated, none vacuous. `cont_theta_term`/`cont_theta_partial` hold on
  all of `ℝ` (as Rocq states). Axioms: Rocq classical `Reals`; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.GaussPeriodDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace TDLean.Spectral.RiemannPsiCont

open Real Filter Topology Set TDLean.Spectral.JacobiTheta TDLean.Spectral.RiemannPsi

/-- ORACLE: spectral-theory/RiemannPsiCont.v : cont_theta_term. -/
theorem cont_theta_term (k : ℕ) : Continuous fun y => theta_term y k := by
  unfold theta_term; fun_prop

/-- ORACLE: spectral-theory/RiemannPsiCont.v : cont_theta_partial. -/
theorem cont_theta_partial (N : ℕ) : Continuous fun y => theta_partial y N :=
  GaussPeriodDeriv.cont_sum (fun k s => theta_term s k) N cont_theta_term

/-- ORACLE: spectral-theory/RiemannPsiCont.v : Psi_eq_proj.
`ψ(t)` is the limit of the half-theta partial sums (the value Rocq's `proj1_sig` names). -/
theorem Psi_eq_proj (t : ℝ) (Ht : 0 < t) : Tendsto (theta_partial t) atTop (𝓝 (Psi t)) := by
  rw [Psi_eq_tsum]; exact tendsto_theta_partial t Ht

/-- ORACLE: spectral-theory/RiemannPsiCont.v : theta_term_dom. -/
theorem theta_term_dom (a y : ℝ) (k : ℕ) (Ha : 0 < a) (Hay : a ≤ y) :
    |theta_term y k| ≤ Real.exp (-(π * a)) * Real.exp (-(π * a)) ^ k := by
  rw [abs_of_pos (theta_term_pos y k), ← pow_succ']
  exact (theta_term_antitone a y k Hay).trans (theta_term_le' a k Ha)

/-- `ψ` is continuous on `[a, ∞)` for `a > 0` (M-test). -/
theorem Psi_continuousOn_Ici (a : ℝ) (Ha : 0 < a) : ContinuousOn Psi (Ici a) := by
  have hfun : Psi = fun t => ∑' n, theta_term t n := funext Psi_eq_tsum
  rw [hfun]
  refine continuousOn_tsum (u := fun k => Real.exp (-(π * a)) * Real.exp (-(π * a)) ^ k)
    (fun k => (cont_theta_term k).continuousOn) ?_ ?_
  · exact (summable_geometric_of_lt_one (Real.exp_pos _).le (theta_ratio_lt1 a Ha)).mul_left _
  · intro k y hy
    rw [Real.norm_eq_abs]; exact theta_term_dom a y k Ha hy

/-- ORACLE: spectral-theory/RiemannPsiCont.v : Psi_cont. -/
theorem Psi_cont (t0 : ℝ) (Ht0 : 0 < t0) : ContinuousAt Psi t0 :=
  (Psi_continuousOn_Ici (t0 / 2) (by linarith)).continuousAt
    (Ici_mem_nhds (by linarith))

/-- ORACLE: spectral-theory/RiemannPsiCont.v : Psi_recip_cont. -/
theorem Psi_recip_cont (u : ℝ) (Hu : 0 < u) : ContinuousAt (fun u => Psi u⁻¹) u :=
  (Psi_cont u⁻¹ (inv_pos.2 Hu)).comp (continuousAt_inv₀ Hu.ne')

/-! ## Beyond Rocq -/

/-- `ψ` is continuous on `(0, ∞)`. -/
theorem Psi_continuousOn : ContinuousOn Psi (Ioi 0) := fun t ht =>
  (Psi_cont t ht).continuousWithinAt

/-- `ψ(t) → +∞` as `t → 0⁺`: `ψ(1/u) ≥ (√u − 1)/2` by the functional equation. -/
theorem tendsto_Psi_zero : Tendsto Psi (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hsq : Tendsto (fun t : ℝ => (Real.sqrt t⁻¹ - 1) / 2) (𝓝[>] 0) atTop :=
    ((Real.tendsto_sqrt_atTop.comp hinv).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
      |>.atTop_div_const (by norm_num : (0 : ℝ) < 2)).congr fun t => by
        simp [Function.comp, sub_eq_add_neg]
  refine tendsto_atTop_mono' _ ?_ hsq
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hu : 0 < t⁻¹ := inv_pos.2 ht
  have h := Psi_FE t⁻¹ hu (by rwa [inv_inv])
  rw [inv_inv] at h
  have := Psi_nonneg t⁻¹
  have := Real.sqrt_nonneg t⁻¹
  rw [h]; nlinarith

/-- The total `Psi` (`= 0` for `t ≤ 0`) is discontinuous at `0`. -/
theorem Psi_not_continuousAt_zero : ¬ ContinuousAt Psi 0 := fun hc =>
  not_tendsto_nhds_of_tendsto_atTop tendsto_Psi_zero (Psi 0)
    (hc.tendsto.mono_left nhdsWithin_le_nhds)

end TDLean.Spectral.RiemannPsiCont
