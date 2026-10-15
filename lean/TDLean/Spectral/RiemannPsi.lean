/-
  TDLean.Spectral.RiemannPsi

  ORACLE: spectral-theory/RiemannPsi.v

  WHAT IS PROVED. The total Jacobi `ψ`-function `Psi t = (θ(t) − 1)/2` for `t > 0` and `0`
  otherwise (`θ` = `JacobiTheta.theta`), with: proof irrelevance of `θ` (`theta_pirr`), the
  value on `t > 0` (`Psi_val`), `Psi ≥ 0` (`Psi_nonneg`), `Psi > 0` on `t > 0` (`Psi_pos`),
  `Psi` antitone on `(0,∞)` (`Psi_antitone`), `Psi t ≤ q/(1−q)`, `q = e^{−πt}`
  (`Psi_upper`), and the reciprocal functional equation
      `ψ(1/t) = −1/2 + (1/2)√t + √t·ψ(t)`                         (`Psi_FE`),
  from `GaussThetaTransform.theta_transform`. All 6 Rocq results and the definition ported.

  TRANSCRIPTION. Rocq's `theta t Ht` carries a proof of `0 < t`; the Lean `theta t` is a
  total `tsum`, so `theta_pirr` is `rfl`. `/ t` is `t⁻¹`. The `Rlt_dec` match is a classical
  `if`.

  IDENTIFICATIONS (beyond Rocq).
  * `Psi_eq_tsum`: `Psi t = Σ_{n≥1} e^{−πn²t}` (`Σ' n, theta_term t n`) for EVERY real `t`:
    for `t ≤ 0` the series is not summable (terms `≥ 1`), and mathlib's `tsum` is `0`, which
    is exactly Rocq's junk value. So Rocq's guarded definition is the plain `tsum`.
  * `Psi_eq_psiNat`: `(Psi t : ℂ) = TDLean.FE.psiNat t` for every `t` — Rocq's `Psi` is the
    from-scratch `ψ` of `TDLean.FE.Theta.Transform`, and `Psi_FE` is (a restatement of)
    `TDLean.FE.psiNat_transform`.
  * `tendsto_Psi_atTop`: `ψ(t) → 0` as `t → ∞` (the comment's reading of `Psi_upper`).

  FINDINGS. All true as stated; none vacuous. `Psi_FE`'s hypothesis `0 < /t` is redundant
  (it follows from `0 < t`). The header's "continuity deferred to RiemannPsiCont.v" is not a
  claim of this file. Axioms: Rocq classical `Reals`; Lean the standard three.
-/
import TDLean.Spectral.GaussThetaTransform

namespace TDLean.Spectral.RiemannPsi

open Real Filter Topology TDLean.Spectral.JacobiTheta

/-- ORACLE: spectral-theory/RiemannPsi.v : theta_pirr.
`θ(t)` does not depend on the positivity proof (definitional: Lean's `theta` takes none). -/
theorem theta_pirr (t : ℝ) (_H1 _H2 : 0 < t) : theta t = theta t := rfl

/-- ORACLE (definition): spectral-theory/RiemannPsi.v : Psi.
`(θ(t) − 1)/2` for `t > 0`, `0` otherwise. -/
noncomputable def Psi (t : ℝ) : ℝ :=
  open Classical in if 0 < t then (theta t - 1) / 2 else 0

/-- ORACLE: spectral-theory/RiemannPsi.v : Psi_val. -/
theorem Psi_val (t : ℝ) (Ht : 0 < t) : Psi t = (theta t - 1) / 2 := by
  simp [Psi, Ht]

/-- ORACLE: spectral-theory/RiemannPsi.v : Psi_nonneg. -/
theorem Psi_nonneg (t : ℝ) : 0 ≤ Psi t := by
  unfold Psi
  split_ifs with h
  · linarith [theta_gt_1 t h]
  · exact le_rfl

/-- ORACLE: spectral-theory/RiemannPsi.v : Psi_pos. -/
theorem Psi_pos (t : ℝ) (Ht : 0 < t) : 0 < Psi t := by
  rw [Psi_val t Ht]; linarith [theta_gt_1 t Ht]

/-- ORACLE: spectral-theory/RiemannPsi.v : Psi_antitone. -/
theorem Psi_antitone (t1 t2 : ℝ) (H1 : 0 < t1) (H2 : 0 < t2) (hle : t1 ≤ t2) :
    Psi t2 ≤ Psi t1 := by
  rw [Psi_val t1 H1, Psi_val t2 H2]; linarith [theta_antitone t1 t2 H1 H2 hle]

/-- ORACLE: spectral-theory/RiemannPsi.v : Psi_upper.
`ψ(t) ≤ q/(1 − q)` with `q = e^{−πt}`. -/
theorem Psi_upper (t : ℝ) (Ht : 0 < t) :
    Psi t ≤ Real.exp (-(π * t)) / (1 - Real.exp (-(π * t))) := by
  rw [Psi_val t Ht]; linarith [theta_upper t Ht]

/-- ORACLE: spectral-theory/RiemannPsi.v : Psi_FE.
**`ψ(1/t) = −1/2 + (1/2)√t + √t·ψ(t)`** for `t > 0` (the second hypothesis is redundant). -/
theorem Psi_FE (t : ℝ) (Ht : 0 < t) (H1t : 0 < t⁻¹) :
    Psi t⁻¹ = -(1 / 2) + (1 / 2) * Real.sqrt t + Real.sqrt t * Psi t := by
  rw [Psi_val _ H1t, Psi_val t Ht, GaussThetaTransform.theta_transform t Ht]
  ring

/-! ## Beyond Rocq: `Psi` is the plain half-theta series, and cluster A's `ψ` -/

theorem not_summable_theta_term {t : ℝ} (ht : t ≤ 0) : ¬ Summable (theta_term t) := by
  intro hs
  have h0 := hs.tendsto_atTop_zero
  have hge : ∀ n, 1 ≤ theta_term t n := fun n => by
    rw [theta_term]
    apply Real.one_le_exp
    have : 0 ≤ π * ((n : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  have := ge_of_tendsto h0 (Eventually.of_forall hge)
  norm_num at this

/-- **`Psi t = Σ_{n≥1} e^{−πn²t}` for every real `t`** (both sides are `0` for `t ≤ 0`). -/
theorem Psi_eq_tsum (t : ℝ) : Psi t = ∑' n, theta_term t n := by
  by_cases ht : 0 < t
  · rw [Psi_val t ht, theta]; ring
  · rw [Psi, if_neg ht, tsum_eq_zero_of_not_summable (not_summable_theta_term (not_lt.1 ht))]

/-- **Rocq's `Psi` is the repository's `TDLean.FE.psiNat`** (for every real `t`). -/
theorem Psi_eq_psiNat (t : ℝ) : ((Psi t : ℝ) : ℂ) = TDLean.FE.psiNat t := by
  rw [Psi_eq_tsum, psiNat_eq]

/-- `Psi_FE` is `TDLean.FE.psiNat_transform` read through `Psi_eq_psiNat`. -/
theorem Psi_FE_psiNat (t : ℝ) (Ht : 0 < t) :
    TDLean.FE.psiNat (1 / t)
      = ((Real.sqrt t : ℝ) : ℂ) / 2 - 1 / 2 + (Real.sqrt t : ℂ) * TDLean.FE.psiNat t := by
  rw [← Psi_eq_psiNat, ← Psi_eq_psiNat, one_div, Psi_FE t Ht (inv_pos.2 Ht)]
  push_cast; ring

/-- `ψ(t) → 0` as `t → ∞`. -/
theorem tendsto_Psi_atTop : Tendsto Psi atTop (𝓝 0) := by
  have h := (tendsto_theta_atTop.sub_const 1).div_const 2
  rw [show ((1 : ℝ) - 1) / 2 = 0 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht using (Psi_val t ht).symm

end TDLean.Spectral.RiemannPsi
