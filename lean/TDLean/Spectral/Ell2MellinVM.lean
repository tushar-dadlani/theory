/-
  TDLean.Spectral.Ell2MellinVM

  ORACLE: spectral-theory/Ell2MellinVM.v

  WHAT THE ROCQ FILE PROVES. The diagonal operator `M_σ = Dmul (WLam σ)` on ℓ² with symbol
  `WLam σ n = Λ(n) · Rpower n (−σ)`: `M_σ (e i) = WLam σ i · e i` (`mvm_eigen`,
  `mvm_e_scal`), `M_σ (e n) ∈ ℓ²` (`Ell2_mvm_e`), `WLam σ n ≥ 0` (`mvm_eigen_nonneg`),
  `⟨M_σ e n, e n⟩ = WLam σ n` (`mvm_diag`); `mvm_trace σ N = Σ_{n=1}^{N} ⟨M_σ e n, e n⟩`
  equals `Σ_{n=1}^{N} Λ(n) n^{−σ}` (`mvm_trace_eq`); `WLam 0 n = Λ(n)` for `n ≥ 1` (`WLam_0`)
  and `mvm_trace 0 N = ψ(N)` (`mvm_trace_0`). All 8 results are ported (and the definitions).

  TRANSCRIPTION. `WLam` keeps Rocq's `Rpower` (`CoqReals.Rpower`, `= exp (y · ln x)`, `1` at
  `x = 0`); `WLam σ n = Λ(n) n^{−σ}` with mathlib's `rpow` for every `n` (`WLam_eq_rpow`; at
  `n = 0` both sides are `0` since `Λ(0) = 0`). `ip` is the total `Ell2.ip`;
  `fold_right Rplus 0 (map _ (seq 1 N))` is `∑ n ∈ Icc 1 N, _`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `mvm_trace σ N = Ell2Zeta.dvmzeta σ N` (`mvm_trace_eq_dvmzeta`), so for real `σ > 1`,
    `mvm_trace σ N → −ζ'(σ)/ζ(σ)` with the repository's from-scratch `TDLean.Zeta.zetaSeries`
    (`mvm_trace_tendsto`) — the limit the Rocq header names but does not prove.
  * `mvm_trace 0 N = TDLean.PNT.psi N` (`mvm_trace_0_PNT`).
  * For `σ > 0` the symbol is bounded, `0 ≤ Λ(n) n^{−σ} ≤ 1/σ` (`WLam_le`, from
    `Real.log_le_rpow_div`), so `M_σ` is a bounded operator `mvmOp σ : ℓ² →L[ℝ] ℓ²` with
    `‖M_σ‖ ≤ 1/σ`, mathlib-`IsSelfAdjoint` and `IsPositive` (`mvmOp_isSelfAdjoint`,
    `mvmOp_isPositive`), with eigenvectors `e n` (`mvmOp_hasEigenvector`). For `σ ≤ 0` the
    symbol is unbounded (`WLam_unbounded`): the "regularisation" needs `σ > 0`.

  FINDINGS. All true as stated. The Rocq header's "self-adjoint, positive" is not proved in
  Rocq (only `WLam ≥ 0`); it is true for `σ > 0` (above), while for `σ ≤ 0` `M_σ` is not a
  bounded operator on ℓ². The "spectral trace" is a partial sum of diagonal entries (a finite
  identity), not the trace of a trace-class operator; the "→ Φ(σ) = −ζ'/ζ(σ)" in the header
  is not proved in Rocq and is `mvm_trace_tendsto` here. `WLam_0`'s hypothesis `1 ≤ n` is
  unnecessary (`WLam_0_all`, as `Λ(0) = 0`). Nothing about ζ's zeros. Rocq: the
  Ell2 + classical-reals axioms; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2Zeta
import TDLean.Spectral.Ell2VonMangoldt
import TDLean.Spectral.CoqReals
import Mathlib.Analysis.InnerProductSpace.Positive

namespace TDLean.Spectral.Ell2MellinVM

open Filter Topology Finset TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Operator
open TDLean.Spectral.Ell2Basis TDLean.Spectral.Ell2Parseval TDLean.Spectral.VonMangoldtGlobal
open TDLean.Spectral.Chebyshev

/-- ORACLE (definition): spectral-theory/Ell2MellinVM.v : WLam. `Λ(n) · n^{−σ}` (Rocq
`Rpower`). -/
noncomputable def WLam (σ : ℝ) (n : ℕ) : ℝ := Lam n * CoqReals.Rpower n (-σ)

theorem Lam_zero : Lam 0 = 0 := by rw [Lam_eq_vonMangoldt]; simp

/-- `WLam σ n = Λ(n) n^{−σ}` with mathlib's `rpow`, for every `n`. -/
theorem WLam_eq_rpow (σ : ℝ) (n : ℕ) : WLam σ n = Lam n * (n : ℝ) ^ (-σ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [WLam, Lam_zero]
  · rw [WLam, CoqReals.Rpower_eq_rpow (by exact_mod_cast hn)]

/-- ORACLE: spectral-theory/Ell2MellinVM.v : mvm_eigen. -/
theorem mvm_eigen (σ : ℝ) (i n : ℕ) : Dmul (WLam σ) (e i) n = WLam σ i * e i n :=
  Dmul_eigen _ i n

/-- ORACLE: spectral-theory/Ell2MellinVM.v : mvm_e_scal. -/
theorem mvm_e_scal (σ : ℝ) (n m : ℕ) : Dmul (WLam σ) (e n) m = WLam σ n * e n m :=
  Dmul_eigen _ n m

/-- ORACLE: spectral-theory/Ell2MellinVM.v : Ell2_mvm_e. -/
theorem Ell2_mvm_e (σ : ℝ) (n : ℕ) : Ell2 (Dmul (WLam σ) (e n)) :=
  Ell2_ext (fun m => (mvm_e_scal σ n m).symm) (Ell2_scal _ (Ell2_e n))

/-- ORACLE: spectral-theory/Ell2MellinVM.v : mvm_eigen_nonneg. -/
theorem mvm_eigen_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ WLam σ n :=
  mul_nonneg (Lam_nonneg n) (Real.exp_pos _).le

/-- ORACLE: spectral-theory/Ell2MellinVM.v : mvm_diag. `⟨M_σ e n, e n⟩ = Λ(n) n^{−σ}`. -/
theorem mvm_diag (σ : ℝ) (n : ℕ) : ip (Dmul (WLam σ) (e n)) (e n) = WLam σ n := by
  rw [ip_coord_any, Dmul, e_diag, mul_one]

/-- ORACLE (definition): spectral-theory/Ell2MellinVM.v : mvm_trace.
`Σ_{n=1}^{N} ⟨M_σ e n, e n⟩`. -/
noncomputable def mvm_trace (σ : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, ip (Dmul (WLam σ) (e n)) (e n)

/-- ORACLE: spectral-theory/Ell2MellinVM.v : mvm_trace_eq. A finite identity. -/
theorem mvm_trace_eq (σ : ℝ) (N : ℕ) : mvm_trace σ N = ∑ n ∈ Icc 1 N, WLam σ n :=
  sum_congr rfl fun n _ => mvm_diag σ n

/-- ORACLE: spectral-theory/Ell2MellinVM.v : WLam_0. -/
theorem WLam_0 (n : ℕ) (_hn : 1 ≤ n) : WLam 0 n = Lam n := by
  rw [WLam_eq_rpow, neg_zero, Real.rpow_zero, mul_one]

/-- `WLam_0` without its hypothesis. -/
theorem WLam_0_all (n : ℕ) : WLam 0 n = Lam n := by
  rw [WLam_eq_rpow, neg_zero, Real.rpow_zero, mul_one]

/-- ORACLE: spectral-theory/Ell2MellinVM.v : mvm_trace_0. `mvm_trace 0 N = ψ(N)`. -/
theorem mvm_trace_0 (N : ℕ) : mvm_trace 0 N = psi N := by
  rw [mvm_trace_eq, psi]
  refine sum_congr rfl fun n hn => ?_
  rw [WLam_0 n (mem_Icc.1 hn).1, Lam_eq_vonMangoldt]

/-- `mvm_trace 0 N` is the repository's Chebyshev function. -/
theorem mvm_trace_0_PNT (N : ℕ) : mvm_trace 0 N = TDLean.PNT.psi N := by
  rw [mvm_trace_0, psi_eq_PNT_psi]

/-! ## The analytic limit (absent from Rocq) -/

theorem WLam_eq_Lam_mul_z (σ : ℝ) (n : ℕ) : WLam σ n = Lam n * Ell2Zeta.z σ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [WLam, Lam_zero]
  · rw [WLam_eq_rpow, Ell2Zeta.z, if_neg hn.ne']

/-- The trace is `Ell2Zeta.dvmzeta`. -/
theorem mvm_trace_eq_dvmzeta (σ : ℝ) (N : ℕ) : mvm_trace σ N = Ell2Zeta.dvmzeta σ N := by
  rw [mvm_trace_eq, Ell2Zeta.dvmzeta]
  exact sum_congr rfl fun n _ => WLam_eq_Lam_mul_z σ n

/-- For real `σ > 1`, `mvm_trace σ N → −ζ'(σ)/ζ(σ)` (`TDLean.Zeta.zetaSeries`). -/
theorem mvm_trace_tendsto {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun N => (mvm_trace σ N : ℂ)) atTop
      (𝓝 (-deriv TDLean.Zeta.zetaSeries σ / TDLean.Zeta.zetaSeries σ)) := by
  simpa only [mvm_trace_eq_dvmzeta] using Ell2Zeta.dvmzeta_tendsto hσ

/-! ## For `σ > 0`: a bounded, self-adjoint, positive operator -/

/-- `0 ≤ Λ(n) n^{−σ} ≤ 1/σ` for `σ > 0`. -/
theorem WLam_le {σ : ℝ} (hσ : 0 < σ) (n : ℕ) : |WLam σ n| ≤ 1 / σ := by
  rw [abs_of_nonneg (mvm_eigen_nonneg σ n), WLam_eq_rpow]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Lam_zero, hσ.le]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : Lam n ≤ Real.log n := by
    rw [Lam_eq_vonMangoldt]; exact ArithmeticFunction.vonMangoldt_le_log
  have hlog := Real.log_le_rpow_div hn'.le hσ
  have hp : 0 < (n : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hn' _
  calc Lam n * (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ σ / σ * (n : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right (hL.trans hlog) hp.le
    _ = 1 / σ := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hn', add_neg_cancel, Real.rpow_zero]

/-- For `σ ≤ 0` the symbol is unbounded (so `M_σ` is not bounded on ℓ²). -/
theorem WLam_unbounded {σ : ℝ} (hσ : σ ≤ 0) (M : ℝ) : ∃ n, M < WLam σ n := by
  obtain ⟨n, hn⟩ := Ell2VonMangoldt.Lam_unbounded M
  refine ⟨n, hn.trans_le ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp [WLam, Lam_zero]
  rw [WLam_eq_rpow]
  exact le_mul_of_one_le_right (Lam_nonneg n)
    (Real.one_le_rpow (by exact_mod_cast hn0) (by linarith))

/-- `M_σ` for `σ > 0` as a continuous linear operator on `ℓ²(ℕ, ℝ)`. -/
noncomputable def mvmOp (σ : ℝ) (hσ : 0 < σ) :
    lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  DmulL (WLam σ) (1 / σ) (WLam_le hσ)

theorem mvmOp_norm_le (σ : ℝ) (hσ : 0 < σ) : ‖mvmOp σ hσ‖ ≤ 1 / σ := DmulL_opNorm_le _ _ _

theorem mvmOp_isSelfAdjoint (σ : ℝ) (hσ : 0 < σ) : IsSelfAdjoint (mvmOp σ hσ) :=
  DmulL_isSelfAdjoint _ _ _

/-- `M_σ` is a positive operator (mathlib's `ContinuousLinearMap.IsPositive`). -/
theorem mvmOp_isPositive (σ : ℝ) (hσ : 0 < σ) : (mvmOp σ hσ).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.2 ⟨mvmOp_isSelfAdjoint σ hσ, fun F => ?_⟩
  change 0 ≤ RCLike.re (inner ℝ (mvmOp σ hσ F) F)
  rw [RCLike.re_to_real, ← ip_coe]
  exact tsum_nonneg fun n => by
    rw [mvmOp, DmulL_apply, Dmul, mul_assoc]
    exact mul_nonneg (mvm_eigen_nonneg σ n) (mul_self_nonneg _)

theorem mvmOp_hasEigenvector (σ : ℝ) (hσ : 0 < σ) (n : ℕ) :
    Module.End.HasEigenvector (mvmOp σ hσ : Module.End ℝ (lp (fun _ : ℕ => ℝ) 2)) (WLam σ n)
      (toL2 (e n) (Ell2_e n)) :=
  DmulL_hasEigenvector _ _ _ n

end TDLean.Spectral.Ell2MellinVM
