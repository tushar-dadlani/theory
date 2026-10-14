/-
  TDLean.Spectral.Ell2Partition

  ORACLE: spectral-theory/Ell2Partition.v

  WHAT IS PROVED. All six Rocq results. The diagonal partial sums `dzeta b (N+1) =
  Σ_{n=1}^{N+1} n^{−b}` are HagedornTransition's `Zpart b N` (`dzeta_eq_Zpart`), so they
  converge for `b > 1` (`dzeta_cv`, from `HagedornTransition.Zpart_cv`); each diagonal partial
  trace of `Z_b = diag(n^{−b})` is `Σ_{n=1}^{N} e^{−b log n}` (`heat_trace_eq`);
  `partition_function_is_zeta` bundles convergence and the identity, and
  `heat_partition_converges` restates the convergence in the `e^{−b log n}` form.
  `Un_cv_ext'` is `Filter.Tendsto.congr`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. Rocq's `{ Z | Un_cv u Z }` is `∃ Z, Tendsto u atTop
  (𝓝 Z)` (as in `Ell2ZetaConverge`). Beyond Rocq, which never names the limit:
  * the limit is `Re ζ(b)` for the repository's `TDLean.Zeta.zetaSeries`
    (`partition_function_tendsto_zetaSeries`, from `Ell2ZetaConverge.zeta_partition_tendsto`);
  * convergence holds exactly for `b > 1` (`partition_function_converges_iff`, from
    `Ell2ZetaConverge.zeta_partition_converges_iff`).

  FINDINGS. All true. The name `partition_function_is_zeta` overstates the Rocq content: the
  Rocq theorem asserts only that some limit exists (and the finite identity), not that it is
  `ζ(b)`; the identification is `partition_function_tendsto_zetaSeries` here. "Spectral trace"
  means the limit of diagonal partial sums in the standard basis; no trace-class statement.
  Axioms: the standard three.
-/
import TDLean.Spectral.Ell2ZetaConverge
import TDLean.Spectral.HagedornTransition

namespace TDLean.Spectral.Ell2Partition

open Filter Topology Finset TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2ZetaConverge
  TDLean.Spectral.HagedornTransition

/-- ORACLE: spectral-theory/Ell2Partition.v : Un_cv_ext'. -/
theorem Un_cv_ext' (u v : ℕ → ℝ) (l : ℝ) (h : ∀ n, u n = v n)
    (hu : Tendsto u atTop (𝓝 l)) : Tendsto v atTop (𝓝 l) :=
  hu.congr h

/-- ORACLE: spectral-theory/Ell2Partition.v : dzeta_eq_Zpart. -/
theorem dzeta_eq_Zpart (b : ℝ) (N : ℕ) : dzeta b (N + 1) = Zpart b N := by
  induction N with
  | zero => simp [dzeta, Zpart, z]
  | succ N ih =>
    rw [dzeta_succ, ih, Zpart, Zpart, sum_range_succ _ (N + 1), z, if_neg (by omega)]

/-- ORACLE: spectral-theory/Ell2Partition.v : dzeta_cv. -/
theorem dzeta_cv (b : ℝ) (hb : 1 < b) : ∃ l : ℝ, Tendsto (dzeta b) atTop (𝓝 l) :=
  ⟨_, Un_cv_unshift _ _ ((Zpart_cv b hb).2.congr fun M => (dzeta_eq_Zpart b M).symm)⟩

/-- ORACLE: spectral-theory/Ell2Partition.v : heat_trace_eq.
`Tr_N (Z_b) = Σ_{n=1}^{N} e^{−b log n}`. -/
theorem heat_trace_eq (b : ℝ) (N : ℕ) :
    diag_trace (z b) N = diag_trace (fun n => Real.exp (-b * Hlog n)) N := by
  rw [diag_trace_eq, diag_trace_eq]
  exact sum_congr rfl fun n hn => zeta_is_exp_neg_sH b n (mem_Icc.1 hn).1

/-- ORACLE: spectral-theory/Ell2Partition.v : partition_function_is_zeta.
For `b > 1` the diagonal partial traces converge, and each is `Σ_{n≤N} e^{−b log n}`.
(The limit is identified in `partition_function_tendsto_zetaSeries`.) -/
theorem partition_function_is_zeta (b : ℝ) (hb : 1 < b) :
    ∃ Z : ℝ, Tendsto (fun N => diag_trace (z b) N) atTop (𝓝 Z) ∧
      ∀ N, diag_trace (z b) N = diag_trace (fun n => Real.exp (-b * Hlog n)) N := by
  obtain ⟨Z, hZ⟩ := dzeta_cv b hb
  exact ⟨Z, hZ.congr fun N => (zeta_partition b N).symm, heat_trace_eq b⟩

/-- ORACLE: spectral-theory/Ell2Partition.v : heat_partition_converges. -/
theorem heat_partition_converges (b : ℝ) (hb : 1 < b) :
    ∃ Z : ℝ, Tendsto (fun N => diag_trace (fun n => Real.exp (-b * Hlog n)) N) atTop (𝓝 Z) := by
  obtain ⟨Z, hZ, heq⟩ := partition_function_is_zeta b hb
  exact ⟨Z, hZ.congr heq⟩

/-- Beyond Rocq: the limit is `Re ζ(b)` (the repository's `TDLean.Zeta.zetaSeries`). -/
theorem partition_function_tendsto_zetaSeries {b : ℝ} (hb : 1 < b) :
    Tendsto (fun N => diag_trace (fun n => Real.exp (-b * Hlog n)) N) atTop
      (𝓝 (TDLean.Zeta.zetaSeries b).re) :=
  (zeta_partition_tendsto hb).congr (heat_trace_eq b)

/-- Beyond Rocq: the heat partial traces converge iff `b > 1`. -/
theorem partition_function_converges_iff (b : ℝ) :
    (∃ Z : ℝ, Tendsto (fun N => diag_trace (fun n => Real.exp (-b * Hlog n)) N) atTop (𝓝 Z))
      ↔ 1 < b := by
  rw [← zeta_partition_converges_iff]
  simp only [heat_trace_eq]

end TDLean.Spectral.Ell2Partition
