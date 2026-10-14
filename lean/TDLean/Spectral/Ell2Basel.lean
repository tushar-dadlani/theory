/-
  TDLean.Spectral.Ell2Basel

  ORACLE: spectral-theory/Ell2Basel.v

  WHAT IS PROVED. Both Rocq results: the partial sums `dzeta 2 N = Σ_{n=1}^{N} 1/n²` tend to
  `π²/6` (`zeta2_value`), and so do the diagonal partial traces
  `diag_trace (z 2) N = Σ_{n=1}^{N} ⟨Z₂ e n, e n⟩` of the diagonal operator
  `Z₂ = Ell2Zeta.zetaOp 2` (`zeta2_partition_value`). Route as in Rocq: `dzeta 2 (M+1) =
  zpart M` (`Ell2ZetaConverge.dzeta2_eq_zpart`) and the repository's from-scratch Basel
  theorem (`BaselZeta.basel_tendsto`; no mathlib `ZetaValues`).

  MATHLIB / REPOSITORY IDENTIFICATIONS. The limit is `Re ζ(2)` for the repository's
  `TDLean.Zeta.zetaSeries` (`Ell2ZetaConverge.zeta_partition_tendsto`), and `ζ(2) = π²/6`
  there (`BaselZeta.zetaSeries_two`); `zeta2_partition_value_zetaSeries` records the
  consistency `Re ζ(2) = π²/6`. `zeta2_value` is `Ell2ZetaConverge.zeta_partition_tendsto_two`
  through `Ell2Zeta.zeta_partition`.

  FINDINGS. True as stated. "The spectral trace of `Z₂`" and "the primon-gas partition
  function" mean here the limit of the diagonal partial sums `Σ_{n≤N} n^{−2}` in the standard
  basis; no trace-class property of `Z₂` is stated or proved, in Rocq or here. Nothing about
  ζ's zeros. Axioms: the standard three.
-/
import TDLean.Spectral.Ell2ZetaConverge

namespace TDLean.Spectral.Ell2Basel

open Filter Topology TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2ZetaConverge

/-- ORACLE: spectral-theory/Ell2Basel.v : zeta2_value. `Σ_{n=1}^{N} 1/n² → π²/6`. -/
theorem zeta2_value : Tendsto (fun N => dzeta 2 N) atTop (𝓝 (Real.pi ^ 2 / 6)) :=
  Un_cv_unshift _ _ (BaselZeta.basel_tendsto.congr fun M => (dzeta2_eq_zpart M).symm)

/-- ORACLE: spectral-theory/Ell2Basel.v : zeta2_partition_value.
The diagonal partial traces `Σ_{n≤N} ⟨Z₂ e n, e n⟩` tend to `π²/6`. -/
theorem zeta2_partition_value :
    Tendsto (fun N => diag_trace (z 2) N) atTop (𝓝 (Real.pi ^ 2 / 6)) :=
  zeta2_value.congr fun N => (zeta_partition 2 N).symm

/-- Consistency with the repository's ζ: the same limit is `Re ζ(2)`, and it equals `π²/6`. -/
theorem zeta2_partition_value_zetaSeries :
    (TDLean.Zeta.zetaSeries 2).re = Real.pi ^ 2 / 6 := by
  have h := zeta_partition_tendsto (s := 2) (by norm_num)
  push_cast at h
  exact tendsto_nhds_unique h zeta2_partition_value

end TDLean.Spectral.Ell2Basel
