/-
  TDLean.Spectral.Ell2ZetaCont

  ORACLE: spectral-theory/Ell2ZetaCont.v

  WHAT IS PROVED. All five Rocq results and the definition `zeta_cont`. `z s (k+1) =
  Rpower (k+1) (−s)` (`z_S`); the diagonal partial sums are ZetaContinuation's Dirichlet
  partial sums, `dzeta s (M+1) = Zpart s M` (`dzeta_eq_Zpart`); for `s > 1` the diagonal
  partial traces `Σ_{n≤N} ⟨Z_s e n, e n⟩` and the Euler–Maclaurin series
  `1/(s−1) + Σ_{n≤N} gterm s n` have a common limit (`operator_zeta_cont`), the real function
  `zeta_cont s = 1/(s−1) + Σ' gterm s n` is the limit of the latter for every `s > 0`, `s ≠ 1`
  (`zeta_cont_series`), and it is the limit of the partial traces for `s > 1`
  (`operator_zeta_eq_cont`).

  MATHLIB / REPOSITORY IDENTIFICATIONS. `TDLean.Zeta.zetaCont s = zeta_cont s` (a real
  number) for every real `s ≠ 1` (`zeta_cont_eq_zetaCont`, from
  `ZetaContinuation.zetaCont_ofReal`; the repository's continuation is
  holomorphic on `Re s > 0`, `s ≠ 1`); for `s > 1` it is `Re ζ(s) = Re (zetaSeries s)`
  (`zeta_cont_eq_zetaSeries`). `gterm` is the real-axis value of `TDLean.Zeta.zetaDiff` (`ZetaContinuation.gterm_eq_zetaDiff`).

  TRANSCRIPTION. Rocq's `zeta_cont s Hs0 Hs1` takes the proofs `0 < s`, `s ≠ 1` to extract the
  limit from a `sig`; here it is the `tsum`, defined for all `s` (the hypotheses appear where
  they are used, in `zeta_cont_series`). Rocq's `operator_zeta_eq_cont` assumes `0 < s`, `s ≠ 1`
  and `1 < s`; only `1 < s` is kept (it implies the others).

  FINDINGS. All true. The header's "the operator's ζ is a real function on (0,∞)∖{1}" is the
  definition `zeta_cont`; it agrees with the limit of diagonal partial traces only for `s > 1`
  (for `s ≤ 1` the traces diverge: `Ell2ZetaConverge.zeta_partition_converges_iff`). Nothing
  about ζ's zeros. Axioms: the standard three.
-/
import TDLean.Spectral.Ell2ZetaConverge
import TDLean.Spectral.ZetaContinuation

namespace TDLean.Spectral.Ell2ZetaCont

open Filter Topology Finset TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2ZetaConverge
  TDLean.Spectral.HagedornTransition TDLean.Spectral.ZetaContinuation

/-- ORACLE: spectral-theory/Ell2ZetaCont.v : z_S. -/
theorem z_S (s : ℝ) (k : ℕ) : z s (k + 1) = Rpower ((k + 1 : ℕ) : ℝ) (-s) := by
  rw [z, if_neg (by omega), Rpower_eq_rpow (by positivity)]

/-- ORACLE: spectral-theory/Ell2ZetaCont.v : dzeta_eq_Zpart. -/
theorem dzeta_eq_Zpart (s : ℝ) (M : ℕ) : dzeta s (M + 1) = Zpart s M := by
  induction M with
  | zero => simp [dzeta, Zpart, z]
  | succ M ih =>
    rw [dzeta_succ, ih, Zpart_tech5, z, if_neg (by omega)]
    push_cast; ring_nf

/-- ORACLE: spectral-theory/Ell2ZetaCont.v : operator_zeta_cont. -/
theorem operator_zeta_cont (s : ℝ) (hs : 1 < s) :
    ∃ Z : ℝ, Tendsto (fun N => diag_trace (z s) N) atTop (𝓝 Z) ∧
      Tendsto (fun N => (s - 1)⁻¹ + ∑ n ∈ range (N + 1), gterm s n) atTop (𝓝 Z) := by
  obtain ⟨Z, hem, hzp⟩ := zeta_analytic_continuation s (by linarith) hs.ne'
  refine ⟨Z, ?_, hem⟩
  refine Un_cv_unshift _ _ ((hzp hs).congr fun M => ?_)
  rw [zeta_partition, dzeta_eq_Zpart]

/-- ORACLE: spectral-theory/Ell2ZetaCont.v : zeta_cont.
`ζ̃(s) = 1/(s−1) + Σ' gterm s n` (meaningful for `s > 0`, `s ≠ 1`). -/
noncomputable def zeta_cont (s : ℝ) : ℝ := (s - 1)⁻¹ + ∑' n, gterm s n

/-- ORACLE: spectral-theory/Ell2ZetaCont.v : zeta_cont_series. -/
theorem zeta_cont_series (s : ℝ) (hs0 : 0 < s) (hs1 : s ≠ 1) :
    Tendsto (fun N => (s - 1)⁻¹ + ∑ n ∈ range (N + 1), gterm s n) atTop (𝓝 (zeta_cont s)) :=
  tendsto_const_nhds.add
    (((summable_gterm s hs0 hs1).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))

/-- ORACLE: spectral-theory/Ell2ZetaCont.v : operator_zeta_eq_cont.
For `s > 1` the diagonal partial traces tend to `zeta_cont s`. -/
theorem operator_zeta_eq_cont (s : ℝ) (hs : 1 < s) :
    Tendsto (fun N => diag_trace (z s) N) atTop (𝓝 (zeta_cont s)) := by
  obtain ⟨Z, htr, hem⟩ := operator_zeta_cont s hs
  rwa [tendsto_nhds_unique hem (zeta_cont_series s (by linarith) hs.ne')] at htr

/-- `zeta_cont` is the real part of the repository's continuation `TDLean.Zeta.zetaCont`
(in fact `zetaCont s` is real there). -/
theorem zeta_cont_eq_zetaCont (s : ℝ) (hs1 : s ≠ 1) :
    TDLean.Zeta.zetaCont (s : ℂ) = (zeta_cont s : ℂ) :=
  zetaCont_ofReal s hs1

/-- For `s > 1`, `zeta_cont s = Re ζ(s)` (`TDLean.Zeta.zetaSeries`). -/
theorem zeta_cont_eq_zetaSeries {s : ℝ} (hs : 1 < s) :
    zeta_cont s = (TDLean.Zeta.zetaSeries s).re :=
  tendsto_nhds_unique (operator_zeta_eq_cont s hs) (zeta_partition_tendsto hs)

end TDLean.Spectral.Ell2ZetaCont
