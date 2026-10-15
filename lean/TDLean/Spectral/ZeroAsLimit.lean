/-
  TDLean.Spectral.ZeroAsLimit

  ORACLE: spectral-theory/ZeroAsLimit.v

  WHAT THE ROCQ FILE PROVES. With `collapses u := u → 0` and the even-cutoff alternating sums
  `eta_partial s M = Σ_{i<2M+2} (−1)^i (i+1)^{−s}`:
  * `count_collapse_is_zero`: `(x + y)/2ⁿ → 0`;
  * `eta_zero_iff_collapse`: for real `s > 1`,
    `(1 − 2^{1−s})·zeta_cont s = 0 ↔ collapses (eta_partial s)` (uniqueness of limits, from
    `EtaZeta.eta_zeta_cont`);
  * `eta_collapse_iff_zeta_zero`: for real `s > 1` with `1 − 2^{1−s} ≠ 0`,
    `collapses (eta_partial s) ↔ zeta_cont s = 0`.
  It also DEFINES `nontrivial_zero z := XiC z = 0` (a name only; no zero is asserted).
  All 3 Rocq results and the 3 definitions are ported with their names.

  FINDINGS. The two equivalences are true but, as the Rocq header itself admits, both sides
  are FALSE for every real `s > 1`: `zeta_cont s ≥ 1` (`one_le_zeta_cont`), `1 − 2^{1−s} > 0`
  (`factor_pos`), so the alternating sums never collapse (`not_collapses`) and
  `zeta_cont s ≠ 0` (`zeta_cont_ne_zero`). The hypothesis `1 − 2^{1−s} ≠ 0` of
  `eta_collapse_iff_zeta_zero` is automatic for `s > 1`, and the hypotheses `0 < s`, `s ≠ 1`
  follow from `1 < s`. No zero of `ζ` or `η` is exhibited or located. The file does not reach
  the strip `0 < Re s < 1`, where the nontrivial zeros are.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq). `nontrivial_zero z ↔ ζ(z) = 0 ∧
  0 < Re z < 1` (`nontrivial_zero_iff`, with `ζ = TDLean.Zeta.zetaCont`, via
  `RiemannHypothesisXi`); this is a characterisation, not an existence statement.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.EtaZeta
import TDLean.Spectral.CountTwoCollapse
import TDLean.Spectral.Ell2Zeta
import TDLean.Spectral.Ell2ZetaCont
import TDLean.Spectral.ComplexField
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.RiemannHypothesisXi

namespace TDLean.Spectral.ZeroAsLimit

open Filter Topology Finset TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2ZetaCont
  TDLean.Spectral.EtaZeta TDLean.Spectral.RiemannXiEntire

/-- ORACLE (definition): spectral-theory/ZeroAsLimit.v : collapses. `u n → 0`. -/
def collapses (u : ℕ → ℝ) : Prop := Tendsto u atTop (𝓝 0)

/-- ORACLE: spectral-theory/ZeroAsLimit.v : count_collapse_is_zero. `(x + y)/2ⁿ → 0`. -/
theorem count_collapse_is_zero (x y : ℝ) : collapses fun n => (x + y) / 2 ^ n :=
  TDLean.Spectral.CountTwoCollapse.sum_over_pow2_cv0 x y

/-- ORACLE (definition): spectral-theory/ZeroAsLimit.v : eta_partial.
`Σ_{i ≤ 2M+1} (−1)^i (i+1)^{−s}` (Rocq `sum_f_R0 … (2M+1)`). -/
noncomputable def eta_partial (s : ℝ) (M : ℕ) : ℝ :=
  ∑ i ∈ range (2 * M + 2), (-1 : ℝ) ^ i * z s (i + 1)

/-- ORACLE: spectral-theory/ZeroAsLimit.v : eta_zero_iff_collapse.
For real `s > 1`: `(1 − 2^{1−s})·zeta_cont s = 0 ↔ collapses (eta_partial s)`.
Both sides are false (`not_collapses`). -/
theorem eta_zero_iff_collapse (s : ℝ) (_Hs0 : 0 < s) (_Hs1 : s ≠ 1) (hgt : 1 < s) :
    (1 - (2 : ℝ) ^ (1 - s)) * zeta_cont s = 0 ↔ collapses (eta_partial s) := by
  have H := eta_zeta_cont s hgt
  constructor
  · intro hz; rw [hz] at H; exact H
  · intro hc; exact tendsto_nhds_unique H hc

/-- ORACLE: spectral-theory/ZeroAsLimit.v : eta_collapse_iff_zeta_zero.
For real `s > 1` with `1 − 2^{1−s} ≠ 0`: `collapses (eta_partial s) ↔ zeta_cont s = 0`.
Both sides are false; the factor hypothesis is automatic (`factor_pos`). -/
theorem eta_collapse_iff_zeta_zero (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) (hgt : 1 < s)
    (hfac : 1 - (2 : ℝ) ^ (1 - s) ≠ 0) :
    collapses (eta_partial s) ↔ zeta_cont s = 0 := by
  rw [← eta_zero_iff_collapse s Hs0 Hs1 hgt]
  constructor
  · intro h; exact (mul_eq_zero.1 h).resolve_left hfac
  · intro h; rw [h, mul_zero]

/-- ORACLE (definition): spectral-theory/ZeroAsLimit.v : nontrivial_zero.
`XiC z = 0`. A predicate only: nothing here asserts that any `z` satisfies it. -/
def nontrivial_zero (z : ℂ) : Prop := XiC z = 0

/-! ## Beyond Rocq: both sides of the equivalences are false for `s > 1` -/

/-- `1 − 2^{1−s} > 0` for `s > 1`. -/
theorem factor_pos {s : ℝ} (hs : 1 < s) : 0 < 1 - (2 : ℝ) ^ (1 - s) := by
  have := Real.rpow_lt_one_of_one_lt_of_neg (x := 2) (by norm_num) (by linarith : 1 - s < 0)
  linarith

/-- `zeta_cont s ≥ 1` for `s > 1` (every partial sum `Σ_{i≤N} (i+1)^{−s}` is `≥ 1`). -/
theorem one_le_zeta_cont {s : ℝ} (hs : 1 < s) : 1 ≤ zeta_cont s := by
  refine ge_of_tendsto' (zp_cv_zeta_cont s hs) fun N => ?_
  rw [sum_range_succ', zero_add, z_1]
  have : 0 ≤ ∑ i ∈ range N, z s (i + 1 + 1) :=
    sum_nonneg fun i _ => (z_bounds s _ (by linarith)).1
  linarith

theorem zeta_cont_ne_zero {s : ℝ} (hs : 1 < s) : zeta_cont s ≠ 0 := by
  linarith [one_le_zeta_cont hs]

/-- For real `s > 1` the alternating sums do NOT collapse: they tend to
`(1 − 2^{1−s})·zeta_cont s > 0`. -/
theorem not_collapses {s : ℝ} (hs : 1 < s) : ¬ collapses (eta_partial s) := by
  rw [← eta_zero_iff_collapse s (by linarith) hs.ne' hs]
  exact mul_ne_zero (factor_pos hs).ne' (zeta_cont_ne_zero hs)

/-- `nontrivial_zero z ↔ ζ(z) = 0 ∧ 0 < Re z < 1` (`ζ = TDLean.Zeta.zetaCont`). -/
theorem nontrivial_zero_iff (z : ℂ) :
    nontrivial_zero z ↔ TDLean.Zeta.zetaCont z = 0 ∧ 0 < z.re ∧ z.re < 1 := by
  open TDLean.Spectral.RiemannHypothesisXi in
  constructor
  · intro h
    have hs := XiC_zeros_in_open_strip h
    exact ⟨(XiC_eq_zero_iff_zetaCont hs.1 (ne_one_of_XiC_eq_zero h)).1 h, hs⟩
  · rintro ⟨hz, h0, h1⟩
    have hne : z ≠ 1 := by rintro rfl; simp at h1
    exact (XiC_eq_zero_iff_zetaCont h0 hne).2 hz

end TDLean.Spectral.ZeroAsLimit
