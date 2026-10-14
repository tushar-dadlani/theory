/-
  TDLean.Spectral.EulerMascheroni

  ORACLE: spectral-theory/EulerMascheroni.v

  WHAT IS PROVED. With `gseq N = H_N − log N` (`HarmonicSum.Harm`): `gseq` is decreasing
  from `n = 1` (`gseq_decr`), nonnegative (`gseq_nonneg`), `gseq 1 = 1` (`gseq_1`); so
  `Vn n = −gseq (n+1)` is monotone and bounded above (`Vn_growing`, `Vn_ub`) and its limit
  (Rocq: `growing_cv`, the least upper bound) defines `gamma`, with `gseq (n+1) → gamma`
  (`gamma_limit`, `gamma_is_limit`), `0 ≤ gamma ≤ 1` (`gamma_nonneg`, `gamma_le_1`); then
  `egamma = exp gamma` with `1 ≤ egamma ≤ e`, `0 < egamma`. Helpers `cv_le_ub` (a limit of
  a sequence bounded by `M` is `≤ M`) and `exp_le_mono`. All 14 Rocq results are ported.

  TRANSCRIPTION. `gamma` is transcribed as `−⨆ n, Vn n` (the supremum is the limit
  `growing_cv` returns); `Un_cv` ↦ `Tendsto … atTop (𝓝 ·)` (`CoqReals.Un_cv_iff`);
  `Un_growing` ↦ `Monotone`; `has_ub` ↦ `BddAbove (Set.range ·)`; `ln` ↦ `Real.log` (they
  agree at `0` as well: both are `0`).

  MATHLIB IDENTIFICATIONS. `gamma = Real.eulerMascheroniConstant`
  (`gamma_eq_eulerMascheroniConstant`), by uniqueness of limits against
  `HarmonicSum.Harm_sub_log_tendsto` (mathlib's `Real.tendsto_harmonic_sub_log`); it is the
  same γ as wave 2's `CZetaRegular2.ellsum_eq_eulerMascheroniConstant`. `egamma = exp γ`
  (`egamma_eq`). Mathlib's sharper bounds `1/2 < γ < 2/3` are restated
  (`gamma_bounds_sharp`).

  FINDINGS. All true and correctly stated. The header's remark that this "discharges the
  `egamma` parameter of the Nicolas criterion" refers to another file; nothing here concerns
  RH. Rocq "classical Reals axioms"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.HarmonicSum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence

namespace TDLean.Spectral.EulerMascheroni

open Real Filter Topology TDLean.Spectral.HarmonicSum

/-- ORACLE (definition): spectral-theory/EulerMascheroni.v : gseq. `H_N − log N`. -/
noncomputable def gseq (N : ℕ) : ℝ := Harm N - Real.log N

/-- ORACLE: spectral-theory/EulerMascheroni.v : gseq_decr. -/
theorem gseq_decr (n : ℕ) (hn : 1 ≤ n) : gseq (n + 1) ≤ gseq n := by
  unfold gseq; rw [Harm_rec]
  have := (harm_step n hn).1
  linarith

/-- ORACLE: spectral-theory/EulerMascheroni.v : gseq_nonneg. -/
theorem gseq_nonneg (n : ℕ) (hn : 1 ≤ n) : 0 ≤ gseq n := by
  unfold gseq; linarith [(Harm_bracket n hn).1]

/-- ORACLE: spectral-theory/EulerMascheroni.v : gseq_1. -/
theorem gseq_1 : gseq 1 = 1 := by
  simp [gseq, Harm_eq_harmonic]

/-- ORACLE: spectral-theory/EulerMascheroni.v : cv_le_ub.
A limit of a sequence bounded above by `M` is `≤ M`. -/
theorem cv_le_ub (u : ℕ → ℝ) (l M : ℝ) (hcv : Tendsto u atTop (𝓝 l)) (hub : ∀ n, u n ≤ M) :
    l ≤ M :=
  le_of_tendsto' hcv hub

/-- ORACLE (definition): spectral-theory/EulerMascheroni.v : Vn. -/
noncomputable def Vn (n : ℕ) : ℝ := -gseq (n + 1)

/-- ORACLE: spectral-theory/EulerMascheroni.v : Vn_growing. -/
theorem Vn_growing : Monotone Vn :=
  monotone_nat_of_le_succ fun n => by
    unfold Vn; linarith [gseq_decr (n + 1) (by omega)]

/-- ORACLE: spectral-theory/EulerMascheroni.v : Vn_ub. -/
theorem Vn_ub : BddAbove (Set.range Vn) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; unfold Vn; linarith [gseq_nonneg (i + 1) (by omega)]⟩

/-- ORACLE (definition): spectral-theory/EulerMascheroni.v : gamma.
`−lim Vn`, the limit being the supremum (Rocq's `growing_cv`). -/
noncomputable def gamma : ℝ := -⨆ n, Vn n

/-- ORACLE: spectral-theory/EulerMascheroni.v : gamma_limit. -/
theorem gamma_limit : Tendsto Vn atTop (𝓝 (-gamma)) := by
  rw [gamma, neg_neg]; exact tendsto_atTop_ciSup Vn_growing Vn_ub

/-- ORACLE: spectral-theory/EulerMascheroni.v : gamma_is_limit. `H_{n+1} − log(n+1) → γ`. -/
theorem gamma_is_limit : Tendsto (fun n => gseq (n + 1)) atTop (𝓝 gamma) := by
  have := gamma_limit.neg
  simp only [neg_neg] at this
  refine this.congr fun n => ?_
  simp [Vn]

/-- The Rocq `gamma` is mathlib's Euler–Mascheroni constant. -/
theorem gamma_eq_eulerMascheroniConstant : gamma = eulerMascheroniConstant := by
  refine tendsto_nhds_unique gamma_is_limit ?_
  have := (Harm_sub_log_tendsto).comp (tendsto_add_atTop_nat 1)
  refine this.congr fun n => ?_
  simp [gseq]

/-- ORACLE: spectral-theory/EulerMascheroni.v : gamma_nonneg. -/
theorem gamma_nonneg : 0 ≤ gamma := by
  have : -gamma ≤ 0 := cv_le_ub Vn _ 0 gamma_limit fun n => by
    unfold Vn; linarith [gseq_nonneg (n + 1) (by omega)]
  linarith

/-- ORACLE: spectral-theory/EulerMascheroni.v : gamma_le_1. -/
theorem gamma_le_1 : gamma ≤ 1 := by
  have h := Vn_growing.ge_of_tendsto gamma_limit 0
  simp only [Vn, zero_add, gseq_1] at h
  linarith

/-- Mathlib's sharper bounds: `1/2 < γ < 2/3`. -/
theorem gamma_bounds_sharp : 1 / 2 < gamma ∧ gamma < 2 / 3 := by
  rw [gamma_eq_eulerMascheroniConstant]
  exact ⟨one_half_lt_eulerMascheroniConstant, eulerMascheroniConstant_lt_two_thirds⟩

/-- ORACLE: spectral-theory/EulerMascheroni.v : exp_le_mono. -/
theorem exp_le_mono (x y : ℝ) (h : x ≤ y) : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr h

/-- ORACLE (definition): spectral-theory/EulerMascheroni.v : egamma. -/
noncomputable def egamma : ℝ := Real.exp gamma

/-- `egamma = e^γ` with mathlib's γ. -/
theorem egamma_eq : egamma = Real.exp eulerMascheroniConstant := by
  rw [egamma, gamma_eq_eulerMascheroniConstant]

/-- ORACLE: spectral-theory/EulerMascheroni.v : egamma_ge_1. -/
theorem egamma_ge_1 : 1 ≤ egamma := by
  rw [egamma, ← Real.exp_zero]; exact exp_le_mono _ _ gamma_nonneg

/-- ORACLE: spectral-theory/EulerMascheroni.v : egamma_le_e. -/
theorem egamma_le_e : egamma ≤ Real.exp 1 := exp_le_mono _ _ gamma_le_1

/-- ORACLE: spectral-theory/EulerMascheroni.v : egamma_pos. -/
theorem egamma_pos : 0 < egamma := Real.exp_pos _

end TDLean.Spectral.EulerMascheroni
