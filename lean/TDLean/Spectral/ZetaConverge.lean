/-
  TDLean.Spectral.ZetaConverge

  ORACLE: spectral-theory/ZetaConverge.v

  WHAT IS ACTUALLY PROVED. With `zterm k = 1/(k+1)²` and `zpart N = ∑_{k ≤ N} zterm k`:
  the terms are positive, the partial sums increase, `zpart N ≤ 2 − 1/(N+1)` (telescoping),
  so they are bounded by `2`, and therefore converge (`zeta2_converges`, an existence
  statement; the Coq file returns the limit as a `sig`, here `∃ l`).

  IDENTIFICATIONS. `Un_growing` ↦ `Monotone`, `has_ub` ↦ `BddAbove (range _)`, `Un_cv` ↦
  `Tendsto _ atTop (𝓝 _)`, `growing_cv` ↦ `tendsto_atTop_ciSup`. The limit is identified
  with the repo's from-scratch Dirichlet series `TDLean.Zeta.zetaSeries` at `s = 2`
  (`zpart_tendsto_zetaSeries_two : zpart → (zetaSeries 2).re`, and `zetaSeries 2` is real,
  `zetaSeries_two_eq_ofReal`). The value `π²/6` is NOT proved (as in Coq); mathlib's
  `hasSum_zeta_two` lives in the banned `Mathlib.NumberTheory.ZetaValues`.

  FINDINGS. All statements are correct. The bound `zpart N ≤ 2 − 1/(N+1)` gives the limit
  `≤ 2` (`zeta2_limit_le_two`), and `zpart 0 = 1 ≤` limit.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Zeta.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Order.MonotoneConvergence

namespace TDLean.Spectral.ZetaConverge

open Filter Topology Finset

/-- ORACLE: spectral-theory/ZetaConverge.v : zterm. `1/(k+1)²`. -/
noncomputable def zterm (k : ℕ) : ℝ := (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹

/-- ORACLE: spectral-theory/ZetaConverge.v : zpart. `sum_f_R0 zterm N = ∑_{k=0}^{N}`. -/
noncomputable def zpart (N : ℕ) : ℝ := ∑ k ∈ range (N + 1), zterm k

/-- ORACLE: spectral-theory/ZetaConverge.v : zterm_pos. -/
theorem zterm_pos (k : ℕ) : 0 < zterm k := by unfold zterm; positivity

/-- ORACLE: spectral-theory/ZetaConverge.v : zpart_growing. -/
theorem zpart_growing : Monotone zpart := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [zpart, sum_range_succ _ (n + 1)]
  linarith [zterm_pos (n + 1)]

/-- ORACLE: spectral-theory/ZetaConverge.v : zpart_bound. -/
theorem zpart_bound (N : ℕ) : zpart N ≤ 2 - (((N + 1 : ℕ) : ℝ))⁻¹ := by
  induction N with
  | zero => simp [zpart, zterm]; norm_num
  | succ N ih =>
    rw [zpart, sum_range_succ, ← zpart]
    have hm : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 N
    set m : ℝ := ((N + 1 : ℕ) : ℝ) with hmdef
    have h2 : ((N + 1 + 1 : ℕ) : ℝ) = m + 1 := by push_cast [hmdef]; ring
    have hstep : ((m + 1) ^ 2)⁻¹ ≤ m⁻¹ - (m + 1)⁻¹ := by
      rw [inv_sub_inv (by linarith) (by linarith)]
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    simp only [zterm, h2]
    linarith

/-- ORACLE: spectral-theory/ZetaConverge.v : zpart_ub. -/
theorem zpart_ub : BddAbove (Set.range zpart) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨n, rfl⟩
  have := zpart_bound n
  have : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
  linarith

/-- ORACLE: spectral-theory/ZetaConverge.v : zeta2_converges. Existence of the limit
  (monotone + bounded). -/
theorem zeta2_converges : ∃ l : ℝ, Tendsto zpart atTop (𝓝 l) :=
  ⟨_, tendsto_atTop_ciSup zpart_growing zpart_ub⟩

theorem zeta2_limit_le_two {l : ℝ} (h : Tendsto zpart atTop (𝓝 l)) : l ≤ 2 := by
  refine le_of_tendsto' h fun n => ?_
  have := zpart_bound n
  have : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
  linarith

/-! ### Identification with `TDLean.Zeta.zetaSeries 2` -/

theorem summable_zterm : Summable zterm := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
  exact this.congr fun k => by simp [zterm]

/-- `zetaSeries 2` is the real number `∑ 1/(k+1)²`. -/
theorem zetaSeries_two_eq_ofReal : TDLean.Zeta.zetaSeries 2 = ((∑' k, zterm k : ℝ) : ℂ) := by
  rw [TDLean.Zeta.zetaSeries, Complex.ofReal_tsum]
  have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (2 : ℂ)) :=
    TDLean.Zeta.summable_zetaTerm (by norm_num)
  rw [hs.tsum_eq_zero_add]
  simp [zterm]

/-- The limit of `zpart` is `Re (zetaSeries 2)`. -/
theorem zpart_tendsto_zetaSeries_two :
    Tendsto zpart atTop (𝓝 (TDLean.Zeta.zetaSeries 2).re) := by
  rw [zetaSeries_two_eq_ofReal, Complex.ofReal_re]
  exact (summable_zterm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

end TDLean.Spectral.ZetaConverge
