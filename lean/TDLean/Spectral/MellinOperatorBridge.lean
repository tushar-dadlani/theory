/-
  TDLean.Spectral.MellinOperatorBridge

  ORACLE: spectral-theory/MellinOperatorBridge.v

  WHAT IS PROVED. All 4 Rocq results. The diagonal operator `Z_s = Dmul (z s)` has eigenvalue
  `z s n = n^{−s}` on `e n`, and `mellin s n = ∫₀^∞ t^{s−1} e^{−nt} dt = n^{−s} Γ(s)`
  (`MellinKernel.mellin_scale`), so `mellin s (n+1) = z s (n+1) · Γ(s)` (`mode_mellin`);
  scalars distribute over a list sum (`fold_scal`); `Γ(s) · Tr_N Z_s` is the list sum of
  `Γ(s) z s n` over `n = 1..N` (`trace_mellin_eq`); and for `s > 1`
  `Γ(s) · Tr_N Z_s → Γ(s) ζ(s)` (`mellin_trace_cv`, `ζ` = `Ell2ZetaCont.zeta_cont`).

  TRANSCRIPTION. `fold_right Rplus 0` is `List.sum` (`List.foldr (· + ·) 0`); `seq 1 N` is
  `List.range' 1 N`; `Un_cv` is `Tendsto … atTop (𝓝 ·)`. The positivity witnesses of `Gam`,
  `mellin`, `zeta_cont` are dropped (Lean's are total); `INR (S n)` is `((n + 1 : ℕ) : ℝ)`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `trace_mellin_eq_sum_mellin`: the summands really are the Mellin transforms,
    `Γ(s) · Tr_N Z_s = Σ_{n=1}^{N} mellin s n` (the Rocq comment's claim; `s > 0`).
  * `hasSum_mellin`: `Σ_{n≥1} mellin s n = Γ(s) ζ(s)` as a `HasSum`, `s > 1`.
  * **`integral_rpow_div_exp_sub_one`: `∫₀^∞ t^{s−1}/(e^t − 1) dt = Γ(s) ζ(s)`** for `s > 1`
    (mathlib's `Real.Gamma`, `ζ = Re TDLean.Zeta.zetaSeries`): the heat-kernel representation
    that the Rocq header names but does not prove (Rocq stops at the partial traces).

  FINDINGS. All true as stated, none vacuous. `mellin_trace_cv`'s hypothesis `s ≠ 1` is implied
  by `1 < s`, and `0 < s` likewise. As the Rocq footer says, nothing here relates the operator's
  spectrum to the zeros of `ζ`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2
import TDLean.Spectral.Ell2Zeta
import TDLean.Spectral.Ell2ZetaCont
import TDLean.Spectral.GammaReal
import TDLean.Spectral.MellinKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries

namespace TDLean.Spectral.MellinOperatorBridge

open Real Filter Topology MeasureTheory Set Finset
open TDLean.Spectral.GammaReal (gnk gnk_nonneg' mellin Gam Gam_eq_Gamma mellin_eq_integral)
open TDLean.Spectral.Ell2Zeta (z diag_trace diag_trace_eq sum_Icc_eq_sum_range)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont operator_zeta_eq_cont zeta_cont_eq_zetaSeries)

/-- ORACLE: spectral-theory/MellinOperatorBridge.v : mode_mellin.
`mellin s (n+1) = z s (n+1) · Γ(s)`: the eigenvalue `(n+1)^{−s}` is the Mellin transform / `Γ`. -/
theorem mode_mellin (s : ℝ) (n : ℕ) (Hs : 0 < s) :
    mellin s ((n + 1 : ℕ) : ℝ) = z s (n + 1) * Gam s := by
  rw [MellinKernel.mellin_scale s _ Hs (by positivity), z, if_neg (Nat.succ_ne_zero n)]

/-- ORACLE: spectral-theory/MellinOperatorBridge.v : fold_scal. -/
theorem fold_scal (c : ℝ) (l : List ℝ) : (l.map fun x => c * x).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.sum_cons, ih, mul_add]

/-- ORACLE: spectral-theory/MellinOperatorBridge.v : trace_mellin_eq.
`Γ(s) · Tr_N Z_s = Σ_{n ∈ [1, N]} Γ(s) z s n` (as a list sum over `seq 1 N`). -/
theorem trace_mellin_eq (s : ℝ) (_Hs : 0 < s) (N : ℕ) :
    Gam s * diag_trace (z s) N = ((List.range' 1 N).map fun n => Gam s * z s n).sum := by
  have h : (List.range' 1 N).toFinset = Finset.Icc 1 N := by
    ext n; simp only [List.mem_toFinset, List.mem_range', Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨n - 1, by omega, by omega⟩
  rw [diag_trace_eq, Finset.mul_sum, ← h, List.sum_toFinset _ (List.nodup_range' ..)]

/-- ORACLE: spectral-theory/MellinOperatorBridge.v : mellin_trace_cv.
For `s > 1`, `Γ(s) · Tr_N Z_s → Γ(s) ζ(s)`. -/
theorem mellin_trace_cv (s : ℝ) (_Hs0 : 0 < s) (_Hs1 : s ≠ 1) (H : 1 < s) :
    Tendsto (fun N => Gam s * diag_trace (z s) N) atTop (𝓝 (Gam s * zeta_cont s)) :=
  (operator_zeta_eq_cont s H).const_mul (Gam s)

/-! ## Beyond Rocq -/

/-- The summands are the Mellin transforms: `Γ(s) · Tr_N Z_s = Σ_{n=1}^{N} mellin s n`. -/
theorem trace_mellin_eq_sum_mellin (s : ℝ) (Hs : 0 < s) (N : ℕ) :
    Gam s * diag_trace (z s) N = ∑ n ∈ Finset.Icc 1 N, mellin s n := by
  rw [diag_trace_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (Finset.mem_Icc.1 hn).1; omega⟩
  rw [mode_mellin s m Hs, mul_comm]

/-- `Σ_{n≥0} z s (n+1) = ζ(s)` as a `HasSum`, `s > 1`. -/
theorem hasSum_z_succ (s : ℝ) (H : 1 < s) : HasSum (fun n : ℕ => z s (n + 1)) (zeta_cont s) := by
  have hnn : ∀ n : ℕ, 0 ≤ z s (n + 1) := fun n => (Ell2Zeta.z_bounds s _ (by linarith)).1
  refine (hasSum_iff_tendsto_nat_of_nonneg hnn _).2 ((operator_zeta_eq_cont s H).congr fun N => ?_)
  have hz0 : z s 0 = 0 := by simp [z]
  rw [diag_trace_eq, sum_Icc_eq_sum_range _ hz0, Finset.sum_range_succ', hz0, add_zero]

/-- `Σ_{n≥1} mellin s n = Γ(s) ζ(s)`, `s > 1`. -/
theorem hasSum_mellin (s : ℝ) (H : 1 < s) :
    HasSum (fun n : ℕ => mellin s ((n + 1 : ℕ) : ℝ)) (Gam s * zeta_cont s) := by
  have := (hasSum_z_succ s H).mul_left (Gam s)
  refine this.congr_fun fun n => ?_
  rw [mode_mellin s n (by linarith), mul_comm]

private theorem integrableOn_gnk_Ioi0 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (gnk a c) (Ioi 0) := by
  have h2 : IntegrableOn (gnk a c) (Ioi 1) :=
    (GammaReal.integrableOn_gtk a c hc).congr_fun (fun t ht => by
      simp only [GammaReal.gtk, gnk, MellinElem.clamp_id t (le_of_lt ht)]) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (GammaReal.integrableOn_gnk_Ioc a c ha hc.le).union h2

/-- `Σ_{n≥0} e^{−(n+1)t} = 1/(e^t − 1)` for `t > 0`. -/
private theorem tsum_exp_neg_succ (t : ℝ) (ht : 0 < t) :
    ∑' n : ℕ, exp (-(((n + 1 : ℕ) : ℝ) * t)) = 1 / (exp t - 1) := by
  have hr0 : 0 ≤ exp (-t) := (exp_pos _).le
  have hr1 : exp (-t) < 1 := exp_lt_one_iff.2 (by linarith)
  have hterm : ∀ n : ℕ, exp (-(((n + 1 : ℕ) : ℝ) * t)) = exp (-t) * exp (-t) ^ n := by
    intro n
    rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, exp_neg]
  have h1 : 1 < exp t := one_lt_exp_iff.2 ht
  field_simp

/-- **`∫₀^∞ t^{s−1}/(e^t − 1) dt = Γ(s) ζ(s)`** for `s > 1` (`Real.Gamma`, `zeta_cont`). -/
theorem integral_rpow_div_exp_sub_one (s : ℝ) (H : 1 < s) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (exp t - 1) = Real.Gamma s * zeta_cont s := by
  have hs : 0 < s := by linarith
  set F : ℕ → ℝ → ℝ := fun n => gnk s ((n + 1 : ℕ) : ℝ)
  have hF_int : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n =>
    integrableOn_gnk_Ioi0 s _ hs (by positivity)
  have hF_eq : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ = mellin s ((n + 1 : ℕ) : ℝ) := by
    intro n
    rw [mellin_eq_integral s _ hs (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Real.norm_of_nonneg (gnk_nonneg' _ _ (le_of_lt ht))]; rfl
  have hsum : Summable fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    simp_rw [hF_eq]; exact (hasSum_mellin s H).summable
  have key := integral_tsum_of_summable_integral_norm hF_int hsum
  have hL : ∑' n, ∫ t in Ioi (0 : ℝ), F n t = Gam s * zeta_cont s := by
    rw [← (hasSum_mellin s H).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [← hF_eq n]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Real.norm_of_nonneg (gnk_nonneg' _ _ (le_of_lt ht))]
  rw [← Gam_eq_Gamma s hs, ← hL, key]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [F, gnk]
  rw [tsum_mul_left, tsum_exp_neg_succ t ht, mul_one_div]

/-- The same with `ζ(s) = Re TDLean.Zeta.zetaSeries s`. -/
theorem integral_rpow_div_exp_sub_one_zetaSeries (s : ℝ) (H : 1 < s) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) / (exp t - 1)
      = Real.Gamma s * (TDLean.Zeta.zetaSeries s).re := by
  rw [integral_rpow_div_exp_sub_one s H, zeta_cont_eq_zetaSeries H]

end TDLean.Spectral.MellinOperatorBridge
