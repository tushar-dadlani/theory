/-
  TDLean.Spectral.NewmanGN

  ORACLE: spectral-theory/NewmanGN.v

  WHAT THE ROCQ FILE PROVES. For `Re z > 0`, the limit `gN z` of Newman's truncated transform
  `LTN z 0 n = ∫₀ⁿ f(t) e^{−zt} dt` (`f(t) = ψ(eᵗ)e⁻ᵗ − 1`, `NewmanTail.gN`) equals the
  pole-cancelled closed form `gext z = (Φ⁻(z+1) − 1)/(z+1)` (`NewmanGExt.gext`): `gN_eq_gext`.
  Steps: `Un_cv_le_const` (a limit of terms eventually `≤ M` is `≤ M`), `LTNn_cv`,
  `LTN_gN_bound` (`‖LTN z 0 T − gN z‖ ≤ 2(Kup+1)e^{−xT}/x`, `x = Re z`), `LTN_seq_cv`
  (`LTN z 0 Tₘ → gN z` along every divergent `Tₘ ≥ 0`), then `LTN_stepsum`, uniqueness of
  limits against `newman_identity`, and `gext_eq`. All 5 Rocq results are ported with their
  names (Rocq's `Un_cv`/`CUn_cv`/`cv_infty` as `Tendsto`, exact bridges of `DICTIONARY.md`;
  the section hypothesis `Hz` is an argument; `gN` here needs no proof argument).

  REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `gN_eq_gNewman'`: `gN z = gext z = TDLean.PNT.gNewman z` (Newman's `g` of the complete
    PNT proof, `NewmanTail.gN_eq_gNewman`, `NewmanGExt.gext_eq_gNewman`).
  * `LTN_gN_bound_sharp`: the bound with constant `1` instead of `2`.
  * `tendsto_gT_gN`: `TDLean.Newman.gT fNewmanC T z → gN z` as the REAL `T → ∞`.
  * `gN_zero_eq_gext`: at `z = 0`, outside Rocq's `Re z > 0`, still `gN 0 = gext 0 = −γ − 1`:
    this is the Tauberian conclusion of Newman's theorem (`TDLean.PNT.tendsto_integral_fNewman`,
    convergence of `∫₀^∞ (ψ(eᵗ)e⁻ᵗ − 1) dt`), which is where the PNT proof uses `g`.

  FINDINGS. All true as stated, none vacuous (`Re z > 0` is satisfiable). The header's
  "completes brick E4" is accurate for what it claims: it identifies two existing objects
  (in the Lean port both were already identified with `gNewman`, so `gN_eq_gext` is a
  two-line consequence). Nothing new about `Re z = 0` is proved in Rocq.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.NewmanTail
import TDLean.Spectral.NewmanCellSum
import TDLean.Spectral.NewmanIdentity
import TDLean.Spectral.NewmanGExt
import TDLean.PNT.Tauberian

namespace TDLean.Spectral.NewmanGN

open Filter Topology
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.ChebyshevPsiR (Kup_pos)
open TDLean.Spectral.NewmanTransform (LTN LTN_split)
open TDLean.Spectral.NewmanTail (LTNn gN)
open TDLean.Spectral.NewmanGExt (gext)

/-- ORACLE: spectral-theory/NewmanGN.v : Un_cv_le_const.
If `u → l` and `u n ≤ M` for `n ≥ N₀`, then `l ≤ M`. -/
theorem Un_cv_le_const (u : ℕ → ℝ) (l M : ℝ) (N0 : ℕ) (Hcv : Tendsto u atTop (𝓝 l))
    (Hb : ∀ n, N0 ≤ n → u n ≤ M) : l ≤ M :=
  le_of_tendsto Hcv (eventually_atTop.2 ⟨N0, Hb⟩)

/-- ORACLE: spectral-theory/NewmanGN.v : LTNn_cv. `LTN z 0 n → gN z` for `Re z > 0`. -/
theorem LTNn_cv (z : ℂ) (Hz : 0 < z.re) : Tendsto (LTNn z) atTop (𝓝 (gN z)) :=
  NewmanTail.gN_cv z Hz

/-- Sharp form of `LTN_gN_bound`: `‖LTN z 0 T − gN z‖ ≤ (Kup+1) e^{−xT}/x`. -/
theorem LTN_gN_bound_sharp (z : ℂ) (Hz : 0 < z.re) (T : ℝ) (HT : 0 ≤ T) :
    ‖LTN z 0 T le_rfl HT - gN z‖ ≤ (Kup + 1) * Real.exp (-(z.re * T)) / z.re := by
  rw [NewmanTail.gN_eq_gNewman z Hz, norm_sub_rev]
  exact NewmanTail.gN_tail_sharp z Hz T HT

/-- ORACLE: spectral-theory/NewmanGN.v : LTN_gN_bound.
`‖LTN z 0 T − gN z‖ ≤ 2 (Kup + 1) e^{−xT}/x`, `x = Re z > 0`, `T ≥ 0`. -/
theorem LTN_gN_bound (z : ℂ) (Hz : 0 < z.re) (T : ℝ) (HT : 0 ≤ T) :
    ‖LTN z 0 T le_rfl HT - gN z‖ ≤ 2 * (Kup + 1) * Real.exp (-(z.re * T)) / z.re := by
  have h := LTN_gN_bound_sharp z Hz T HT
  have : 0 ≤ (Kup + 1) * Real.exp (-(z.re * T)) / z.re := by
    have := Kup_pos; positivity
  rw [show 2 * (Kup + 1) * Real.exp (-(z.re * T)) / z.re
      = 2 * ((Kup + 1) * Real.exp (-(z.re * T)) / z.re) by ring]
  linarith

/-- ORACLE: spectral-theory/NewmanGN.v : LTN_seq_cv.
`LTN z 0 Tₘ → gN z` along every sequence `Tₘ ≥ 0` with `Tₘ → ∞`, `Re z > 0`. -/
theorem LTN_seq_cv (z : ℂ) (Hz : 0 < z.re) (Ts : ℕ → ℝ) (HT : ∀ M, 0 ≤ Ts M)
    (Hinf : Tendsto Ts atTop atTop) :
    Tendsto (fun M => LTN z 0 (Ts M) le_rfl (HT M)) atTop (𝓝 (gN z)) := by
  have Hmaj : Tendsto (fun M => 2 * (Kup + 1) * Real.exp (-(z.re * Ts M)) / z.re) atTop
      (𝓝 0) := by
    have h := LaplaceFull.exp_neg_cv0 _ (LaplaceFull.cv_infty_scal_pos z.re Hz _ Hinf)
    simpa using (h.const_mul (2 * (Kup + 1))).div_const z.re
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun M => LTN_gN_bound z Hz (Ts M) (HT M)) Hmaj

/-- ORACLE: spectral-theory/NewmanGN.v : gN_eq_gext.
**`gN z = gext z`** for `Re z > 0`: the Laplace transform of Newman's `f` is
`(Φ⁻(z+1) − 1)/(z+1)` (via `LTN_stepsum`, `newman_identity`, `gext_eq`, as in Rocq). -/
theorem gN_eq_gext (z : ℂ) (Hz : 0 < z.re) : gN z = gext z := by
  have HTn : ∀ M : ℕ, (0 : ℝ) ≤ Real.log ((M + 2 : ℕ) : ℝ) :=
    fun M => NewmanCellSum.ln_SS_nonneg (M + 1)
  have Hcv1 := LTN_seq_cv z Hz _ HTn NewmanIdentity.tendsto_log_add_two
  have Hcv2 : Tendsto (fun M => NewmanIdentity.StepSum z M - NewmanIdentity.OneSum z M)
      atTop (𝓝 (gN z)) :=
    Hcv1.congr fun M => NewmanCellSum.LTN_stepsum z M le_rfl (HTn M)
  have HNI := (CSeries.CUn_cv_iff _ _).1 (NewmanIdentity.newman_identity z Hz)
  rw [CSeries.CUn_cv_unique Hcv2 HNI, NewmanGExt.gext_eq z (by simp; linarith)]

/-! ## Beyond Rocq: Newman's `g` of `TDLean.PNT`, and the point `z = 0` -/

/-- `gN z = gext z = TDLean.PNT.gNewman z` for `Re z > 0`. -/
theorem gN_eq_gNewman' (z : ℂ) (Hz : 0 < z.re) :
    gN z = gext z ∧ gext z = TDLean.PNT.gNewman z :=
  ⟨gN_eq_gext z Hz, NewmanGExt.gext_eq_gNewman z (by simp; linarith)⟩

/-- `TDLean.Newman.gT fNewmanC T z → gN z` as the real `T → ∞`, `Re z > 0`. -/
theorem tendsto_gT_gN (z : ℂ) (Hz : 0 < z.re) :
    Tendsto (fun T : ℝ => TDLean.Newman.gT TDLean.PNT.fNewmanC T z) atTop (𝓝 (gN z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have Hmaj : Tendsto (fun T : ℝ => (Kup + 1) * Real.exp (-(z.re * T)) / z.re) atTop
      (𝓝 0) := by
    have h : Tendsto (fun T : ℝ => -(z.re * T)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop Hz)
    simpa using ((Real.tendsto_exp_atBot.comp h).const_mul (Kup + 1)).div_const z.re
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ Hmaj
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [← NewmanTransform.LTN_eq_gT z T hT]
  exact LTN_gN_bound_sharp z Hz T hT

/-- **At `z = 0` (outside Rocq's `Re z > 0`)**: `gN 0 = gext 0 = −γ − 1`. This is the
Tauberian conclusion of Newman's theorem: `∫₀ⁿ (ψ(eᵗ)e⁻ᵗ − 1) dt → gNewman 0`
(`TDLean.PNT.tendsto_integral_fNewman`). -/
theorem gN_zero_eq_gext : gN 0 = gext 0 ∧ gext 0 = -(Real.eulerMascheroniConstant : ℂ) - 1 := by
  refine ⟨?_, NewmanGExt.gext_zero⟩
  have h : Tendsto (LTNn 0) atTop (𝓝 (TDLean.PNT.gNewman 0)) := by
    refine (TDLean.PNT.tendsto_integral_fNewman.comp tendsto_natCast_atTop_atTop).congr
      fun n => ?_
    simp only [Function.comp_apply, LTNn]
    rw [NewmanTransform.LTN_eq_gT]
  rw [NewmanTail.gN, h.limUnder_eq, NewmanGExt.gext_eq_gNewman 0 (by simp)]

end TDLean.Spectral.NewmanGN
