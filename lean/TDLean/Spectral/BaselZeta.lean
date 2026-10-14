/-
  TDLean.Spectral.BaselZeta

  ORACLE: spectral-theory/BaselZeta.v

  What the Rocq file proves. The Basel problem, `ζ(2) = π²/6`, by Cauchy's squeeze: for
  `M = n + 1` and `θ_k = kπ/(2M+1)`, BaselTrig's `cot²x < 1/x² < 1 + cot²x` summed over
  `k = 1..M`, with BaselVieta's `Σ cot² θ_k = M(2M−1)/3`, gives
    `lowb n ≤ zpart n ≤ upb n`   (`zpart_bounds`),
  `lowb n = M(2M−1)/3 · π²/(2M+1)²`, `upb n = 2M(M+1)/3 · π²/(2M+1)²`, both `→ π²/6`
  (`lowb_cv`, `upb_cv`), hence `basel : (the limit of zpart) = π²/6`, where
  `zpart n = Σ_{k ≤ n} 1/(k+1)²` (ZetaConverge).

  Lean statements. Coq's `Un_cv u l` is `Tendsto u atTop (𝓝 l)`; `sum_f_R0 f n` is
  `∑ k ∈ range (n+1), f k`; `INR (S n)` is `((n+1 : ℕ) : ℝ)`; `Rcot` is `Real.cot`. Coq's
  `basel : proj1_sig zeta2_converges = PI²/6` (the limit is a `sig`) becomes: every limit of
  `zpart` is `π²/6` (`basel`), with `zpart → π²/6` (`basel_tendsto`).

  Identifications. `HasSum (fun k => 1/(k+1)²) (π²/6)` (`hasSum_zeta2`), and the repository's
  from-scratch Dirichlet series `TDLean.Zeta.zetaSeries 2 = π²/6` (`zetaSeries_two`), via
  `ZetaConverge.zpart_tendsto_zetaSeries_two`. Mathlib's `hasSum_zeta_two`
  (`Mathlib.NumberTheory.ZetaValues`, banned here) is not used. The limit toolkit is mathlib's:
  `Un_cv_maj_0` is `squeeze_zero_norm`, `Un_cv_scal_0` is `Tendsto.const_mul`,
  `Un_cv_shift` is `tendsto_sub_nhds_zero_iff`, `Un_cv_inv_Sn` is
  `tendsto_one_div_add_atTop_nhds_zero_nat`.

  Findings. All statements are true as stated. The two `Rcot`s (BaselTrig, BaselCotPoly) are
  both `Real.cot`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BaselVieta
import TDLean.Spectral.BaselTrig
import TDLean.Spectral.ZetaConverge

namespace TDLean.Spectral.BaselZeta

open Finset Filter Topology
open TDLean.Spectral.BaselVieta (theta theta_pos theta_lt cot_sq_sum_range)
open TDLean.Spectral.ZetaConverge (zterm zpart zeta2_converges summable_zterm
  zpart_tendsto_zetaSeries_two zetaSeries_two_eq_ofReal)

/-- ORACLE: spectral-theory/BaselZeta.v : Rcot_eq. The two transcribed `Rcot`s agree. -/
theorem Rcot_eq (x : ℝ) : BaselTrig.Rcot x = BaselCotPoly.Rcot x := rfl

/-! ## Limit toolkit -/

/-- ORACLE: spectral-theory/BaselZeta.v : Un_cv_maj_0. -/
theorem Un_cv_maj_0 (a b : ℕ → ℝ) (hab : ∀ n, |a n| ≤ b n) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hab n) hb

/-- ORACLE: spectral-theory/BaselZeta.v : Un_cv_scal_0. -/
theorem Un_cv_scal_0 (a : ℕ → ℝ) (c : ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => c * a n) atTop (𝓝 0) := by
  simpa using ha.const_mul c

/-- ORACLE: spectral-theory/BaselZeta.v : Un_cv_shift. -/
theorem Un_cv_shift (a : ℕ → ℝ) (L : ℝ) (h : Tendsto (fun n => a n - L) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 L) :=
  tendsto_sub_nhds_zero_iff.1 h

/-- ORACLE: spectral-theory/BaselZeta.v : Un_cv_inv_Sn. -/
theorem Un_cv_inv_Sn : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- ORACLE: spectral-theory/BaselZeta.v : SnM_ge1. -/
theorem SnM_ge1 (n : ℕ) : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.le_add_left 1 n

/-! ## The two bounding sequences -/

/-- Transcription of `lowb n = M(2M−1)/3 · π²/(2M+1)²`, `M = n + 1`. -/
noncomputable def lowb (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) / 3 *
    (Real.pi ^ 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 2)

/-- Transcription of `upb n = 2M(M+1)/3 · π²/(2M+1)²`, `M = n + 1`. -/
noncomputable def upb (n : ℕ) : ℝ :=
  2 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 3 *
    (Real.pi ^ 2 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ 2)

/-- ORACLE: spectral-theory/BaselZeta.v : lowb_cv. -/
theorem lowb_cv : Tendsto lowb atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  refine Un_cv_shift _ _ (Un_cv_maj_0 _ (fun n => 7 * Real.pi ^ 2 / 24 * (((n + 1 : ℕ) : ℝ))⁻¹)
    (fun n => ?_) (Un_cv_scal_0 _ _ Un_cv_inv_Sn))
  have hM := SnM_ge1 n
  set M : ℝ := ((n + 1 : ℕ) : ℝ)
  have hP : 0 < Real.pi ^ 2 := by positivity
  have e : lowb n - Real.pi ^ 2 / 6 =
      -(Real.pi ^ 2 * (6 * M + 1) / (6 * (2 * M + 1) ^ 2)) := by
    simp only [lowb, M]; field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  rw [show 7 * Real.pi ^ 2 / 24 * M⁻¹ * (6 * (2 * M + 1) ^ 2) =
    Real.pi ^ 2 * (7 * (2 * M + 1) ^ 2 / (4 * M)) by field_simp; ring]
  apply mul_le_mul_of_nonneg_left _ hP.le
  rw [le_div_iff₀ (by positivity)]; nlinarith

/-- ORACLE: spectral-theory/BaselZeta.v : upb_cv. -/
theorem upb_cv : Tendsto upb atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  refine Un_cv_shift _ _ (Un_cv_maj_0 _ (fun n => Real.pi ^ 2 / 24 * (((n + 1 : ℕ) : ℝ))⁻¹)
    (fun n => ?_) (Un_cv_scal_0 _ _ Un_cv_inv_Sn))
  have hM := SnM_ge1 n
  set M : ℝ := ((n + 1 : ℕ) : ℝ)
  have hP : 0 < Real.pi ^ 2 := by positivity
  have e : upb n - Real.pi ^ 2 / 6 = -(Real.pi ^ 2 / (6 * (2 * M + 1) ^ 2)) := by
    simp only [upb, M]; field_simp; ring
  rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  rw [show Real.pi ^ 2 / 24 * M⁻¹ * (6 * (2 * M + 1) ^ 2) =
    Real.pi ^ 2 * ((2 * M + 1) ^ 2 / (4 * M)) by field_simp; ring]
  apply le_mul_of_one_le_right hP.le
  rw [le_div_iff₀ (by positivity)]; nlinarith

/-! ## The squeeze on `zpart` -/

/-- ORACLE: spectral-theory/BaselZeta.v : cot_sum_val. -/
theorem cot_sum_val (n : ℕ) :
    ∑ k ∈ range (n + 1), Real.cot (theta (n + 1) (k + 1)) ^ 2 =
      ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) - 1) / 3 :=
  cot_sq_sum_range (n + 1)

/-- ORACLE: spectral-theory/BaselZeta.v : zpart_bounds. -/
theorem zpart_bounds (n : ℕ) : lowb n ≤ zpart n ∧ zpart n ≤ upb n := by
  have hM := SnM_ge1 n
  have hpi := Real.pi_pos
  set M : ℝ := ((n + 1 : ℕ) : ℝ) with hMdef
  have hc : ((2 * (n + 1) + 1 : ℕ) : ℝ) = 2 * M + 1 := by rw [hMdef]; push_cast; ring
  have hmid : ∑ k ∈ range (n + 1), 1 / theta (n + 1) (k + 1) ^ 2 =
      (2 * M + 1) ^ 2 / Real.pi ^ 2 * zpart n := by
    rw [zpart, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [theta, zterm, hc]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hb : ∀ k ∈ range (n + 1),
      Real.cot (theta (n + 1) (k + 1)) ^ 2 < 1 / theta (n + 1) (k + 1) ^ 2 ∧
      1 / theta (n + 1) (k + 1) ^ 2 < 1 + Real.cot (theta (n + 1) (k + 1)) ^ 2 := by
    intro k hk
    have hk := mem_range.1 hk
    have := BaselTrig.cot_sq_bounds _ (theta_pos (n + 1) (k + 1) (by omega))
      (theta_lt (n + 1) (k + 1) (by omega))
    simpa only [BaselTrig.Rcot_eq_cot] using this
  have hlow : M * (2 * M - 1) / 3 ≤ (2 * M + 1) ^ 2 / Real.pi ^ 2 * zpart n := by
    rw [← cot_sum_val, ← hmid]; exact sum_le_sum fun k hk => (hb k hk).1.le
  have hup : (2 * M + 1) ^ 2 / Real.pi ^ 2 * zpart n ≤ M + M * (2 * M - 1) / 3 := by
    rw [← hmid]
    refine (sum_le_sum fun k hk => (hb k hk).2.le).trans (le_of_eq ?_)
    rw [sum_add_distrib, cot_sum_val]; simp [hMdef]
  have hP : 0 < Real.pi ^ 2 / (2 * M + 1) ^ 2 := by positivity
  have e : zpart n = Real.pi ^ 2 / (2 * M + 1) ^ 2 *
      ((2 * M + 1) ^ 2 / Real.pi ^ 2 * zpart n) := by
    have : (2 * M + 1) ≠ 0 := by positivity
    field_simp
  constructor
  · rw [e, lowb, ← hMdef, mul_comm (M * (2 * M - 1) / 3)]
    exact mul_le_mul_of_nonneg_left hlow hP.le
  · rw [e, upb, ← hMdef, mul_comm (2 * M * (M + 1) / 3)]
    refine (mul_le_mul_of_nonneg_left hup hP.le).trans (le_of_eq ?_)
    ring

/-! ## The value of ζ(2) -/

/-- `zpart → π²/6`. -/
theorem basel_tendsto : Tendsto zpart atTop (𝓝 (Real.pi ^ 2 / 6)) :=
  BaselTrig.Un_cv_squeeze lowb zpart upb _ lowb_cv upb_cv zpart_bounds

/-- ORACLE: spectral-theory/BaselZeta.v : basel. The limit of `zpart` (whose existence is
`ZetaConverge.zeta2_converges`) is `π²/6`. -/
theorem basel {l : ℝ} (hl : Tendsto zpart atTop (𝓝 l)) : l = Real.pi ^ 2 / 6 :=
  tendsto_nhds_unique hl basel_tendsto

/-- The limit packaged as in Coq: `Classical.choose zeta2_converges = π²/6`. -/
theorem basel_choose : Classical.choose zeta2_converges = Real.pi ^ 2 / 6 :=
  basel (Classical.choose_spec zeta2_converges)

/-- `Σ_{k ≥ 0} 1/(k+1)² = π²/6`. -/
theorem hasSum_zeta2 : HasSum zterm (Real.pi ^ 2 / 6) := by
  have h := summable_zterm.hasSum
  have ht : Tendsto zpart atTop (𝓝 (∑' k, zterm k)) :=
    (h.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  rwa [tendsto_nhds_unique ht basel_tendsto] at h

/-- The repository's from-scratch Dirichlet series: `TDLean.Zeta.zetaSeries 2 = π²/6`. -/
theorem zetaSeries_two : TDLean.Zeta.zetaSeries 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
  rw [zetaSeries_two_eq_ofReal, hasSum_zeta2.tsum_eq]

end TDLean.Spectral.BaselZeta
