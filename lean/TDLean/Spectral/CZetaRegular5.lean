/-
  TDLean.Spectral.CZetaRegular5

  ORACLE: spectral-theory/CZetaRegular5.v

  WHAT THE ROCQ FILE PROVES. The limit of the Euler–Maclaurin difference series at the pole:
  `G(s) = ∑ gtermC s n → ellsum` as `s → 1` (`G_limit`, ε-δ form, over the limit of
  `CZetaTerm.gtermC_cv`). The proof is an ε/3 argument: the uniform majorant
  `|gtermC s n| ≤ Bmaj n = 3 (n+1)^{−3/2}` for `|s − 1| ≤ 1/2` (`gtermC_unif_bound`, with
  `∑ Bmaj` convergent, `Bmaj_cv`) controls the tail through
  `CZetaRegular4.cseries_remainder_bound`, and the finite head converges termwise
  (`finite_sum_limit`, from `CZetaRegular3.gtermC_term_limit`). Helpers: `lnbase_nonneg`,
  `Rpower_exp_le` (`a ↦ base^a` monotone for `base ≥ 1`), `sum_scal3`, `INR_S_ge1`,
  `Cpsum_minus`, `RtoC_minus`, `RtoC_Cpsum`, `Cmod_minus3`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. Rocq `ln`, `Rpower` are `Real.log`, `rpow` on the
  positive arguments used (`CoqReals.ln_of_pos`, `Rpower_eq_rpow`; `Bmaj_coq`); `Cpsum`,
  `sum_f_R0` are the Rocq transcriptions of `CSeries`/`CoqReals`. The `proj1_sig` of
  `gtermC_cv` is any `G` with `Cseries_cv (gtermC s) G`; it is unique and equals the
  repository's `TDLean.Zeta.zetaDiffSum s` (`Cseries_cv_gtermC_eq`). `ellsum` is Euler's
  constant γ (`CZetaRegular2.ellsum_eq_eulerMascheroniConstant`). So `G_limit` is the
  continuity at `1` of the repository's holomorphic `zetaDiffSum` together with
  `zetaDiffSum 1 = γ` (`CZetaRegular3`): `Tendsto zetaDiffSum (𝓝 1) (𝓝 γ)`
  (`zetaDiffSum_tendsto_ellsum`), i.e. `ζ(s) − 1/(s−1) → γ` with
  `ζ = TDLean.Zeta.zetaCont` (`zetaCont_sub_pole_tendsto`). The Lean proof of `G_limit`
  goes this way; the Rocq ε/3 ingredients are all proved as well.

  FINDINGS. All true as stated. `G_limit` is the constant term of the Laurent expansion of ζ
  at `1`, already available in the repository once `zetaDiffSum` is known holomorphic.
  `gtermC_unif_bound`'s constant `3` is `2 · 3/2`; the sharp bound `‖gtermC‖ ≤ |s|(n+1)^{…}`
  (`CZetaTerm.norm_gtermC_le`) gives `3/2` (`gtermC_unif_bound_sharp`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaRegular3
import TDLean.Spectral.CZetaRegular4

namespace TDLean.Spectral.CZetaRegular5

open Complex Finset Filter Topology TDLean.Spectral.CoqReals TDLean.Spectral.CSeries
  TDLean.Spectral.CZetaTerm TDLean.Spectral.CZetaRegular2 TDLean.Spectral.CZetaRegular3

/-! ## Helpers -/

/-- ORACLE: spectral-theory/CZetaRegular5.v : lnbase_nonneg. -/
theorem lnbase_nonneg (base : ℝ) (hb : 1 ≤ base) : 0 ≤ Real.log base := Real.log_nonneg hb

/-- ORACLE: spectral-theory/CZetaRegular5.v : Rpower_exp_le. -/
theorem Rpower_exp_le (base x y : ℝ) (hb : 1 ≤ base) (hxy : x ≤ y) : base ^ x ≤ base ^ y :=
  Real.rpow_le_rpow_of_exponent_le hb hxy

/-- ORACLE (definition): spectral-theory/CZetaRegular5.v : Bmaj. `3 (n+1)^{−3/2}`. -/
noncomputable def Bmaj (n : ℕ) : ℝ := 3 * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))

/-- `Bmaj` with Rocq's `Rpower`. -/
theorem Bmaj_coq (n : ℕ) : Bmaj n = 3 * Rpower ((n : ℝ) + 1) (-(3 / 2)) := by
  rw [Bmaj, Rpower_eq_rpow (by positivity)]

/-- ORACLE: spectral-theory/CZetaRegular5.v : sum_scal3. -/
theorem sum_scal3 (f : ℕ → ℝ) (N : ℕ) :
    sum_f_R0 (fun n => 3 * f n) N = 3 * sum_f_R0 f N := by
  rw [sum_f_R0_eq, sum_f_R0_eq, mul_sum]

theorem summable_Bmaj : Summable Bmaj :=
  (summable_pseries (3 / 2) (by norm_num)).mul_left 3

/-- ORACLE: spectral-theory/CZetaRegular5.v : Bmaj_cv. -/
theorem Bmaj_cv : ∃ TB, Tendsto (fun N => ∑ n ∈ range (N + 1), Bmaj n) atTop (𝓝 TB) :=
  ⟨_, (tendsto_add_atTop_iff_nat 1).2 summable_Bmaj.hasSum.tendsto_sum_nat⟩

/-- ORACLE: spectral-theory/CZetaRegular5.v : INR_S_ge1. -/
theorem INR_S_ge1 (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 1 := by simp

/-- For `|s − 1| ≤ 1/2`: `1/2 ≤ Re s` and `|s| ≤ 3/2`. -/
theorem re_norm_of_near_one {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 2) : 1 / 2 ≤ s.re ∧ ‖s‖ ≤ 3 / 2 := by
  constructor
  · have h := (abs_le.mp ((Complex.abs_re_le_norm (s - 1)).trans hs)).1
    simp at h; linarith
  · calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [norm_one]; linarith

/-- The sharp form: `‖gtermC s n‖ ≤ (3/2)(n+1)^{−3/2}` for `|s − 1| ≤ 1/2`, `s ≠ 1`. -/
theorem gtermC_unif_bound_sharp (s : ℂ) (n : ℕ) (hs : ‖s - 1‖ ≤ 1 / 2) (h1 : 1 - s ≠ 0) :
    ‖gtermC s n‖ ≤ 3 / 2 * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hre, hn⟩ := re_norm_of_near_one hs
  refine (norm_gtermC_le s n (by linarith) h1).trans ?_
  exact mul_le_mul hn (Rpower_exp_le _ _ _ (INR_S_ge1 n) (by linarith)) (by positivity)
    (by norm_num)

/-- ORACLE: spectral-theory/CZetaRegular5.v : gtermC_unif_bound. -/
theorem gtermC_unif_bound (s : ℂ) (n : ℕ) (hs : ‖s - 1‖ ≤ 1 / 2) (h1 : 1 - s ≠ 0) :
    ‖gtermC s n‖ ≤ Bmaj n := by
  refine (gtermC_unif_bound_sharp s n hs h1).trans ?_
  rw [Bmaj]
  have : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by positivity
  linarith

/-- ORACLE: spectral-theory/CZetaRegular5.v : Cpsum_minus. -/
theorem Cpsum_minus (a b : ℕ → ℂ) (N : ℕ) :
    Cpsum (fun k => a k - b k) N = Cpsum a N - Cpsum b N := by
  rw [Cpsum_eq, Cpsum_eq, Cpsum_eq, sum_sub_distrib]

/-- ORACLE: spectral-theory/CZetaRegular5.v : RtoC_minus. -/
theorem RtoC_minus (a b : ℝ) : ((a - b : ℝ) : ℂ) = (a : ℂ) - b := ofReal_sub a b

/-- ORACLE: spectral-theory/CZetaRegular5.v : RtoC_Cpsum. -/
theorem RtoC_Cpsum (f : ℕ → ℝ) (N : ℕ) :
    Cpsum (fun k => (f k : ℂ)) N = ((sum_f_R0 f N : ℝ) : ℂ) := by
  rw [Cpsum_eq, sum_f_R0_eq]; push_cast; rfl

/-- ORACLE: spectral-theory/CZetaRegular5.v : Cmod_minus3. -/
theorem Cmod_minus3 (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ :=
  norm_sub_le_norm_sub_add_norm_sub a b c

/-! ## The finite head and the limit -/

/-- ORACLE: spectral-theory/CZetaRegular5.v : finite_sum_limit. -/
theorem finite_sum_limit (M : ℕ) (eps : ℝ) (heps : 0 < eps) : ∃ del, 0 < del ∧
    ∀ s : ℂ, ‖s - 1‖ < del → s - 1 ≠ 0 →
      sum_f_R0 (fun k => ‖gtermC s k - ((ell k : ℝ) : ℂ)‖) M < eps := by
  have ht : Tendsto (fun s => ∑ k ∈ range (M + 1), ‖gtermC s k - ((ell k : ℝ) : ℂ)‖)
      (𝓝[≠] 1) (𝓝 0) := by
    have := tendsto_finset_sum (range (M + 1)) fun k _ =>
      ((gtermC_tendsto_ell k).sub_const ((ell k : ℝ) : ℂ)).norm
    simpa using this
  obtain ⟨del, hdel, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 ht eps heps
  refine ⟨del, hdel, fun s hs hne => ?_⟩
  have hs' : s ∈ ({1}ᶜ : Set ℂ) := fun h => hne (by rw [Set.mem_singleton_iff.1 h]; ring)
  have := h hs' (by rwa [dist_eq_norm])
  rw [Real.dist_eq, sub_zero] at this
  rw [sum_f_R0_eq]
  exact (le_abs_self _).trans_lt this

/-- The Rocq limit `proj1_sig (gtermC_cv s …)` is the repository's `zetaDiffSum s`. -/
theorem Cseries_cv_gtermC_eq (s : ℂ) (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0) (G : ℂ)
    (hG : Cseries_cv (gtermC s) G) : G = TDLean.Zeta.zetaDiffSum s :=
  tendsto_nhds_unique ((Cseries_cv_iff _ _).1 hG) (gtermC_hasSum s hs0 hs1).tendsto_sum_nat

/-- `zetaDiffSum s → ellsum = γ` as `s → 1` (continuity of the holomorphic `zetaDiffSum`). -/
theorem zetaDiffSum_tendsto_ellsum :
    Tendsto TDLean.Zeta.zetaDiffSum (𝓝 1) (𝓝 ((ellsum : ℝ) : ℂ)) := by
  have hc := (TDLean.Zeta.differentiableAt_zetaDiffSum (s₀ := 1) (by simp)).continuousAt
  rw [ContinuousAt, zetaDiffSum_one_eq_eulerMascheroni] at hc
  rwa [ellsum_eq_eulerMascheroniConstant]

/-- ORACLE: spectral-theory/CZetaRegular5.v : G_limit. Every limit `G` of `∑ gtermC s n`
    (Rocq's `proj1_sig (gtermC_cv s H0 H1)`) is within `ε` of `ellsum` once `|s − 1| < δ`. -/
theorem G_limit (eps : ℝ) (heps : 0 < eps) : ∃ del, 0 < del ∧
    ∀ s : ℂ, 0 < s.re → 1 - s ≠ 0 → ‖s - 1‖ < del →
      ∀ G, Cseries_cv (gtermC s) G → ‖G - ((ellsum : ℝ) : ℂ)‖ < eps := by
  obtain ⟨del, hdel, h⟩ := Metric.tendsto_nhds_nhds.1 zetaDiffSum_tendsto_ellsum eps heps
  refine ⟨del, hdel, fun s hs0 hs1 hs G hG => ?_⟩
  rw [Cseries_cv_gtermC_eq s hs0 hs1 G hG, ← dist_eq_norm]
  exact h (by rwa [dist_eq_norm])

/-- In terms of the repository's ζ: `ζ(s) − 1/(s−1) → γ` as `s → 1`. -/
theorem zetaCont_sub_pole_tendsto :
    Tendsto (fun s => TDLean.Zeta.zetaCont s - 1 / (s - 1)) (𝓝 1)
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  have h := zetaDiffSum_tendsto_ellsum
  rw [ellsum_eq_eulerMascheroniConstant] at h
  refine h.congr fun s => ?_
  rw [TDLean.Zeta.zetaCont]; ring

end TDLean.Spectral.CZetaRegular5
