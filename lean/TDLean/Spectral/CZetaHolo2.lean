/-
  TDLean.Spectral.CZetaHolo2

  ORACLE: spectral-theory/CZetaHolo2.v

  WHAT THE ROCQ FILE PROVES. One order up from `CZetaHolo.sum_deriv`: the series
  `G'(w) = ∑ dgtermC w n` is differentiable at every `z` with `Re z > 0`, `z ≠ 1`, with
  derivative the limit `∑ d2gtermC z n` chosen by `CZetaDeriv4.d2gtermC_cv` (`sum_deriv2`,
  Rocq's ε–δ form over convergence witnesses). The route:
  * along `t ↦ z + t h`, the real and imaginary parts of `dgtermC · n` have derivatives
    `(d2gtermC · h)` and `(d3gtermC · h · h)` (`line_phi'_Re2/Im2`, `line_phi''_Re2/Im2`), so
    the order-2 mean-value bound `CexpRemainder.order2_bound` gives `remainder_Re2/Im2`;
  * `∑ (3 log²(n+2) + log³(n+2) M)(n+1)^{−q−1}` converges for `q > 0`, `M ≥ 0`
    (`weighted_pseries_cv2`);
  * the weight `W2summand z n` bounds `d3gtermC` on the segment (`seg_d3_bound`), so each
    term's remainder is `≤ 4 W2summand z n ‖h‖²` (`Rn_bound2`); domination of nonnegative
    series concludes.
  All 11 Rocq results (and the definition `W2summand`) are ported.

  TRANSCRIPTION. As in `CZetaHolo`: `C` is `ℂ`, `Cmod` is `‖·‖`, `is_Cderiv` /
  `derivable_pt_lim` are `HasDerivAt`, Rocq `ln`/`Rpower` at positive arguments are
  `Real.log`/`rpow` (`W2summand_coq`), `{T | Un_cv (sum_f_R0 f) T}` is
  `∃ T, Tendsto (∑ range (N+1)) …`, `proj1_sig (d2gtermC_cv …)` is `Classical.choose`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `∑ dgtermC w n = (zetaDiffSum)'(w)`
  (`CZetaDeriv3.hasSum_dgtermC`) and `∑ d2gtermC z n = (zetaDiffSum)''(z)`
  (`CZetaDeriv4.hasSum_d2gtermC`), where `zetaDiffSum` is holomorphic on `Re > 0`
  (`TDLean.Zeta.differentiableOn_zetaDiffSum`). Hence
  `HasDerivAt (fun w => ∑' n, dgtermC w n) (∑' n, d2gtermC z n) z`
  (`hasDerivAt_tsum_dgtermC`) and, with the pole, for the repository's continuation
  `ζ = TDLean.Zeta.zetaCont`: `HasDerivAt (deriv zetaCont) (2/(z−1)³ + ∑' n, d2gtermC z n) z`
  (`deriv_zetaCont_hasDerivAt`; compare `CZetaHolo.zetaCont_hasDerivAt`,
  `CZetaDeriv4.deriv_deriv_zetaCont`). `sum_deriv2` is proved from these, not by re-running
  Rocq's domination; the domination lemmas are all proved as stated. `weighted_pseries_cv2`
  follows from `CZetaTerm3.summable_d3bound` at `s = q + M i`.

  FINDINGS. All true as stated. As for `CZetaHolo.sum_deriv`, Rocq's margins `‖h‖ < 1`,
  `‖h‖ < Re z/2` serve only the domination route. Nothing here concerns ζ's zeros.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaHolo
import TDLean.Spectral.CZetaDeriv4
import TDLean.Spectral.CZetaTerm3

namespace TDLean.Spectral.CZetaHolo2

open Complex Finset Filter Topology Set TDLean.Spectral.CoqReals TDLean.Spectral.CZetaTerm
  TDLean.Spectral.CZetaTerm2 TDLean.Spectral.CZetaDeriv2 TDLean.Spectral.CZetaDeriv5
  TDLean.Spectral.CZetaTerm3 TDLean.Spectral.CZetaHolo

/-- ORACLE (definition): spectral-theory/CZetaHolo2.v : W2summand.
The `log³`-weighted segment weight `(3 log²(n+2) + log³(n+2)(‖z‖+1))(n+1)^{−Re z/2 − 1}`. -/
noncomputable def W2summand (z : ℂ) (n : ℕ) : ℝ :=
  (3 * (Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))
    + Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) * (‖z‖ + 1))
    * ((n : ℝ) + 1) ^ (-(z.re / 2) - 1)

/-- `W2summand` with Rocq's `ln`, `Rpower`. -/
theorem W2summand_coq (z : ℂ) (n : ℕ) :
    W2summand z n = (3 * (ln ((n : ℝ) + 2) * ln ((n : ℝ) + 2))
      + ln ((n : ℝ) + 2) * ln ((n : ℝ) + 2) * ln ((n : ℝ) + 2) * (‖z‖ + 1))
      * Rpower ((n : ℝ) + 1) (-(z.re / 2) - 1) := by
  rw [W2summand, ln_of_pos (by positivity), Rpower_eq_rpow (by positivity)]

/-- ORACLE: spectral-theory/CZetaHolo2.v : W2summand_nonneg. -/
theorem W2summand_nonneg (z : ℂ) (n : ℕ) : 0 ≤ W2summand z n := by
  have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  rw [W2summand]; positivity

/-- ORACLE: spectral-theory/CZetaHolo2.v : weighted_pseries_cv2.
`∑ (3 log²(n+2) + log³(n+2) M)(n+1)^{−q−1}` converges for `q > 0`, `M ≥ 0`. -/
theorem weighted_pseries_cv2 (q M : ℝ) (hq : 0 < q) (hM : 0 ≤ M) :
    ∃ T, Tendsto (fun N => ∑ n ∈ range (N + 1),
      (3 * (Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))
        + Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) * M)
        * ((n : ℝ) + 1) ^ (-q - 1)) atTop (𝓝 T) := by
  set s : ℂ := (q : ℂ) + (M : ℂ) * I
  have hsre : s.re = q := by simp [s]
  have hsM : M ≤ ‖s‖ := by
    have := Complex.abs_im_le_norm s
    have him : s.im = M := by simp [s]
    rw [him] at this
    exact (le_abs_self M).trans this
  have hsum : Summable fun n : ℕ =>
      (3 * (Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))
        + Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) * M)
        * ((n : ℝ) + 1) ^ (-q - 1) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (summable_d3bound s (by rw [hsre]; exact hq))
    · have : 0 ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
      positivity
    · have : 0 ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
      rw [d3bound, hsre]
      gcongr
  exact ⟨_, (tendsto_add_atTop_iff_nat 1).2 hsum.hasSum.tendsto_sum_nat⟩

/-! ## The per-term remainder along the segment -/

section Remainder2

variable (z h : ℂ) (n : ℕ) (Hseg : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → 1 - (z + t * h) ≠ 0)
include Hseg

/-- ORACLE: spectral-theory/CZetaHolo2.v : line_phi'_Re2. -/
theorem line_phi'_Re2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => (dgtermC (z + u * h) n).re) (d2gtermC (z + t * h) n * h).re t :=
  CDerivLine.is_Cderiv_line_Re (dgtermC_sderiv _ n (Hseg t ht))

/-- ORACLE: spectral-theory/CZetaHolo2.v : line_phi''_Re2. -/
theorem line_phi''_Re2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => (d2gtermC (z + u * h) n * h).re)
      (d3gtermC (z + t * h) n * h * h).re t :=
  CDerivLine.is_Cderiv_line_Re (F := fun w => d2gtermC w n * h)
    (Cderiv_mul_const_r h (d2gtermC_sderiv _ n (Hseg t ht)))

/-- ORACLE: spectral-theory/CZetaHolo2.v : line_phi'_Im2. -/
theorem line_phi'_Im2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => (dgtermC (z + u * h) n).im) (d2gtermC (z + t * h) n * h).im t :=
  CDerivLine.is_Cderiv_line_Im (dgtermC_sderiv _ n (Hseg t ht))

/-- ORACLE: spectral-theory/CZetaHolo2.v : line_phi''_Im2. -/
theorem line_phi''_Im2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => (d2gtermC (z + u * h) n * h).im)
      (d3gtermC (z + t * h) n * h * h).im t :=
  CDerivLine.is_Cderiv_line_Im (F := fun w => d2gtermC w n * h)
    (Cderiv_mul_const_r h (d2gtermC_sderiv _ n (Hseg t ht)))

/-- ORACLE: spectral-theory/CZetaHolo2.v : remainder_Re2. -/
theorem remainder_Re2 (Bn : ℝ) (hBn : 0 ≤ Bn)
    (Hbd : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ‖d3gtermC (z + t * h) n‖ ≤ Bn) :
    |(dgtermC (z + ((1 : ℝ) : ℂ) * h) n).re - (dgtermC (z + ((0 : ℝ) : ℂ) * h) n).re
      - (d2gtermC (z + ((0 : ℝ) : ℂ) * h) n * h).re| ≤ Bn * (‖h‖ * ‖h‖) :=
  CexpRemainder.order2_bound (fun u : ℝ => (dgtermC (z + u * h) n).re)
    (fun t => (d2gtermC (z + t * h) n * h).re) (fun t => (d3gtermC (z + t * h) n * h * h).re)
    _ (by positivity) (line_phi'_Re2 z h n Hseg) (line_phi''_Re2 z h n Hseg) fun t ht => by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, ← mul_assoc]
      gcongr; exact Hbd t ht

/-- ORACLE: spectral-theory/CZetaHolo2.v : remainder_Im2. -/
theorem remainder_Im2 (Bn : ℝ) (hBn : 0 ≤ Bn)
    (Hbd : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ‖d3gtermC (z + t * h) n‖ ≤ Bn) :
    |(dgtermC (z + ((1 : ℝ) : ℂ) * h) n).im - (dgtermC (z + ((0 : ℝ) : ℂ) * h) n).im
      - (d2gtermC (z + ((0 : ℝ) : ℂ) * h) n * h).im| ≤ Bn * (‖h‖ * ‖h‖) :=
  CexpRemainder.order2_bound (fun u : ℝ => (dgtermC (z + u * h) n).im)
    (fun t => (d2gtermC (z + t * h) n * h).im) (fun t => (d3gtermC (z + t * h) n * h * h).im)
    _ (by positivity) (line_phi'_Im2 z h n Hseg) (line_phi''_Im2 z h n Hseg) fun t ht => by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_mul, ← mul_assoc]
      gcongr; exact Hbd t ht

end Remainder2

/-! ## The segment-uniform bound -/

/-- ORACLE: spectral-theory/CZetaHolo2.v : seg_d3_bound. -/
theorem seg_d3_bound (z h : ℂ) (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (Hz : 0 < z.re)
    (Hh1 : ‖h‖ < z.re / 2) (Hh2 : ‖h‖ < ‖z - 1‖ / 2) (Hh3 : ‖h‖ < 1) :
    ‖d3gtermC (z + t * h) n‖ ≤ 2 * W2summand z n := by
  have HRe := seg_Re z h t ht Hh1
  have Hne := seg_ne1 z h t ht Hh2
  have Hlnb : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  have HsM : ‖z + t * h‖ ≤ ‖z‖ + 1 := by
    have := norm_ofReal_mul_le ht h
    linarith [norm_add_le z ((t : ℂ) * h)]
  refine (Cmod_d3gtermC_bound _ n (by linarith) Hne).trans ?_
  rw [d3bound, W2summand]
  have hb1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  gcongr
  · exact hb1

/-- ORACLE: spectral-theory/CZetaHolo2.v : Rn_bound2.
The per-term remainder bound for `dgtermC` with the segment-uniform weight. -/
theorem Rn_bound2 (z h : ℂ) (n : ℕ) (Hz : 0 < z.re) (Hh1 : ‖h‖ < z.re / 2)
    (Hh2 : ‖h‖ < ‖z - 1‖ / 2) (Hh3 : ‖h‖ < 1) :
    ‖dgtermC (z + h) n - dgtermC z n - d2gtermC z n * h‖ ≤
      4 * W2summand z n * (‖h‖ * ‖h‖) := by
  have Hseg : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → 1 - (z + t * h) ≠ 0 :=
    fun t ht => seg_ne1 z h t ht Hh2
  have Hbd : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ‖d3gtermC (z + t * h) n‖ ≤ 2 * W2summand z n :=
    fun t ht => seg_d3_bound z h n t ht Hz Hh1 Hh2 Hh3
  have HW0 : 0 ≤ 2 * W2summand z n := by linarith [W2summand_nonneg z n]
  have HRe := remainder_Re2 z h n Hseg _ HW0 Hbd
  have HIm := remainder_Im2 z h n Hseg _ HW0 Hbd
  rw [seg_pt_1, seg_pt_0] at HRe HIm
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im] at HRe HIm ⊢
  linarith

/-! ## The derivative of `∑ dgtermC` -/

/-- The limit chosen by `d2gtermC_cv` is `(zetaDiffSum)''(z)`. -/
theorem choose_d2gtermC_cv (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) :
    Classical.choose (CZetaDeriv4.d2gtermC_cv z H0 H1) =
      deriv (deriv TDLean.Zeta.zetaDiffSum) z := by
  have h1 := (CSeries.Cseries_cv_iff _ _).1
    (Classical.choose_spec (CZetaDeriv4.d2gtermC_cv z H0 H1))
  exact tendsto_nhds_unique h1 (CZetaDeriv4.hasSum_d2gtermC z H0 H1).tendsto_sum_nat

/-- Any `Cseries_cv` limit of `dgtermC s` is `(zetaDiffSum)'(s)`. -/
theorem Cseries_cv_dgtermC_eq {s V : ℂ} (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0)
    (hV : CSeries.Cseries_cv (dgtermC s) V) : V = deriv TDLean.Zeta.zetaDiffSum s :=
  tendsto_nhds_unique ((CSeries.Cseries_cv_iff _ _).1 hV)
    (CZetaDeriv3.hasSum_dgtermC s hs0 hs1).tendsto_sum_nat

/-- `(zetaDiffSum)'` is differentiable on `Re > 0`, with derivative `(zetaDiffSum)''`. -/
theorem hasDerivAt_deriv_zetaDiffSum {z : ℂ} (H0 : 0 < z.re) :
    HasDerivAt (deriv TDLean.Zeta.zetaDiffSum)
      (deriv (deriv TDLean.Zeta.zetaDiffSum) z) z := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((TDLean.Zeta.differentiableOn_zetaDiffSum.deriv hopen).differentiableAt
    (hopen.mem_nhds H0)).hasDerivAt

/-- `w ↦ ∑' n, dgtermC w n` has derivative `∑' n, d2gtermC z n` at `z` (`Re z > 0`,
`z ≠ 1`): the honest `HasDerivAt` form of `sum_deriv2`. -/
theorem hasDerivAt_tsum_dgtermC (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) :
    HasDerivAt (fun w => ∑' n, dgtermC w n) (∑' n, d2gtermC z n) z := by
  rw [(CZetaDeriv4.hasSum_d2gtermC z H0 H1).tsum_eq]
  refine (hasDerivAt_deriv_zetaDiffSum H0).congr_of_eventuallyEq ?_
  have hU : IsOpen ({w : ℂ | 0 < w.re} ∩ {w | w ≠ 1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hz : z ∈ {w : ℂ | 0 < w.re} ∩ {w | w ≠ 1} := ⟨H0, fun h => H1 (by rw [h]; ring)⟩
  filter_upwards [hU.mem_nhds hz] with w hw
  exact (CZetaDeriv3.hasSum_dgtermC w hw.1 fun h => hw.2 (by linear_combination -h)).tsum_eq

/-- For the repository's continuation `ζ = TDLean.Zeta.zetaCont`:
`HasDerivAt ζ' (2/(z−1)³ + ∑' n, d2gtermC z n) z` on `Re z > 0`, `z ≠ 1`. -/
theorem deriv_zetaCont_hasDerivAt (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) :
    HasDerivAt (deriv TDLean.Zeta.zetaCont) (2 / (z - 1) ^ 3 + ∑' n, d2gtermC z n) z := by
  rw [← CZetaDeriv4.deriv_deriv_zetaCont z H0 H1]
  set U : Set ℂ := {w : ℂ | 0 < w.re} ∩ {w | w ≠ 1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hz : z ∈ U := ⟨H0, fun h => H1 (by rw [h]; ring)⟩
  have hD : DifferentiableOn ℂ TDLean.Zeta.zetaCont U := fun w hw =>
    (TDLean.Zeta.differentiableAt_zetaCont hw.1 hw.2).differentiableWithinAt
  exact ((hD.deriv hU).differentiableAt (hU.mem_nhds hz)).hasDerivAt

/-- ORACLE: spectral-theory/CZetaHolo2.v : sum_deriv2.
The series `G'(w) = ∑ dgtermC w n` is differentiable at `z` with derivative the chosen limit
`D2 = ∑ d2gtermC z n`, stated over the convergence witnesses. -/
theorem sum_deriv2 (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) (eps : ℝ) (heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ h Vzh Vz : ℂ, ‖h‖ < del →
      CSeries.Cseries_cv (dgtermC (z + h)) Vzh → CSeries.Cseries_cv (dgtermC z) Vz →
      ‖Vzh - Vz - Classical.choose (CZetaDeriv4.d2gtermC_cv z H0 H1) * h‖ ≤ eps * ‖h‖ := by
  obtain ⟨d1, hd1, hF⟩ := eps_delta_of_hasDerivAt (hasDerivAt_deriv_zetaDiffSum H0) eps heps
  have hz1 : 0 < ‖z - 1‖ := norm_pos_iff.2 fun h => H1 (by rw [← neg_sub, h, neg_zero])
  refine ⟨min d1 (min z.re ‖z - 1‖), lt_min hd1 (lt_min H0 hz1), ?_⟩
  intro h Vzh Vz hh HVzh HVz
  have hh1 : ‖h‖ < d1 := hh.trans_le (min_le_left _ _)
  have hh2 : ‖h‖ < z.re := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh3 : ‖h‖ < ‖z - 1‖ := hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have K0 : 0 < (z + h).re := by
    have := Complex.abs_re_le_norm h
    rw [add_re]; linarith [neg_abs_le h.re]
  have K1 : 1 - (z + h) ≠ 0 := by
    intro hc
    have : z - 1 = -h := by linear_combination -hc
    rw [this, norm_neg] at hh3; exact lt_irrefl _ hh3
  rw [Cseries_cv_dgtermC_eq K0 K1 HVzh, Cseries_cv_dgtermC_eq H0 H1 HVz,
    choose_d2gtermC_cv z H0 H1]
  exact hF h hh1

end TDLean.Spectral.CZetaHolo2
