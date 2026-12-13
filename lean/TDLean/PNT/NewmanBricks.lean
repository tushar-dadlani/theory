/-
  TDLean.PNT.NewmanBricks -- the Coq Newman bricks E5-E7, cross-checked against the mathlib
  Newman route.

  Coq oracles: the seven `spectral-theory/Newman{Contour, Cutoff, KernelCut, Deform, ML, E6,
  E7}` files (Newman's contour argument for the PNT, bricks E5-E7). Each declaration below
  names the Coq results it covers on its own ORACLE line.

  Lean already has the whole Newman route, with no Coq oracle: `TDLean.Newman.Tauberian`
  (`newman_contour_identity`, `newman_inequality`, `newman_tauberian`),
  `TDLean.PNT.Tauberian.tendsto_integral_fNewman` and the Prime Number Theorem
  `TDLean.PNT.tendsto_piCount`. Most of the seven Coq files is therefore SUBSUMED; this file
  holds the bridges that make the subsumption precise, plus the two Coq results that the
  Lean route does not state:

    * `newman_bound_explicit` (Coq `NewmanE6.newman_bound`): the explicit, non-asymptotic
      contour estimate. Lean's `newman_inequality` leaves the `g`-part of the left contour as
      a limit term; here it is bounded explicitly, with better constants than the Coq bound.
    * `chord_eq_farArc` (Coq `NewmanDeform.chord_to_arc`): the chord of the truncated contour
      can be replaced by the far-left arc, for any entire `W`.

  The cut-off constructions of `NewmanCutoff.v` (`tcut`, `gtrunc`) and `NewmanKernelCut.v`
  (`chir`, `Kcut`) are NOT ported: they exist only because the Coq path-integral layer
  demands GLOBAL continuity. mathlib's Cauchy theory takes `DifferentiableOn` on an open
  region, so the problem they solve does not arise (see LEDGER `Newman.trunc_cauchy`). The
  generic lemma behind them, `cutprod_ptcont`, is ported (`continuous_mul_cutoff`), without
  the Coq hypothesis `0 ≤ c ≤ 1`.
-/
import TDLean.PNT.Tauberian
import TDLean.PNT.PrimeCountingAsymp

namespace TDLean.PNT.NewmanBricks

open Complex Set Filter Topology MeasureTheory TDLean.Newman
open Real
open scoped Interval


/-! ### Pointwise continuity (`NewmanCutoff.v`, `NewmanContour.v`, `NewmanKernelCut.v`) -/

/-- **Coq's `PtcontC` is mathlib's `Continuous`.** `PtcontC f` is the ε-δ statement below,
    word for word. So every Coq closure lemma about `PtcontC` is a mathlib lemma.

    ORACLE: spectral-theory/NewmanCutoff.v : PtcontC -/
theorem ptcontC_iff_continuous (f : ℂ → ℂ) :
    (∀ z0 : ℂ, ∀ ε > 0, ∃ d > 0, ∀ w : ℂ, ‖w - z0‖ < d → ‖f w - f z0‖ < ε) ↔ Continuous f := by
  simp only [Metric.continuous_iff, dist_eq_norm]

/-- Closure of continuity under `-`, `*`, `+`: subsumed by mathlib.

    ORACLE: spectral-theory/NewmanContour.v : PtcontC_sub, PtcontC_mul
    ORACLE: spectral-theory/NewmanKernelCut.v : PtcontC_add -/
theorem continuous_sub_mul_add {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => f z - g z) ∧ Continuous (fun z => f z * g z) ∧
      Continuous (fun z => f z + g z) :=
  ⟨hf.sub hg, hf.mul hg, hf.add hg⟩

/-- An entire function is continuous: subsumed by mathlib (`Differentiable.continuous`).

    ORACLE: spectral-theory/NewmanContour.v : holo_PtcontC -/
theorem continuous_of_entire {F : ℂ → ℂ} (hF : Differentiable ℂ F) : Continuous F :=
  hF.continuous

/-- `1/z` is continuous off `0`: subsumed by mathlib (`continuousAt_inv₀`).

    ORACLE: spectral-theory/NewmanKernelCut.v : Cinv_ptcont_off0 -/
theorem continuousAt_inv_of_ne {z0 : ℂ} (h : z0 ≠ 0) : ContinuousAt (fun z : ℂ => z⁻¹) z0 :=
  continuousAt_inv₀ h

/-- `|Re z| ≤ ‖z‖` and `|Im z| ≤ ‖z‖`: subsumed by mathlib.

    ORACLE: spectral-theory/NewmanCutoff.v : Rabs_Im_le3, Rabs_Re_le3 -/
theorem abs_re_im_le_norm (z : ℂ) : |z.re| ≤ ‖z‖ ∧ |z.im| ≤ ‖z‖ :=
  ⟨Complex.abs_re_le_norm z, Complex.abs_im_le_norm z⟩

/-- **The cut-off product lemma.** If `c` is continuous and, at every point, either `g` is
    continuous there or `c` vanishes identically nearby, then `g · c` is continuous.

    ORACLE: spectral-theory/NewmanCutoff.v : cutprod_ptcont
    Verdict: strengthened -- the Coq hypothesis `0 ≤ c ≤ 1` is not needed (it only served the
    hand-rolled ε-δ estimate). -/
theorem continuous_mul_cutoff {g : ℂ → ℂ} {c : ℂ → ℝ} (hc : Continuous c)
    (hdi : ∀ z0, ContinuousAt g z0 ∨ ∀ᶠ w in 𝓝 z0, c w = 0) :
    Continuous (fun z => g z * (c z : ℂ)) := by
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  rcases hdi z0 with h | h
  · exact h.mul (Complex.continuous_ofReal.comp hc).continuousAt
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [h] with w hw
    simp [hw]

/-- Non-vacuity of `continuous_mul_cutoff`: the "vanishes nearby" branch is used. With `c`
    the zero function, `g` may be discontinuous everywhere. -/
theorem continuous_mul_cutoff_nonvacuous :
    Continuous (fun z : ℂ => (if z.re < 0 then (1 : ℂ) else 0) * ((fun _ : ℂ => (0 : ℝ)) z : ℂ)) :=
  continuous_mul_cutoff continuous_const fun _ => Or.inr (Eventually.of_forall fun _ => rfl)

/-! ### The kernel (`NewmanKernelCut.v`, `NewmanML.v`) -/

/-- `K_R = 1/z + z/R²` is holomorphic off its pole.

    ORACLE: spectral-theory/NewmanKernelCut.v : newman_kernel_holo -/
theorem differentiableAt_newmanKernel (R : ℝ) {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (newmanKernel R) z := by
  have h : DifferentiableAt ℂ (fun w : ℂ => w⁻¹ + w / ((R ^ 2 : ℝ) : ℂ)) z :=
    (differentiableAt_inv hz).add (differentiableAt_id.div_const _)
  exact h

/-- The crude kernel bound `‖K_R z‖ ≤ 1/‖z‖ + ‖z‖/R²`, used on the chord.

    ORACLE: spectral-theory/NewmanML.v : Cmod_newman_kernel_le
    Verdict: strengthened -- no hypotheses (`z ≠ 0`, `R > 0` are not needed). -/
theorem norm_newmanKernel_le (R : ℝ) (z : ℂ) :
    ‖newmanKernel R z‖ ≤ ‖z‖⁻¹ + ‖z‖ / R ^ 2 := by
  unfold newmanKernel
  calc ‖z⁻¹ + z / ((R ^ 2 : ℝ) : ℂ)‖ ≤ ‖z⁻¹‖ + ‖z / ((R ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖z‖⁻¹ + ‖z‖ / R ^ 2 := by
        rw [norm_inv, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg R)]

/-! ### The pointwise estimates (`NewmanML.v`) -/

/-- **The cancellation on the circle, for either sign of `Re z`.** If `‖w‖ ≤ B e^{−xT}/|x|`
    whenever `x = Re z ≠ 0`, then `‖w e^{zT} K_R(z)‖ ≤ 2B/R²` on `‖z‖ = R`; at `Re z = 0` the
    kernel itself vanishes.

    ORACLE: spectral-theory/NewmanML.v : kern_bound
    Verdict: confirmed (the Coq constant `4B/R²` is this one with `2B` for `B`). -/
theorem norm_newman_integrand_le {R T B : ℝ} {w z : ℂ} (hB : 0 ≤ B) (hR : 0 < R)
    (hnorm : ‖z‖ = R) (hw : z.re ≠ 0 → ‖w‖ ≤ B * Real.exp (-z.re * T) / |z.re|) :
    ‖w * Complex.exp (z * (T : ℂ)) * newmanKernel R z‖ ≤ 2 * B / R ^ 2 := by
  rcases lt_trichotomy z.re 0 with h | h | h
  · have hw' := hw h.ne
    rw [abs_of_neg h] at hw'
    exact norm_newman_integrand_left (G := fun _ => w) hR hnorm h hw'
  · have hK : newmanKernel R z = 0 := by
      rw [newmanKernel_of_norm_eq hR hnorm, h]; simp
    rw [hK, mul_zero, norm_zero]
    positivity
  · have hw' := hw h.ne'
    rw [abs_of_pos h] at hw'
    exact norm_newman_integrand_right (G := fun _ => w) hR hnorm h hw'

/-- **Near the imaginary axis the kernel is small.** On `‖z‖ = R` with `−d ≤ Re z ≤ 0`,
    `‖w e^{zT} K_R(z)‖ ≤ 2Md/R²` for `‖w‖ ≤ M`, `T ≥ 0`.

    ORACLE: spectral-theory/NewmanML.v : kern_nearaxis -/
theorem norm_newman_integrand_nearaxis {R T d M : ℝ} {w z : ℂ} (hR : 0 < R)
    (hnorm : ‖z‖ = R) (hT : 0 ≤ T) (hz : z.re ≤ 0) (hzd : |z.re| ≤ d) (hw : ‖w‖ ≤ M) :
    ‖w * Complex.exp (z * (T : ℂ)) * newmanKernel R z‖ ≤ 2 * M * d / R ^ 2 := by
  rw [norm_mul, norm_mul, norm_newmanKernel hR hnorm]
  have he := norm_expT_le_one hz hT
  have hM : 0 ≤ M := (norm_nonneg _).trans hw
  have hM1 : 0 ≤ M * 1 := by rw [mul_one]; exact hM
  calc ‖w‖ * ‖Complex.exp (z * (T : ℂ))‖ * (2 * |z.re| / R ^ 2) ≤ M * 1 * (2 * d / R ^ 2) := by
        gcongr
    _ = 2 * M * d / R ^ 2 := by ring

/-- The truncated transform on the left half-plane: `‖g_T(z)‖ ≤ B e^{−xT}/(−x)`, `x = Re z < 0`.
    Subsumed by `TDLean.Newman.norm_gT_le_of_re_neg` (C7), with constant `B` for Coq's `2B`.

    ORACLE: spectral-theory/NewmanML.v : LTN_tail_ne, LTN_tail_left -/
theorem norm_gT_left {f : ℝ → ℂ} {B T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) (hB : ∀ t, 0 ≤ t → ‖f t‖ ≤ B)
    {z : ℂ} (hz : z.re < 0) :
    ‖gT f T z‖ ≤ B * Real.exp (-z.re * T) / (-z.re) :=
  norm_gT_le_of_re_neg hT hf hB hz

/-- The right-hand tail: `‖g(z) − g_T(z)‖ ≤ B e^{−xT}/x` for `x = Re z > 0`. Subsumed by
    `sub_gT_eq_tail` + `norm_laplaceTail_le`.

    ORACLE: spectral-theory/NewmanML.v : gext_LTN_bound -/
theorem norm_sub_gT_right {f : ℝ → ℂ} {g : ℂ → ℂ} {B T : ℝ} {z : ℂ}
    (hB : ∀ t, 0 ≤ t → ‖f t‖ ≤ B) (hz : 0 < z.re) (hT : 0 ≤ T)
    (hint : IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * (t : ℂ))) (Ioi 0))
    (hgL : g z = ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) :
    ‖g z - gT f T z‖ ≤ B * Real.exp (-z.re * T) / z.re := by
  rw [sub_gT_eq_tail hT hgL hint]
  exact norm_laplaceTail_le hB hz hT (hint.mono_set (Ioi_subset_Ioi hT))

/-- The ML lemma on a chord: subsumed by `TDLean.Newman.norm_chordIntegral_le`
    (constant `‖Q − P‖·M` for Coq's `2·M·‖Q − P‖`).

    ORACLE: spectral-theory/NewmanML.v : seg_ML -/
theorem chord_ML {f : ℂ → ℂ} {P Q : ℂ} {M : ℝ} (hf : ∀ z ∈ chordSet P Q, ‖f z‖ ≤ M) :
    ‖chordIntegral f P Q‖ ≤ ‖Q - P‖ * M :=
  norm_chordIntegral_le hf

/-! ### The contour identity (`NewmanContour.v`) -/

/-- `e^{zT}` is entire and equals `1` at `0`.

    ORACLE: spectral-theory/NewmanContour.v : Etf_holo, Etf_at0 -/
theorem expT_entire_at0 (T : ℝ) :
    Differentiable ℂ (fun z : ℂ => Complex.exp (z * (T : ℂ))) ∧
      Complex.exp ((0 : ℂ) * (T : ℂ)) = 1 :=
  ⟨Complex.differentiable_exp.comp (differentiable_id.mul_const _), by simp⟩

/-- The truncated transform `g_T` is entire: subsumed by `TDLean.Newman.differentiable_gT`.

    ORACLE: spectral-theory/NewmanContour.v : gTr_holo -/
theorem gT_entire {f : ℝ → ℂ} {B T : ℝ} (hf : IntervalIntegrable f volume 0 T)
    (hB : ∀ t ∈ uIcc (0 : ℝ) T, ‖f t‖ ≤ B) : Differentiable ℂ (gT f T) :=
  differentiable_gT hf hB

/-- Contour geometry: the truncated contour avoids `0`, the kernel is continuous on it, and it
    lies in `{Re z ≥ R cos α} ∩ closedBall 0 R`. Subsumed by `zero_not_mem_contourSet`,
    `continuousOn_kernel_mul`, `contourSet_subset`.

    ORACLE: spectral-theory/NewmanContour.v : arc_ne0, chord_ne0, Kcont_arc, Kcont_chord
    ORACLE: spectral-theory/NewmanContour.v : U_C0, U_arc, U_chord -/
theorem contour_geometry {R α : ℝ} (hR : 0 < R) (hα : π / 2 < α) (hα2 : α ≤ π) :
    (0 : ℂ) ∉ contourSet R α ∧
      ContinuousOn (fun z => (1 : ℂ) * newmanKernel R z) (contourSet R α) ∧
      contourSet R α ⊆ {z : ℂ | R * Real.cos α ≤ z.re} ∩ Metric.closedBall 0 R :=
  ⟨zero_not_mem_contourSet hR hα hα2, continuousOn_kernel_mul hR hα hα2 continuous_const,
    contourSet_subset hR (by linarith [pi_pos]) hα2⟩

/-- **Newman's contour identity for `(g − g_T) e^{zT}`** (brick E5). For `g` holomorphic on an
    open star-shaped region containing `0` and the truncated contour,

      `∮_C (g − g_T)(z) e^{zT} K_R(z) dz = 2πi (g(0) − g_T(0))`.

    Subsumed by `TDLean.Newman.newman_contour_identity` (any holomorphic `F`). The Coq version
    needs the cut-off `gtrunc` and the hypotheses `Hagree`, `Hptc`, `Hstrip`, `Hchord`, because
    its Cauchy theorem demands global continuity; none of that is needed here.

    ORACLE: spectral-theory/NewmanContour.v : newman_contour, U_Gdt_holo, HfaK_wit, HfcK_wit -/
theorem newman_contour_gT {f : ℝ → ℂ} {g : ℂ → ℂ} {B R α T : ℝ} {U : Set ℂ}
    (hfi : IntervalIntegrable f volume 0 T) (hB : ∀ t ∈ uIcc (0 : ℝ) T, ‖f t‖ ≤ B)
    (hR : 0 < R) (hα : π / 2 < α) (hα2 : α ≤ π) (hU : IsOpen U) (hstar : StarAboutZero U)
    (h0 : (0 : ℂ) ∈ U) (hsub : contourSet R α ⊆ U) (hgd : DifferentiableOn ℂ g U) :
    truncContour (fun z => (g z - gT f T z) * Complex.exp (z * (T : ℂ)) * newmanKernel R z) R α
      = 2 * π * I * (g 0 - gT f T 0) := by
  have hF : DifferentiableOn ℂ (fun z => (g z - gT f T z) * Complex.exp (z * (T : ℂ))) U :=
    (hgd.sub (differentiable_gT hfi hB).differentiableOn).mul
      (expT_entire_at0 T).1.differentiableOn
  have h := newman_contour_identity hR hα hα2 hU hstar h0 hF hsub
    (zero_not_mem_contourSet hR hα hα2)
  refine h.trans ?_
  simp

/-- **The truncation angle exists**: for `0 < d < R` there is `α ∈ (π/2, π)` with
    `R cos α = −d`.

    ORACLE: spectral-theory/NewmanContour.v : alpha_of_delta -/
theorem alpha_of_delta {R d : ℝ} (hd : 0 < d) (hdR : d < R) :
    ∃ α, π / 2 < α ∧ α < π ∧ R * Real.cos α = -d := by
  have hR : 0 < R := hd.trans hdR
  set x : ℝ := -d / R with hx
  have hxneg : x < 0 := div_neg_of_neg_of_pos (by linarith) hR
  have hxgt : -1 < x := by
    rw [hx, lt_div_iff₀ hR]; linarith
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hxgt.le (by linarith)
  refine ⟨Real.arccos x, ?_, ?_, ?_⟩
  · by_contra hle
    push_neg at hle
    have : 0 ≤ Real.cos (Real.arccos x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.arccos_nonneg x, pi_pos], hle⟩
    linarith
  · rcases (Real.arccos_le_pi x).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h, Real.cos_pi] at hcos
      linarith
  · rw [hcos, hx]; field_simp

/-- For the actual `g` of the PNT, the region hypotheses of `newman_contour` all hold, for every
    contour radius: subsumed by `hregion_gNewman`.

    ORACLE: spectral-theory/NewmanContour.v : newman_contour_params, U_gext_holo -/
theorem newman_region_params {R : ℝ} (hR : 0 < R) :
    ∃ α U, π / 2 < α ∧ α ≤ π ∧ IsOpen U ∧ StarAboutZero U ∧
      (0 : ℂ) ∈ U ∧ contourSet R α ⊆ U ∧ DifferentiableOn ℂ gNewman U :=
  hregion_gNewman hR

/-! ### The deformation (`NewmanDeform.v`) -/

/-- `cos (2π − u) = cos u`, `sin (2π − u) = −sin u`: mathlib.

    ORACLE: spectral-theory/NewmanDeform.v : cos_2PI_minus, sin_2PI_minus -/
theorem cos_sin_two_pi_sub (u : ℝ) :
    Real.cos (2 * π - u) = Real.cos u ∧ Real.sin (2 * π - u) = -Real.sin u :=
  ⟨Real.cos_two_pi_sub u, Real.sin_two_pi_sub u⟩

/-- On the far-left arc `u ∈ [α, 2π − α]`, `cos u ≤ cos α`.

    ORACLE: spectral-theory/NewmanDeform.v : cos_le_far -/
theorem cos_le_far {α u : ℝ} (hα : π / 2 < α) (hα2 : α < π) (hu : α ≤ u ∧ u ≤ 2 * π - α) :
    Real.cos u ≤ Real.cos α := by
  have hπ := Real.pi_pos
  rcases le_or_gt u π with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h hu.1
  · rw [← Real.cos_two_pi_sub u]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- The far end of the arc is the bottom chord endpoint: `R e^{i(2π−α)} = R e^{−iα}`.

    ORACLE: spectral-theory/NewmanDeform.v : arc_far_end -/
theorem arc_far_end (R α : ℝ) : circleMap 0 R (2 * π - α) = arcBot R α := by
  rw [arcBot, show 2 * π - α = -α + 2 * π by ring]
  exact periodic_circleMap 0 R (-α)

/-- **The chord slides round to the far-left arc.** For any entire `W`, the chord of the
    truncated contour (top to bottom) and the far-left arc `θ ∈ [α, 2π − α]` give the same
    integral against Zagier's kernel.

    The Coq proof builds a primitive on the cut disc `{|z| < R+1, Re z < −d/2}` and needs the
    cut kernel `Kcut` for global continuity. Here it falls out of Lean's
    `leftPart_kernel_deform` (the contour identity at `α` and at `π`) and the `2π`-periodicity
    of the circle -- no primitive, no cut-off.

    ORACLE: spectral-theory/NewmanDeform.v : chord_to_arc -/
theorem chord_eq_farArc {R α : ℝ} {W : ℂ → ℂ} (hR : 0 < R) (hα : π / 2 < α) (hα2 : α ≤ π)
    (hW : Differentiable ℂ W) :
    chordIntegral (fun z => W z * newmanKernel R z) (arcTop R α) (arcBot R α)
      = arcIntegralOn (fun z => W z * newmanKernel R z) R α (2 * π - α) := by
  have hπ := Real.pi_pos
  have hdef := leftPart_kernel_deform hR hα hα2 hW
  rw [leftPart, leftPart_pi] at hdef
  set f : ℂ → ℂ := fun z => W z * newmanKernel R z with hf
  have hcont : ∀ a b, ContinuousOn f (arcSetOn R a b) := by
    intro a b z hz
    obtain ⟨θ, -, rfl⟩ := hz
    have hne : circleMap 0 R θ ≠ 0 := by
      intro h
      have := norm_circleMap_zero R θ
      rw [h, norm_zero, abs_of_pos hR] at this
      linarith
    refine (hW.continuous.continuousWithinAt).mul ?_
    refine ContinuousWithinAt.add ?_ ?_
    · exact (continuousAt_inv₀ hne).continuousWithinAt
    · exact (continuousAt_id.div_const _).continuousWithinAt
  have s1 : arcIntegralOn f R (-π) (-α) + arcIntegralOn f R (-α) (-(π / 2))
      = arcIntegralOn f R (-π) (-(π / 2)) := arcIntegralOn_add (hcont _ _) (hcont _ _)
  have s2 : arcIntegralOn f R (π / 2) α + arcIntegralOn f R α π
      = arcIntegralOn f R (π / 2) π := arcIntegralOn_add (hcont _ _) (hcont _ _)
  have s3 : arcIntegralOn f R α π + arcIntegralOn f R π (2 * π - α)
      = arcIntegralOn f R α (2 * π - α) := arcIntegralOn_add (hcont _ _) (hcont _ _)
  have hshift : arcIntegralOn f R (-π) (-α) = arcIntegralOn f R π (2 * π - α) := by
    have hper : ∀ θ : ℝ, deriv (circleMap 0 R) (θ + 2 * π) * f (circleMap 0 R (θ + 2 * π))
        = deriv (circleMap 0 R) θ * f (circleMap 0 R θ) := by
      intro θ
      rw [deriv_circleMap, deriv_circleMap, periodic_circleMap 0 R θ]
    have h := intervalIntegral.integral_comp_add_right
      (fun θ => deriv (circleMap 0 R) θ * f (circleMap 0 R θ)) (2 * π) (a := -π) (b := -α)
    simp only [hper] at h
    rw [show -π + 2 * π = π by ring, show -α + 2 * π = 2 * π - α by ring] at h
    exact h
  linear_combination hdef - s1 - s2 + s3 + hshift

/-! ### The explicit contour estimate (`NewmanE6.v`) -/

/-- One arc piece of the `g`-part, where `−d ≤ Re z ≤ 0`: at most `R·(2Md/R²)·(b − a)`.
    This is the `g` half of Coq's `left_bound`; its `g_T` half is `norm_newman_integrand_le`.

    ORACLE: spectral-theory/NewmanE6.v : left_bound, left_cos, Re_arc, Cmod_arcRc -/
theorem norm_arcPiece_g_le {R α d M T a b : ℝ} {g : ℂ → ℂ} (hR : 0 < R) (hT : 0 ≤ T)
    (hab : a ≤ b) (hd : R * Real.cos α = -d)
    (hM : ∀ z : ℂ, |z.re| ≤ d → |z.im| ≤ R → ‖g z‖ ≤ M)
    (hcos : ∀ θ ∈ Icc a b, Real.cos α ≤ Real.cos θ ∧ Real.cos θ ≤ 0) :
    ‖arcIntegralOn (fun z => g z * Complex.exp (z * (T : ℂ)) * newmanKernel R z) R a b‖
      ≤ R * (2 * M * d / R ^ 2) * (b - a) := by
  have h := norm_arcIntegralOn_le_of_ae
    (f := fun z => g z * Complex.exp (z * (T : ℂ)) * newmanKernel R z) (R := R) (a := a)
    (b := b) (C := 2 * M * d / R ^ 2) ?_
  · rwa [abs_of_pos hR, abs_of_nonneg (sub_nonneg.2 hab)] at h
  intro θ hθ
  rw [min_eq_left hab, max_eq_right hab] at hθ
  obtain ⟨h1, h2⟩ := hcos θ (Ioo_subset_Icc_self hθ)
  have hnorm : ‖circleMap 0 R θ‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR]
  have hre : (circleMap 0 R θ).re = R * Real.cos θ := circleMap_re R θ
  have hre0 : (circleMap 0 R θ).re ≤ 0 := by
    rw [hre]; exact mul_nonpos_of_nonneg_of_nonpos hR.le h2
  have hred : |(circleMap 0 R θ).re| ≤ d := by
    have := mul_le_mul_of_nonneg_left h1 hR.le
    rw [abs_of_nonpos hre0, hre]; linarith
  have him : |(circleMap 0 R θ).im| ≤ R := (Complex.abs_im_le_norm _).trans hnorm.le
  exact norm_newman_integrand_nearaxis hR hnorm hT hre0 hred (hM _ hred him)

/-- The chord piece of the `g`-part, where `Re z = −d`: at most `2R·M e^{−dT}(1/d + 1/R)`.

    ORACLE: spectral-theory/NewmanE6.v : chord_g_bound, piece_chord, Cmod_QP
    ORACLE: spectral-theory/NewmanE6.v : Cmod_chord_ge, Cmod_chord_le, Re_chord -/
theorem norm_chord_g_le {R α d M T : ℝ} {g : ℂ → ℂ} (hR : 0 < R) (hd0 : 0 < d)
    (hd : R * Real.cos α = -d) (hM : ∀ z : ℂ, |z.re| ≤ d → |z.im| ≤ R → ‖g z‖ ≤ M) :
    ‖chordIntegral (fun z => g z * Complex.exp (z * (T : ℂ)) * newmanKernel R z)
        (arcTop R α) (arcBot R α)‖
      ≤ 2 * R * (M * Real.exp (-(d * T)) * (1 / d + 1 / R)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp [hd0.le]) (by simp [hR.le]))
  have hpt : ∀ z ∈ chordSet (arcTop R α) (arcBot R α),
      ‖g z * Complex.exp (z * (T : ℂ)) * newmanKernel R z‖
        ≤ M * Real.exp (-(d * T)) * (1 / d + 1 / R) := by
    intro z hz
    have hzc : z ∈ contourSet R α := Or.inr hz
    obtain ⟨t, -, hzt⟩ := hz
    have hre : z.re = -d := by rw [← hzt, chord_re_eq, hd]
    have hnz : ‖z‖ ≤ R := norm_le_of_mem_contourSet hR hzc
    have hdz : d ≤ ‖z‖ := by
      have := Complex.abs_re_le_norm z
      rwa [hre, abs_neg, abs_of_pos hd0] at this
    have hexp : ‖Complex.exp (z * (T : ℂ))‖ = Real.exp (-(d * T)) := by
      rw [Complex.norm_exp, show (z * (T : ℂ)).re = z.re * T by simp, hre, neg_mul]
    have hK : ‖newmanKernel R z‖ ≤ 1 / d + 1 / R := by
      refine (norm_newmanKernel_le R z).trans ?_
      have h1 : ‖z‖⁻¹ ≤ 1 / d := by rw [one_div]; exact inv_anti₀ hd0 hdz
      have h2 : ‖z‖ / R ^ 2 ≤ 1 / R := by
        rw [div_le_div_iff₀ (by positivity) hR]; nlinarith
      linarith
    have hg : ‖g z‖ ≤ M :=
      hM z (by rw [hre, abs_neg, abs_of_pos hd0]) ((Complex.abs_im_le_norm z).trans hnz)
    rw [norm_mul, norm_mul, hexp]
    gcongr
  have hQP : ‖arcBot R α - arcTop R α‖ ≤ 2 * R :=
    (norm_sub_le _ _).trans (by rw [norm_arcBot hR, norm_arcTop hR]; linarith)
  calc _ ≤ ‖arcBot R α - arcTop R α‖ * (M * Real.exp (-(d * T)) * (1 / d + 1 / R)) :=
        norm_chordIntegral_le hpt
    _ ≤ 2 * R * (M * Real.exp (-(d * T)) * (1 / d + 1 / R)) :=
        mul_le_mul_of_nonneg_right hQP (by positivity)

/-- **Newman's contour estimate, explicitly** (brick E6). Under the hypotheses of
    `newman_inequality`, if moreover the chord sits at `Re z = −d` (`R cos α = −d`) and
    `‖g‖ ≤ M` on the strip `|Re z| ≤ d, |Im z| ≤ R`, then for every `T ≥ 0`

      `2π ‖g(0) − g_T(0)‖ ≤ 4πB/R + 2πMd/R + 2MR(1/d + 1/R) e^{−dT}`.

    The only `T`-dependence left is the chord's `e^{−dT}`.

    ORACLE: spectral-theory/NewmanE6.v : newman_bound, mid_bound, far_bound, piece_mid
    ORACLE: spectral-theory/NewmanE6.v : piece_left1, piece_left2, piece_far, chord_split
    ORACLE: spectral-theory/NewmanE6.v : chord_gT_deform
    Verdict: strengthened. Coq: `(24πB + 4πMd)/R + 4MR(1/d + 1/R)e^{−dT}` (its `B = Kup + 1`).
    Every constant is at least halved: Lean's ML bounds use the true norm, not
    `|Re| + |Im|`, and the `g_T` half of the left part is bounded on the left semicircle
    (length `πR`) instead of on the left arcs plus the far arc. The Coq hypotheses `Hagree`,
    `Hptc` (cut-off) and `Hstrip` (holomorphy on a strip) are replaced by the region
    hypotheses of `newman_inequality`. -/
theorem newman_bound_explicit {f : ℝ → ℂ} {g : ℂ → ℂ} {B R α T d M : ℝ} {U : Set ℂ}
    (hfi : IntervalIntegrable f volume 0 T)
    (hB : ∀ t, 0 ≤ t → ‖f t‖ ≤ B) (hT : 0 ≤ T)
    (hint : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * (t : ℂ))) (Ioi 0))
    (hgL : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ)))
    (hR : 0 < R) (hα : π / 2 < α) (hα2 : α ≤ π)
    (hU : IsOpen U) (hstar : StarAboutZero U) (h0 : (0 : ℂ) ∈ U)
    (hsub : contourSet R α ⊆ U) (hgd : DifferentiableOn ℂ g U)
    (hd : R * Real.cos α = -d) (hM : ∀ z : ℂ, |z.re| ≤ d → |z.im| ≤ R → ‖g z‖ ≤ M) :
    2 * π * ‖g 0 - gT f T 0‖
      ≤ 4 * π * B / R + 2 * π * M * d / R
        + 2 * M * R * (1 / d + 1 / R) * Real.exp (-(d * T)) := by
  have hπ := Real.pi_pos
  have hcosα : Real.cos α < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hα (by linarith)
  have hd0 : 0 < d := by nlinarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp [hd0.le]) (by simp [hR.le]))
  have hineq := newman_inequality hfi hB hT hint hgL hR hα hα2 hU hstar h0 hsub hgd
  set A : ℂ → ℂ := fun z => g z * Complex.exp (z * (T : ℂ)) * newmanKernel R z with hA
  -- the three pieces of the left part
  have hup : ∀ θ ∈ Icc (π / 2) α, Real.cos α ≤ Real.cos θ ∧ Real.cos θ ≤ 0 := fun θ hθ =>
    ⟨Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) hα2 hθ.2,
      Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])⟩
  have hlo : ∀ θ ∈ Icc (-α) (-(π / 2)), Real.cos α ≤ Real.cos θ ∧ Real.cos θ ≤ 0 := by
    intro θ hθ
    rw [← Real.cos_neg θ]
    exact hup (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have p1 := norm_arcPiece_g_le (g := g) (T := T) hR hT (by linarith : -α ≤ -(π / 2)) hd hM hlo
  have p2 := norm_arcPiece_g_le (g := g) (T := T) hR hT hα.le hd hM hup
  have p3 := norm_chord_g_le (g := g) (T := T) (α := α) hR hd0 hd hM
  have hL : ‖leftPart A R α‖
      ≤ R * (2 * M * d / R ^ 2) * (-(π / 2) - -α) + R * (2 * M * d / R ^ 2) * (α - π / 2)
        + 2 * R * (M * Real.exp (-(d * T)) * (1 / d + 1 / R)) := by
    unfold leftPart
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add p1 p2)) p3)
  -- arithmetic
  have hC : 0 ≤ R * (2 * M * d / R ^ 2) := by positivity
  have harc : R * (2 * M * d / R ^ 2) * (-(π / 2) - -α) + R * (2 * M * d / R ^ 2) * (α - π / 2)
      ≤ R * (2 * M * d / R ^ 2) * π := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hC
  have e1 : 2 * (R * (2 * B / R ^ 2) * π) = 4 * π * B / R := by field_simp; ring
  have e2 : R * (2 * M * d / R ^ 2) * π = 2 * π * M * d / R := by field_simp
  have e3 : 2 * R * (M * Real.exp (-(d * T)) * (1 / d + 1 / R))
      = 2 * M * R * (1 / d + 1 / R) * Real.exp (-(d * T)) := by ring
  linarith

/-- Non-vacuity of `newman_bound_explicit`: every hypothesis holds at once (`f = g = 0`,
    `R = 1`, `α = π`, `d = 1`, `U = ball 0 2`). -/
theorem newman_bound_explicit_nonvacuous :
    ∃ (f : ℝ → ℂ) (g : ℂ → ℂ) (B R α T d M : ℝ) (U : Set ℂ),
      IntervalIntegrable f volume 0 T ∧ (∀ t, 0 ≤ t → ‖f t‖ ≤ B) ∧ 0 ≤ T ∧
      (∀ z : ℂ, 0 < z.re →
        IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * (t : ℂ))) (Ioi 0)) ∧
      (∀ z : ℂ, 0 < z.re → g z = ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) ∧
      0 < R ∧ π / 2 < α ∧ α ≤ π ∧ IsOpen U ∧ StarAboutZero U ∧ (0 : ℂ) ∈ U ∧
      contourSet R α ⊆ U ∧ DifferentiableOn ℂ g U ∧ R * Real.cos α = -d ∧
      (∀ z : ℂ, |z.re| ≤ d → |z.im| ≤ R → ‖g z‖ ≤ M) := by
  have hπ := Real.pi_pos
  refine ⟨fun _ => 0, fun _ => 0, 0, 1, π, 0, 1, 0, Metric.ball (0 : ℂ) 2,
    intervalIntegrable_const, fun t _ => by simp, le_rfl, fun z _ => by simp,
    fun z _ => by simp, one_pos, by linarith, le_rfl, Metric.isOpen_ball, starAboutZero_ball,
    Metric.mem_ball_self (by norm_num), contourSet_subset_ball one_pos (by norm_num),
    differentiableOn_const 0, by simp [Real.cos_pi], fun z _ _ => by simp⟩

/-! ### The limit and the PNT (`NewmanE7.v`) -/

/-- `e^{−cT}` eventually undercuts any positive bound.

    ORACLE: spectral-theory/NewmanE7.v : exp_decay_below -/
theorem exp_decay_below {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    ∃ T0, 0 ≤ T0 ∧ ∀ T, T0 ≤ T → Real.exp (-(c * T)) < y := by
  have ht : Tendsto (fun T : ℝ => Real.exp (-(c * T))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hy))
  exact ⟨max T0 0, le_max_right _ _, fun T hT => hT0 T ((le_max_left _ _).trans hT)⟩

/-- At `z = 0` the truncated transform is the plain integral of Newman's `f`: subsumed by
    `TDLean.PNT.gT_zero`.

    ORACLE: spectral-theory/NewmanE7.v : lintN_at0, Re_LTN0 -/
theorem gT_at_zero (T : ℝ) : gT fNewmanC T 0 = ∫ t in (0 : ℝ)..T, fNewmanC t := gT_zero T

/-- **The triple limit** (brick E7): `g_T(0) → g(0)` as `T → ∞`. Subsumed by
    `TDLean.PNT.tendsto_integral_fNewman`, which goes through `newman_tauberian`: at fixed `R`
    the `g`-part of the left contour tends to `0` by dominated convergence, so the Coq
    requirement that the strip bound `M` be independent of `d` (`CStripBound`) never arises.

    ORACLE: spectral-theory/NewmanE7.v : gext_LTN_cv -/
theorem gT_zero_tendsto :
    Tendsto (fun T : ℝ => gT fNewmanC T 0) atTop (𝓝 (gNewman 0)) :=
  tendsto_integral_fNewman

/-- **Cauchy form: `∫₀^∞ (ψ(eᵗ)e^{−t} − 1) dt` converges** (Coq `NfCauchy`): for every `ε > 0`
    there is `T₀ ≥ 0` with `|∫_a^b f| < ε` whenever `T₀ ≤ a ≤ b`.

    ORACLE: spectral-theory/NewmanE7.v : newman_nf_cauchy
    Verdict: confirmed, derived from `tendsto_integral_fNewman'`. -/
theorem fNewman_integral_cauchy :
    ∀ ε > 0, ∃ T0, 0 ≤ T0 ∧ ∀ a b : ℝ, T0 ≤ a → a ≤ b → |∫ t in a..b, fNewman t| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 tendsto_integral_fNewman' (ε / 2) (half_pos hε)
  refine ⟨max N 0, le_max_right _ _, fun a b ha hab => ?_⟩
  have hNa : N ≤ a := (le_max_left _ _).trans ha
  have hNb : N ≤ b := hNa.trans hab
  have hsub : (∫ t in a..b, fNewmanC t)
      = (∫ t in (0 : ℝ)..b, fNewmanC t) - ∫ t in (0 : ℝ)..a, fNewmanC t :=
    (intervalIntegral.integral_interval_sub_left (intervalIntegrable_fNewmanC b)
      (intervalIntegrable_fNewmanC a)).symm
  have hreal : (∫ t in a..b, fNewmanC t) = ((∫ t in a..b, fNewman t : ℝ) : ℂ) := by
    show (∫ t in a..b, ((fNewman t : ℝ) : ℂ)) = _
    exact intervalIntegral.integral_ofReal
  have h1 := hN b hNb
  have h2 := hN a hNa
  rw [dist_eq_norm] at h1 h2
  calc |∫ t in a..b, fNewman t| = ‖((∫ t in a..b, fNewman t : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖((∫ t in (0 : ℝ)..b, fNewmanC t) - gNewman 0)
          - ((∫ t in (0 : ℝ)..a, fNewmanC t) - gNewman 0)‖ := by
        rw [← hreal, hsub]; congr 1; ring
    _ ≤ ‖(∫ t in (0 : ℝ)..b, fNewmanC t) - gNewman 0‖
          + ‖(∫ t in (0 : ℝ)..a, fNewmanC t) - gNewman 0‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

/-- **The Prime Number Theorem in the Coq form**: `π(N) / (N / log N) → 1` along `N ∈ ℕ`.

    ORACLE: spectral-theory/NewmanE7.v : PNT
    Verdict: subsumed by `TDLean.PNT.tendsto_piCount` (`π(x) log x / x → 1` over `x ∈ ℝ`);
    this is its restriction to the naturals, rewritten as in Coq. -/
theorem pnt_nat :
    Tendsto (fun N : ℕ => piCount N / ((N : ℝ) / Real.log N)) atTop (𝓝 1) :=
  (tendsto_piCount.comp tendsto_natCast_atTop_atTop).congr fun N => by
    simp only [Function.comp_apply]
    exact (div_div_eq_mul_div _ _ _).symm

end TDLean.PNT.NewmanBricks
