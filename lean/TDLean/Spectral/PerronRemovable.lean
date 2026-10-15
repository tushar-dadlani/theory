/-
  TDLean.Spectral.PerronRemovable

  ORACLE: spectral-theory/PerronRemovable.v

  WHAT THE ROCQ FILE PROVES. With Rocq's `Cpw y s = exp (s · ln y)`, the quotient
  `qy y s = (y^s − 1)/s` and its extension `phi_ext y` (value `ln y` at `0`): agreement off and
  at `0` (`phi_ext_off0`, `phi_ext_at0`), holomorphy off `0` (`qy_holo`, `phi_ext_holo_off0`),
  the removability estimate `|qy y w − ln y| ≤ 3|w| (ln y)² e^{|w| |ln y|}` (`qy_remainder`,
  from `CexpRemainder.Cexpf_remainder`), boundedness near `0` (`phi_ext_bd`), ε–δ continuity
  everywhere (`phi_ext_ptcont`, `phi_ext_cont`), and, through the exceptional-point primitive
  `PE = PrimE (phi_ext y) 1` (`HH_all`), that each edge integral telescopes (`Iedge`) and the
  rectangle loop with corners `c ± iT`, `−U ± iT` vanishes (`phi_ext_rect_loop`). Plus the
  helpers `Ceq0_dec`, `exp_le_compat`, `Cmod_C0`, `is_Cderiv_congr`, `Rabs_Re_le_Cmod`,
  `Rabs_Im_le_Cmod`, `Cmod_le_sum`, `continuity_pt_from_bound`, `continuity_pt_bound`,
  `ptcont_CcontC`, `Uall`, `Uall_conv`, `Uall_open`. All 22 results and the 5 definitions are
  ported with their names.

  TRANSCRIPTION (`DICTIONARY.md`). `Cpw` is `CexpFull.Cpw`, `ln` is `CoqReals.ln`, `is_Cderiv` is
  `HasDerivAt`, `Cmod` is `‖·‖`, `CcontC` is `CSegInt.CcontC`, `Ccont` is `CIntegral2.Ccont`,
  `pathint`, `seg`, `seg'` are `CPathIntegral`'s, `PrimE` is `CGoursatExcept.PrimE` (no
  continuity witness), `Convex`, `Open` are `CPrimConv`'s. `phi_ext` tests `s = 0` directly
  (Rocq tests `Re s = 0` and `Im s = 0`; the same function).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `phi_ext_eq_dslope`: `phi_ext y = dslope (Cpw y) 0`, every real `y`; for `y > 0`,
    `phi_ext_eq_dslope_cpow`: `phi_ext y = dslope (fun s ↦ (y : ℂ) ^ s) 0`, and
    `qy_eq_cpow`: `qy y s = ((y : ℂ) ^ s − 1)/s` for every `s`.
  * `differentiable_phi_ext`: `phi_ext y` is **entire** (mathlib's removable-singularity
    theorem `Complex.differentiableOn_dslope`), every real `y`. The Rocq file only reaches
    "holomorphic off `0` and continuous", which is why it needs the exceptional-point primitive.
  * `phi_ext_rect_boundary`: the rectangle boundary integral in mathlib's form
    (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) is `0`, any rectangle.
  * `Kperron_eq_phi_ext_add`: the Perron kernel splits as `y^s/s = phi_ext y s + 1/s`, `s ≠ 0`.

  FINDINGS. All true as stated, none vacuous. The hypotheses are stronger than needed:
  `0 < y` is unused everywhere (Rocq's `ln y = 0` for `y ≤ 0`, so `Cpw y ≡ 1` and `phi_ext y`
  is `0` off `0` and `ln y = 0` at `0`); `0 < c`, `0 < U`, `0 < T` and the four continuity
  witnesses of `phi_ext_rect_loop` are unnecessary (the loop vanishes for every rectangle,
  even degenerate ones, `phi_ext_rect_loop_all`), and each witness always holds
  (`Ccont_edge`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CexpRemainder
import TDLean.Spectral.PerronPower
import TDLean.Spectral.CPathFTC
import TDLean.Spectral.CTruncCauchy
import Mathlib.Analysis.Complex.RemovableSingularity

namespace TDLean.Spectral.PerronRemovable

open Complex Set Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.CPrimConv TDLean.Spectral.CGoursatExcept

/-- ORACLE: spectral-theory/PerronRemovable.v : Ceq0_dec. Decidability of `w = 0`
(classical; Rocq's is by `Req_dec_T` on both components). -/
noncomputable def Ceq0_dec (w : ℂ) : Decidable (w = 0) := Classical.dec _

/-- ORACLE: spectral-theory/PerronRemovable.v : exp_le_compat. -/
theorem exp_le_compat (a b : ℝ) (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 h

/-- ORACLE: spectral-theory/PerronRemovable.v : Cmod_C0. -/
theorem Cmod_C0 : ‖(0 : ℂ)‖ = 0 := norm_zero

/-- ORACLE: spectral-theory/PerronRemovable.v : qy. The raw quotient `(y^s − 1) · s⁻¹`. -/
noncomputable def qy (y : ℝ) (s : ℂ) : ℂ := (Cpw y s - 1) * s⁻¹

/-- ORACLE: spectral-theory/PerronRemovable.v : phi_ext.
The removable extension: `ln y` at `0`, `qy y s` elsewhere. -/
noncomputable def phi_ext (y : ℝ) (s : ℂ) : ℂ :=
  open Classical in if s = 0 then (ln y : ℂ) else qy y s

/-- ORACLE: spectral-theory/PerronRemovable.v : phi_ext_at0. -/
theorem phi_ext_at0 (y : ℝ) : phi_ext y 0 = (ln y : ℂ) := by simp [phi_ext]

/-- ORACLE: spectral-theory/PerronRemovable.v : phi_ext_off0. -/
theorem phi_ext_off0 (y : ℝ) (s : ℂ) (hs : s ≠ 0) : phi_ext y s = qy y s := by
  simp [phi_ext, hs]

/-! ## Local agreement and holomorphy off `0` -/

/-- ORACLE: spectral-theory/PerronRemovable.v : is_Cderiv_congr.
Derivatives transfer between functions agreeing on a ball. -/
theorem is_Cderiv_congr (F G : ℂ → ℂ) (z d : ℂ) (r : ℝ) (hr : 0 < r)
    (hag : ∀ w, ‖w - z‖ < r → F w = G w) (hG : HasDerivAt G d z) : HasDerivAt F d z := by
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  exact hag w (by rwa [Metric.mem_ball, dist_eq_norm] at hw)

/-- ORACLE: spectral-theory/PerronRemovable.v : qy_holo. -/
theorem qy_holo (y : ℝ) (s : ℂ) (_hy : 0 < y) (hs : s ≠ 0) : ∃ d, HasDerivAt (qy y) d s :=
  ⟨_, CHoloCalculus.Cderiv_div ((CPower.Cpw_deriv_all y s).sub_const 1) (hasDerivAt_id s) hs⟩

/-- ORACLE: spectral-theory/PerronRemovable.v : phi_ext_holo_off0. -/
theorem phi_ext_holo_off0 (y : ℝ) (s : ℂ) (hy : 0 < y) (hs : s ≠ 0) :
    ∃ d, HasDerivAt (phi_ext y) d s := by
  obtain ⟨d, hd⟩ := qy_holo y s hy hs
  refine ⟨d, is_Cderiv_congr _ _ s d ‖s‖ (norm_pos_iff.2 hs) (fun w hw => ?_) hd⟩
  refine phi_ext_off0 y w fun h0 => ?_
  rw [h0, zero_sub, norm_neg] at hw
  exact lt_irrefl _ hw

/-! ## The removability estimate -/

/-- ORACLE: spectral-theory/PerronRemovable.v : qy_remainder.
`‖qy y w − ln y‖ ≤ 3 ‖w‖ |ln y|² e^{‖w‖ |ln y|}` for `w ≠ 0` (`y > 0` is unused). -/
theorem qy_remainder (y : ℝ) (w : ℂ) (_hy : 0 < y) (hw : w ≠ 0) :
    ‖qy y w - (ln y : ℂ)‖ ≤ 3 * ‖w‖ * |ln y| ^ 2 * Real.exp (‖w‖ * |ln y|) := by
  set w' : ℂ := w * (ln y : ℂ) with hw'
  have hid : qy y w - (ln y : ℂ) = (Complex.exp w' - 1 - w') * w⁻¹ := by
    rw [qy, CPower.Cpw_eq_exp, ← hw']
    field_simp
    ring
  have hmw : ‖w'‖ = ‖w‖ * |ln y| := by rw [hw', norm_mul, norm_real, Real.norm_eq_abs]
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [hid, norm_mul, norm_inv]
  calc ‖Complex.exp w' - 1 - w'‖ * ‖w‖⁻¹
      ≤ 3 * ‖w'‖ ^ 2 * Real.exp ‖w'‖ * ‖w‖⁻¹ :=
        mul_le_mul_of_nonneg_right (CexpRemainder.Cexpf_remainder w') (inv_nonneg.2 hr.le)
    _ = 3 * ‖w‖ * |ln y| ^ 2 * Real.exp (‖w‖ * |ln y|) := by
        rw [hmw]; field_simp

/-! ## `phi_ext` is `dslope`, hence entire (beyond Rocq) -/

/-- `phi_ext y = dslope (Cpw y) 0`, every real `y`. -/
theorem phi_ext_eq_dslope (y : ℝ) : phi_ext y = dslope (Cpw y) 0 := by
  funext s
  by_cases hs : s = 0
  · subst hs
    rw [phi_ext_at0, dslope_same, (CPower.Cpw_deriv_all y 0).deriv, PerronPower.Cpw_exp0,
      mul_one]
  · rw [phi_ext_off0 y s hs, dslope_of_ne _ hs, slope_def_module, PerronPower.Cpw_exp0, qy,
      sub_zero, smul_eq_mul, mul_comm]

/-- For `y > 0`, `qy y s = (y^s − 1)/s` (mathlib `cpow`) for every `s`. -/
theorem qy_eq_cpow {y : ℝ} (hy : 0 < y) (s : ℂ) : qy y s = ((y : ℂ) ^ s - 1) / s := by
  rw [qy, Cpw_eq_cpow hy, div_eq_mul_inv]

/-- For `y > 0`, `phi_ext y = dslope (fun s ↦ y^s) 0`: the removable extension of
`(y^s − 1)/s`, with value `log y` at `0`. -/
theorem phi_ext_eq_dslope_cpow {y : ℝ} (hy : 0 < y) :
    phi_ext y = dslope (fun s : ℂ => (y : ℂ) ^ s) 0 := by
  rw [phi_ext_eq_dslope]
  congr 1
  funext s
  exact Cpw_eq_cpow hy s

/-- **`phi_ext y` is entire**, every real `y` (removable singularity theorem). -/
theorem differentiable_phi_ext (y : ℝ) : Differentiable ℂ (phi_ext y) := by
  rw [phi_ext_eq_dslope, ← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope univ_mem).2
    (PerronPower.differentiable_Cpw y).differentiableOn

theorem continuous_phi_ext (y : ℝ) : Continuous (phi_ext y) :=
  (differentiable_phi_ext y).continuous

/-- The Perron kernel splits as `y^s/s = phi_ext y s + 1/s` off `0`. -/
theorem Kperron_eq_phi_ext_add (y : ℝ) (s : ℂ) (hs : s ≠ 0) :
    PerronPower.Kperron y s = phi_ext y s + s⁻¹ := by
  rw [phi_ext_off0 y s hs, qy, PerronPower.Kperron]; ring

/-! ## Boundedness and continuity -/

/-- ORACLE: spectral-theory/PerronRemovable.v : phi_ext_bd. -/
theorem phi_ext_bd (y : ℝ) (_hy : 0 < y) :
    ∃ M eta, 0 < eta ∧ ∀ w, ‖w - 0‖ < eta → ‖phi_ext y w‖ ≤ M := by
  obtain ⟨del, hdel, h⟩ :=
    Metric.continuousAt_iff.1 (continuous_phi_ext y).continuousAt (1 : ℝ) one_pos
  refine ⟨‖phi_ext y 0‖ + 1, del, hdel, fun w hw => ?_⟩
  have := h (x := w) (by rwa [dist_eq_norm])
  rw [dist_eq_norm] at this
  linarith [norm_le_insert' (phi_ext y w) (phi_ext y 0)]

/-- ORACLE: spectral-theory/PerronRemovable.v : Rabs_Re_le_Cmod. -/
theorem Rabs_Re_le_Cmod (c : ℂ) : |c.re| ≤ ‖c‖ := abs_re_le_norm c

/-- ORACLE: spectral-theory/PerronRemovable.v : Rabs_Im_le_Cmod. -/
theorem Rabs_Im_le_Cmod (c : ℂ) : |c.im| ≤ ‖c‖ := abs_im_le_norm c

/-- ORACLE: spectral-theory/PerronRemovable.v : Cmod_le_sum. -/
theorem Cmod_le_sum (c : ℂ) : ‖c‖ ≤ |c.re| + |c.im| := norm_le_abs_re_add_abs_im c

/-- ORACLE: spectral-theory/PerronRemovable.v : continuity_pt_from_bound. -/
theorem continuity_pt_from_bound (f : ℝ → ℝ) (x : ℝ)
    (hb : ∀ eps, 0 < eps → ∃ del, 0 < del ∧ ∀ u, |u - x| < del → |f u - f x| < eps) :
    continuity_pt f x := by
  intro eps heps
  obtain ⟨del, hdel, hc⟩ := hb eps heps
  exact ⟨del, hdel, fun u hu => hc u hu.2⟩

/-- ORACLE: spectral-theory/PerronRemovable.v : continuity_pt_bound. -/
theorem continuity_pt_bound (f : ℝ → ℝ) (x : ℝ) (hf : continuity_pt f x) :
    ∀ eps, 0 < eps → ∃ del, 0 < del ∧ ∀ u, |u - x| < del → |f u - f x| < eps := by
  intro eps heps
  obtain ⟨del, hdel, hc⟩ := hf eps heps
  refine ⟨del, hdel, fun u hu => ?_⟩
  by_cases hux : x = u
  · subst hux; simpa using heps
  · exact hc u ⟨hux, hu⟩

/-- ORACLE: spectral-theory/PerronRemovable.v : ptcont_CcontC.
Pointwise ε–δ continuity everywhere gives `CcontC`. -/
theorem ptcont_CcontC (F : ℂ → ℂ)
    (hF : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ w, ‖w - z‖ < del → ‖F w - F z‖ < eps) :
    CcontC F := by
  refine CcontC_of_continuous (Metric.continuous_iff.2 fun z eps heps => ?_)
  obtain ⟨del, hdel, h⟩ := hF z eps heps
  exact ⟨del, hdel, fun w hw => by rw [dist_eq_norm] at hw ⊢; exact h w hw⟩

/-- ORACLE: spectral-theory/PerronRemovable.v : phi_ext_ptcont.
ε–δ continuity of `phi_ext y` at every point, `0` included. -/
theorem phi_ext_ptcont (y : ℝ) (_hy : 0 < y) :
    ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ w, ‖w - z‖ < del →
      ‖phi_ext y w - phi_ext y z‖ < eps := by
  intro z eps heps
  obtain ⟨del, hdel, h⟩ :=
    Metric.continuousAt_iff.1 (continuous_phi_ext y).continuousAt eps heps
  exact ⟨del, hdel, fun w hw => by
    have := h (x := w) (by rwa [dist_eq_norm]); rwa [dist_eq_norm] at this⟩

/-- ORACLE: spectral-theory/PerronRemovable.v : phi_ext_cont. -/
theorem phi_ext_cont (y : ℝ) (hy : 0 < y) : CcontC (phi_ext y) :=
  ptcont_CcontC _ (phi_ext_ptcont y hy)

/-! ## The rectangle loop -/

/-- ORACLE: spectral-theory/PerronRemovable.v : Uall. The whole plane. -/
def Uall : ℂ → Prop := fun _ => True

/-- ORACLE: spectral-theory/PerronRemovable.v : Uall_conv. -/
theorem Uall_conv : Convex Uall := fun _ _ _ _ _ _ => trivial

/-- ORACLE: spectral-theory/PerronRemovable.v : Uall_open. -/
theorem Uall_open : Open Uall := fun _ _ => ⟨1, one_pos, fun _ _ => trivial⟩

/-- ORACLE: spectral-theory/PerronRemovable.v : PE.
`PE y = PrimE (phi_ext y) 1`, the segment-integral primitive based at `1`. -/
noncomputable def PE (y : ℝ) : ℂ → ℂ := PrimE (phi_ext y) 1

/-- ORACLE: spectral-theory/PerronRemovable.v : HH_all.
`PE y` is a primitive of `phi_ext y` on all of `ℂ` (via `PrimE_deriv`, exceptional point `0`). -/
theorem HH_all (y : ℝ) (hy : 0 < y) (z : ℂ) : HasDerivAt (PE y) (phi_ext y z) z :=
  PrimE_deriv (U := Uall) (p := 0) Uall_conv Uall_open (phi_ext_cont y hy) trivial
    (fun z _ hz => phi_ext_holo_off0 y z hy hz) (phi_ext_bd y hy)
    (fun _ _ => (continuous_phi_ext y).continuousAt) trivial z trivial

/-- Every edge integrand is continuous: the Rocq witnesses always exist. -/
theorem Ccont_edge (y : ℝ) (P Q : ℂ) :
    Ccont fun u => phi_ext y (seg P Q u) * seg' P Q u :=
  (Ccont_iff _).2 (((continuous_phi_ext y).comp (Ccont_seg P Q)).mul (Ccont_seg' P Q))

/-- ORACLE: spectral-theory/PerronRemovable.v : Iedge.
Each edge integral telescopes: `∫_{[P,Q]} phi_ext y = PE y Q − PE y P`. -/
theorem Iedge (y : ℝ) (hy : 0 < y) (P Q : ℂ)
    (Hf : Ccont fun u => phi_ext y (seg P Q u) * seg' P Q u) :
    pathint (seg P Q) (seg' P Q) (phi_ext y) 0 1 = PE y Q - PE y P := by
  rw [CPathFTC.pathint_FTC_pathint (PE y) (phi_ext y) (seg P Q) (seg' P Q) ((Ccont_iff _).1 Hf)
    0 1 zero_le_one (fun s _ _ => HH_all y hy (seg P Q s))
    (fun s _ _ => CTruncCauchy.chord_Re_deriv P Q s)
    (fun s _ _ => CTruncCauchy.chord_Im_deriv P Q s), seg_1, seg_0]

/-- ORACLE: spectral-theory/PerronRemovable.v : phi_ext_rect_loop.
**`∮_rect (y^s − 1)/s = 0`**: the four edge integrals of `phi_ext y` around the rectangle
`c − iT → c + iT → −U + iT → −U − iT → c − iT` sum to `0`. -/
theorem phi_ext_rect_loop (y : ℝ) (hy : 0 < y) (c Uu T : ℝ) (_hc : 0 < c) (_hU : 0 < Uu)
    (_hT : 0 < T)
    (Hf1 : Ccont fun u => phi_ext y (seg ⟨c, -T⟩ ⟨c, T⟩ u) * seg' ⟨c, -T⟩ ⟨c, T⟩ u)
    (Hf2 : Ccont fun u => phi_ext y (seg ⟨c, T⟩ ⟨-Uu, T⟩ u) * seg' ⟨c, T⟩ ⟨-Uu, T⟩ u)
    (Hf3 : Ccont fun u => phi_ext y (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩ u) * seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩ u)
    (Hf4 : Ccont fun u => phi_ext y (seg ⟨-Uu, -T⟩ ⟨c, -T⟩ u) * seg' ⟨-Uu, -T⟩ ⟨c, -T⟩ u) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (phi_ext y) 0 1 +
      (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩) (phi_ext y) 0 1 +
      (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (phi_ext y) 0 1 +
        pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩) (phi_ext y) 0 1)) = 0 := by
  rw [Iedge y hy _ _ Hf1, Iedge y hy _ _ Hf2, Iedge y hy _ _ Hf3, Iedge y hy _ _ Hf4]
  ring

/-- `PE y` is a primitive of `phi_ext y` for **every** real `y` (no exceptional point needed:
`phi_ext y` is entire). -/
theorem HH_all' (y : ℝ) (z : ℂ) : HasDerivAt (PE y) (phi_ext y z) z :=
  PrimE_deriv (U := Uall) (p := 0) Uall_conv Uall_open
    (CcontC_of_continuous (continuous_phi_ext y)) trivial
    (fun z _ _ => ⟨_, ((differentiable_phi_ext y) z).hasDerivAt⟩)
    (by
      obtain ⟨del, hdel, h⟩ :=
        Metric.continuousAt_iff.1 (continuous_phi_ext y).continuousAt (1 : ℝ) one_pos
      refine ⟨‖phi_ext y 0‖ + 1, del, hdel, fun w hw => ?_⟩
      have := h (x := w) (by rwa [dist_eq_norm])
      rw [dist_eq_norm] at this
      linarith [norm_le_insert' (phi_ext y w) (phi_ext y 0)])
    (fun z _ => (continuous_phi_ext y).continuousAt) trivial z trivial

/-- `phi_ext_rect_loop` with no hypotheses: every real `y`, `c`, `U`, `T`. -/
theorem phi_ext_rect_loop_all (y c Uu T : ℝ) :
    pathint (seg ⟨c, -T⟩ ⟨c, T⟩) (seg' ⟨c, -T⟩ ⟨c, T⟩) (phi_ext y) 0 1 +
      (pathint (seg ⟨c, T⟩ ⟨-Uu, T⟩) (seg' ⟨c, T⟩ ⟨-Uu, T⟩) (phi_ext y) 0 1 +
      (pathint (seg ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (seg' ⟨-Uu, T⟩ ⟨-Uu, -T⟩) (phi_ext y) 0 1 +
        pathint (seg ⟨-Uu, -T⟩ ⟨c, -T⟩) (seg' ⟨-Uu, -T⟩ ⟨c, -T⟩) (phi_ext y) 0 1)) = 0 := by
  have edge : ∀ P Q : ℂ, pathint (seg P Q) (seg' P Q) (phi_ext y) 0 1 = PE y Q - PE y P :=
    fun P Q => by
      rw [CPathFTC.pathint_FTC_pathint (PE y) (phi_ext y) (seg P Q) (seg' P Q)
        ((Ccont_iff _).1 (Ccont_edge y P Q)) 0 1 zero_le_one
        (fun s _ _ => HH_all' y (seg P Q s)) (fun s _ _ => CTruncCauchy.chord_Re_deriv P Q s)
        (fun s _ _ => CTruncCauchy.chord_Im_deriv P Q s), seg_1, seg_0]
  rw [edge, edge, edge, edge]
  ring

/-- **mathlib form**: the boundary integral of `phi_ext y` over any rectangle with opposite
corners `z`, `w` vanishes (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`). -/
theorem phi_ext_rect_boundary (y : ℝ) (z w : ℂ) :
    (∫ x : ℝ in z.re..w.re, phi_ext y (x + z.im * I)) -
        (∫ x : ℝ in z.re..w.re, phi_ext y (x + w.im * I)) +
      I • (∫ t : ℝ in z.im..w.im, phi_ext y (w.re + t * I)) -
      I • (∫ t : ℝ in z.im..w.im, phi_ext y (z.re + t * I)) = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ z w
    (differentiable_phi_ext y).differentiableOn

end TDLean.Spectral.PerronRemovable
