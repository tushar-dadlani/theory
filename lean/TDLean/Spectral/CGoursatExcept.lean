/-
  TDLean.Spectral.CGoursatExcept

  ORACLE: spectral-theory/CGoursatExcept.v

  WHAT THE ROCQ FILE PROVES. Goursat's theorem with one exceptional point: if `h` is
  continuous (`CcontC h`), holomorphic on a convex `U` except at `p ∈ U`, and bounded near
  `p`, then every triangle with vertices in `U` has `tri_int h = 0` (`tri_int_except`). Hence,
  on an open convex `U` (and `F` continuous at each point of `U`), the segment integral
  `PrimE z = ∫_{[z0, z]} F` is a primitive of `F` on `U` (`PrimE_diff`, `PrimE_deriv`) and the
  integral of `F` over every closed `C¹` path in `U` vanishes (`pathint_loop_except`).
  Ingredients:
  * Chasles at an arbitrary parameter: `∫_{[a,c]} = ∫_{[a, seg a c δ]} + ∫_{[seg a c δ, c]}`
    (`seg_split_param`, with the reparametrisation identities `seg_sp1`, `seg_sp2`, `scal_sp1`,
    `scal_sp2` and continuity `HGsp1`, `HGsp2`);
  * cutting the corner at `p` (`tri_corner_split`), the signed areas of the pieces
    (`sarea_seg1`, `sarea_bd`, `sarea_pd`), `p` lies outside the two other pieces
    (`p_notin_1`, `p_notin_2`), and the corner shrinks (`perim_corner`, `corner_edge`), so an
    ML bound kills it (`tri_except_vertex`);
  * collinear triangles vanish for merely continuous `h` (`extract_t`, `seg_chasles_collinear`,
    `tri_int_collinear`).

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `Cmod` the norm, `is_Cderiv h z d` is
  `HasDerivAt h d z`; `tri_int h Hcont` is `CTriangle.tri_int h` (interval integrals, no
  witness); `seg_int`, `seg`, `pathint` are the repository's (`CSegInt`, `CPathIntegral`);
  `sarea`, `InTri` are `CGoursatConv`'s, `perim` is `CGoursatML`'s, Rocq's `Convex`, `Open` are
  `CPrimConv`'s (= mathlib's `Convex ℝ`, `IsOpen`). The section hypothesis `HFcont`
  (ε–δ continuity of `F` at points of `U`) is `∀ z, U z → ContinuousAt F z`
  (`Metric.continuousAt_iff`). Section variables become explicit hypotheses.

  MATHLIB IDENTIFICATIONS. Mathlib has Cauchy–Goursat with countably many exceptional points
  for rectangles and circles
  (`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`,
  `circleIntegral_eq_zero_of_differentiable_on_off_countable`; the one-point circle case is
  `circleIntegral_except_mathlib` here), not for triangles or general loops. `PrimE` witnesses
  `Complex.IsExactOn F U` on an open convex `U` for continuous `F` differentiable off `p`
  (`isExactOn_PrimE`); `PrimE F z0 z = TDLean.Newman.chordIntegral F z0 z`. `seg_split_param`
  is `intervalIntegral.integral_add_adjacent_intervals` after the affine change of variables
  `intervalIntegral.smul_integral_comp_mul_add` (`edge_seg_seg`). The closed triangle is
  `convexHull ℝ {v0, v1, v2}` (`CGoursatConv.InTri_iff_mem_convexHull`).

  FINDINGS. All true as stated, none vacuous. `seg_split_param` holds for every real `δ`
  (the hypothesis `0 ≤ δ ≤ 1` is unnecessary given `CcontC f`, which makes `f` continuous along
  the whole line; `seg_split_param_all`), so `seg_chasles_collinear` needs no case split.
  `tri_corner_split` needs no restriction on `δ` either. The boundedness hypothesis near `p` is
  implied by continuity of `h` (`isExactOn_PrimE` assumes only `Continuous`). Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPrimConv
import TDLean.Spectral.CGoursat
import Mathlib.Analysis.Complex.CauchyIntegral

namespace TDLean.Spectral.CGoursatExcept

open Complex Set Filter Topology Asymptotics TDLean.Spectral.CIntegral2
  TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt TDLean.Spectral.CTriangle
  TDLean.Spectral.CGoursatConv TDLean.Spectral.CGoursatML TDLean.Spectral.CPrimConv

/-! ## Chasles at an arbitrary parameter -/

/-- The edge between two points of the line through `a`, `c` is an interval integral along
the line (no continuity hypothesis). -/
theorem edge_seg_seg (f : ℂ → ℂ) (a c : ℂ) (s r : ℝ) :
    edge f (seg a c s) (seg a c r) = ∫ v in s..r, f (seg a c v) * (c - a) := by
  have h := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (fun v => f (seg a c v) * (c - a)) (r - s) s
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at h
  rw [← h, edge, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have e : seg (seg a c s) (seg a c r) u = seg a c ((r - s) * u + s) := by
    simp only [seg]; push_cast; ring
  rw [e]
  generalize f (seg a c ((r - s) * u + s)) = w
  change w * _ = ((r - s : ℝ) : ℂ) * (w * (c - a))
  simp only [seg]; push_cast; ring

theorem edge_eq_integral (f : ℂ → ℂ) (a c : ℂ) :
    edge f a c = ∫ v in (0 : ℝ)..1, f (seg a c v) * (c - a) := rfl

section SplitParam

variable (f : ℂ → ℂ) (a c : ℂ)

/-- ORACLE: spectral-theory/CGoursatExcept.v : seg_sp1. -/
theorem seg_sp1 (delta v : ℝ) : seg a c (delta * v + 0) = seg a (seg a c delta) v := by
  simp only [seg]; push_cast; ring

/-- ORACLE: spectral-theory/CGoursatExcept.v : seg_sp2. -/
theorem seg_sp2 (delta v : ℝ) :
    seg a c ((1 - delta) * v + delta) = seg (seg a c delta) c v := by
  simp only [seg]; push_cast; ring

/-- ORACLE: spectral-theory/CGoursatExcept.v : scal_sp1. -/
theorem scal_sp1 (delta : ℝ) : (delta : ℂ) * (c - a) = seg a c delta - a := by
  simp only [seg]; ring

/-- ORACLE: spectral-theory/CGoursatExcept.v : scal_sp2. -/
theorem scal_sp2 (delta : ℝ) : ((1 - delta : ℝ) : ℂ) * (c - a) = c - seg a c delta := by
  simp only [seg]; push_cast; ring

variable {f}

/-- ORACLE: spectral-theory/CGoursatExcept.v : HGsp1. -/
theorem HGsp1 (Hf : CcontC f) (delta : ℝ) :
    Continuous fun v : ℝ => (delta : ℂ) * (f (seg a c (delta * v + 0)) * seg' a c v) :=
  continuous_const.mul (((continuous_seg_of_CcontC Hf a c).comp
    (by fun_prop : Continuous fun v : ℝ => delta * v + 0)).mul continuous_const)

/-- ORACLE: spectral-theory/CGoursatExcept.v : HGsp2. -/
theorem HGsp2 (Hf : CcontC f) (delta : ℝ) :
    Continuous fun v : ℝ =>
      ((1 - delta : ℝ) : ℂ) * (f (seg a c ((1 - delta) * v + delta)) * seg' a c v) :=
  continuous_const.mul (((continuous_seg_of_CcontC Hf a c).comp
    (by fun_prop : Continuous fun v : ℝ => (1 - delta) * v + delta)).mul continuous_const)

/-- Chasles for `edge` at any real parameter, `f` continuous along the line. -/
theorem edge_split_param (hf : Continuous fun u => f (seg a c u)) (delta : ℝ) :
    edge f a c = edge f a (seg a c delta) + edge f (seg a c delta) c := by
  have h0 : seg a c 0 = a := seg_0 a c
  have h1 : seg a c 1 = c := seg_1 a c
  have hi : ∀ s r : ℝ, IntervalIntegrable (fun v => f (seg a c v) * (c - a)) MeasureTheory.volume
      s r := fun s r => (hf.mul continuous_const).intervalIntegrable s r
  have e1 := edge_seg_seg f a c 0 1
  rw [h0, h1] at e1
  have e2 := edge_seg_seg f a c 0 delta
  rw [h0] at e2
  have e3 := edge_seg_seg f a c delta 1
  rw [h1] at e3
  rw [e1, e2, e3, intervalIntegral.integral_add_adjacent_intervals (hi 0 delta) (hi delta 1)]

/-- `seg_split_param` for every real `δ` (the Rocq hypothesis `0 ≤ δ ≤ 1` is not needed). -/
theorem seg_split_param_all (Hf : CcontC f) (delta : ℝ) :
    seg_int f a c = seg_int f a (seg a c delta) + seg_int f (seg a c delta) c := by
  rw [seg_int_eq (continuous_seg_of_CcontC Hf _ _), seg_int_eq (continuous_seg_of_CcontC Hf _ _),
    seg_int_eq (continuous_seg_of_CcontC Hf _ _)]
  exact edge_split_param a c (continuous_seg_of_CcontC Hf a c) delta

/-- ORACLE: spectral-theory/CGoursatExcept.v : seg_split_param. -/
theorem seg_split_param (Hf : CcontC f) (delta : ℝ) (_hd : 0 ≤ delta ∧ delta ≤ 1) :
    seg_int f a c = seg_int f a (seg a c delta) + seg_int f (seg a c delta) c :=
  seg_split_param_all a c Hf delta

end SplitParam

/-! ## Cutting the corner at `p` -/

/-- ORACLE: spectral-theory/CGoursatExcept.v : tri_corner_split. (`0 ≤ δ ≤ 1` unnecessary.) -/
theorem tri_corner_split (f : ℂ → ℂ) (Hf : CcontC f) (p a b : ℂ) (delta : ℝ)
    (_hd : 0 ≤ delta ∧ delta ≤ 1) :
    tri_int f p a b =
      tri_int f p (seg p a delta) (seg p b delta) +
        (tri_int f (seg p a delta) a b + tri_int f (seg p a delta) b (seg p b delta)) := by
  have ha := edge_split_param p a (continuous_seg_of_CcontC Hf p a) delta
  have hb := edge_split_param p b (continuous_seg_of_CcontC Hf p b) delta
  simp only [tri_int]
  rw [edge_reverse f p b, edge_reverse f p (seg p b delta), edge_reverse f (seg p a delta) b,
    edge_reverse f (seg p a delta) (seg p b delta), edge_reverse f (seg p b delta) b, ha, hb]
  ring

/-- ORACLE: spectral-theory/CGoursatExcept.v : sarea_seg1. -/
theorem sarea_seg1 (p a b : ℂ) (delta : ℝ) :
    sarea (seg p a delta) a b = (1 - delta) * sarea p a b := by
  simp only [sarea, cross, seg, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im]; ring

/-- ORACLE: spectral-theory/CGoursatExcept.v : sarea_bd. -/
theorem sarea_bd (p a b : ℂ) (delta : ℝ) :
    sarea (seg p a delta) b (seg p b delta) = delta * (1 - delta) * sarea p a b := by
  simp only [sarea, cross, seg, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im]; ring

/-- ORACLE: spectral-theory/CGoursatExcept.v : sarea_pd. -/
theorem sarea_pd (p a b : ℂ) (delta : ℝ) :
    sarea (seg p a delta) p (seg p b delta) = -(delta * delta) * sarea p a b := by
  simp only [sarea, cross, seg, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im]; ring

/-- ORACLE: spectral-theory/CGoursatExcept.v : p_notin_1. -/
theorem p_notin_1 (p a b : ℂ) (delta : ℝ) (hs : sarea p a b ≠ 0) (hd : 0 < delta ∧ delta < 1) :
    ¬ InTri (seg p a delta) a b p := by
  rintro ⟨al, be, ga, hal, hbe, hga, hsum, hp⟩
  have hbary := sarea_bary_a al be ga (seg p a delta) a b hsum
  rw [← hp, sarea_seg1] at hbary
  have h0 : (al * (1 - delta) - 1) * sarea p a b = 0 := by linear_combination -hbary
  rcases mul_eq_zero.1 h0 with h | h
  · have : al ≤ 1 := by linarith
    nlinarith [mul_pos (show 0 < 1 - al + al * delta by nlinarith) hd.1]
  · exact hs h

/-- ORACLE: spectral-theory/CGoursatExcept.v : p_notin_2. -/
theorem p_notin_2 (p a b : ℂ) (delta : ℝ) (hs : sarea p a b ≠ 0) (hd : 0 < delta ∧ delta < 1) :
    ¬ InTri (seg p a delta) b (seg p b delta) p := by
  rintro ⟨al, be, ga, hal, hbe, hga, hsum, hp⟩
  have hbary := sarea_bary_b al be ga (seg p a delta) b (seg p b delta) hsum
  rw [← hp, sarea_pd, sarea_bd] at hbary
  have h0 : (be * (delta * (1 - delta)) + delta * delta) * sarea p a b = 0 := by
    linear_combination -hbary
  rcases mul_eq_zero.1 h0 with h | h
  · have : 0 < delta * delta := by nlinarith
    have : 0 ≤ be * (delta * (1 - delta)) := mul_nonneg hbe (by nlinarith)
    linarith
  · exact hs h

/-- ORACLE: spectral-theory/CGoursatExcept.v : perim_corner. -/
theorem perim_corner (p a b : ℂ) (delta : ℝ) (hd : 0 ≤ delta) :
    perim p (seg p a delta) (seg p b delta) = delta * (‖a - p‖ + ‖b - a‖ + ‖b - p‖) := by
  have e1 : seg p a delta - p = (delta : ℂ) * (a - p) := by simp only [seg]; ring
  have e2 : seg p b delta - seg p a delta = (delta : ℂ) * (b - a) := by simp only [seg]; ring
  have e3 : p - seg p b delta = (delta : ℂ) * (p - b) := by simp only [seg]; ring
  rw [perim, e1, e2, e3, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_nonneg hd, norm_sub_rev p b]; ring

/-- ORACLE: spectral-theory/CGoursatExcept.v : corner_edge.
Each point of the corner triangle's boundary is within `δ·D1` of `p`. -/
theorem corner_edge (p a b : ℂ) (delta s : ℝ) (hd : 0 ≤ delta) (hs : 0 ≤ s ∧ s ≤ 1) :
    ‖seg p (seg p a delta) s - p‖ ≤ delta * (‖a - p‖ + ‖b - a‖ + ‖b - p‖) ∧
    ‖seg (seg p a delta) (seg p b delta) s - p‖ ≤ delta * (‖a - p‖ + ‖b - a‖ + ‖b - p‖) ∧
    ‖seg (seg p b delta) p s - p‖ ≤ delta * (‖a - p‖ + ‖b - a‖ + ‖b - p‖) := by
  obtain ⟨hs0, hs1⟩ := hs
  have n1 := norm_nonneg (a - p); have n2 := norm_nonneg (b - a); have n3 := norm_nonneg (b - p)
  have hsd : 0 ≤ s * delta := mul_nonneg hs0 hd
  have hsd' : 0 ≤ (1 - s) * delta := mul_nonneg (by linarith) hd
  refine ⟨?_, ?_, ?_⟩
  · have e : seg p (seg p a delta) s - p = ((s * delta : ℝ) : ℂ) * (a - p) := by
      simp only [seg]; push_cast; ring
    rw [e, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hsd]
    nlinarith
  · have e : seg (seg p a delta) (seg p b delta) s - p =
        (delta : ℂ) * (a - p) + ((s * delta : ℝ) : ℂ) * (b - a) := by
      simp only [seg]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hd, abs_of_nonneg hsd]
    nlinarith
  · have e : seg (seg p b delta) p s - p = (((1 - s) * delta : ℝ) : ℂ) * (b - p) := by
      simp only [seg]; push_cast; ring
    rw [e, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hsd']
    nlinarith

/-- ORACLE: spectral-theory/CGoursatExcept.v : tri_except_vertex.
Goursat for a non-degenerate triangle with the exceptional point `p` as a vertex. -/
theorem tri_except_vertex (U : ℂ → Prop) (HU : Convex U) (h : ℂ → ℂ) (Hcont : CcontC h)
    (p a b : ℂ) (HUp : U p) (HUa : U a) (HUb : U b) (Hs : sarea p a b ≠ 0)
    (Hhol : ∀ z, U z → z ≠ p → ∃ d, HasDerivAt h d z)
    (Hbd : ∃ M eta, 0 < eta ∧ ∀ w, ‖w - p‖ < eta → ‖h w‖ ≤ M) :
    tri_int h p a b = 0 := by
  obtain ⟨M, eta, heta, HM⟩ := Hbd
  set D1 := ‖a - p‖ + ‖b - a‖ + ‖b - p‖ with hD1
  have hD1n : 0 ≤ D1 := by positivity
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (HM p (by simpa using heta))
  have hpiece : ∀ v0 v1 v2 : ℂ, U v0 → U v1 → U v2 → ¬ InTri v0 v1 v2 p →
      tri_int h v0 v1 v2 = 0 := fun v0 v1 v2 h0 h1 h2 hnp =>
    tri_int_conv' h Hcont v0 v1 v2 fun z hz =>
      Hhol z (convex_hull_subset U HU v0 v1 v2 h0 h1 h2 z hz) fun he => hnp (he ▸ hz)
  refine norm_eq_zero.1 (CGoursat.le_all_eps _ (M * D1) (norm_nonneg _) (by positivity)
    fun e he => ?_)
  set delta := min (min e (eta / (D1 + 1))) (1 / 2) with hdelta
  have hde : delta ≤ e := (min_le_left _ _).trans (min_le_left _ _)
  have hdeta : delta ≤ eta / (D1 + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hd0 : 0 < delta := lt_min (lt_min he (by positivity)) (by norm_num)
  have hd1 : delta < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hdD : delta * D1 < eta := by
    calc delta * D1 ≤ eta / (D1 + 1) * D1 := by gcongr
      _ < eta := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have HUpa : U (seg p a delta) := HU p a HUp HUa delta ⟨hd0.le, hd1.le⟩
  have HUpb : U (seg p b delta) := HU p b HUp HUb delta ⟨hd0.le, hd1.le⟩
  rw [tri_corner_split h Hcont p a b delta ⟨hd0.le, hd1.le⟩,
    hpiece _ _ _ HUpa HUa HUb (p_notin_1 p a b delta Hs ⟨hd0, hd1⟩),
    hpiece _ _ _ HUpa HUb HUpb (p_notin_2 p a b delta Hs ⟨hd0, hd1⟩), add_zero, add_zero]
  have hb : ∀ w, ‖w - p‖ ≤ delta * D1 → ‖h w‖ ≤ M := fun w hw => HM w (hw.trans_lt hdD)
  refine (tri_int_ML_sharp h p (seg p a delta) (seg p b delta) M
    (fun s h0 h1 => hb _ (corner_edge p a b delta s hd0.le ⟨h0, h1⟩).1)
    (fun s h0 h1 => hb _ (corner_edge p a b delta s hd0.le ⟨h0, h1⟩).2.1)
    (fun s h0 h1 => hb _ (corner_edge p a b delta s hd0.le ⟨h0, h1⟩).2.2)).trans ?_
  rw [perim_corner p a b delta hd0.le, ← hD1]
  calc M * (delta * D1) ≤ M * (e * D1) := by gcongr
    _ = M * D1 * e := by ring

/-! ## Degenerate (collinear) triangles -/

/-- ORACLE: spectral-theory/CGoursatExcept.v : extract_t.
A point collinear with `a ≠ c` lies on the line through them. -/
theorem extract_t (a b c : ℂ) (hac : a ≠ c) (hs : sarea a b c = 0) : ∃ t : ℝ, b = seg a c t := by
  have hca : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  set w := (b - a) / (c - a)
  have hw : w.im = 0 := by
    have hnum : (b - a).im * (c - a).re - (b - a).re * (c - a).im = 0 := by
      simp only [sarea, cross] at hs; linarith
    simp only [w, div_im]; rw [← sub_div, hnum, zero_div]
  refine ⟨w.re, ?_⟩
  have : ((w.re : ℝ) : ℂ) = w := Complex.ext (by simp) (by simp [hw])
  rw [seg, this]; simp only [w]; field_simp; ring

/-- ORACLE: spectral-theory/CGoursatExcept.v : seg_chasles_collinear.
(`a ≠ c` is only needed to write `b` on the line through `a`, `c`.) -/
theorem seg_chasles_collinear (f : ℂ → ℂ) (Hf : CcontC f) (a b c : ℂ) (hac : a ≠ c)
    (hs : sarea a b c = 0) : seg_int f a c = seg_int f a b + seg_int f b c := by
  obtain ⟨t, rfl⟩ := extract_t a b c hac hs
  exact seg_split_param_all a c Hf t

/-- ORACLE: spectral-theory/CGoursatExcept.v : tri_int_collinear.
Collinear triangles integrate to `0` for continuous `h`. -/
theorem tri_int_collinear (f : ℂ → ℂ) (Hf : CcontC f) (a b c : ℂ) (hs : sarea a b c = 0) :
    tri_int f a b c = 0 := by
  by_cases hac : a = c
  · subst hac; exact tri_int_deg20 f a b
  · obtain ⟨t, rfl⟩ := extract_t a b c hac hs
    have := edge_split_param a c (continuous_seg_of_CcontC Hf a c) t
    simp only [tri_int]
    rw [edge_reverse f a c, this]; ring

/-! ## Goursat with one exceptional point -/

/-- ORACLE: spectral-theory/CGoursatExcept.v : tri_int_except.
Every triangle with vertices in the convex `U` has `tri_int h = 0`, `h` continuous,
holomorphic on `U ∖ {p}`, bounded near `p ∈ U`. -/
theorem tri_int_except (U : ℂ → Prop) (HU : Convex U) (h : ℂ → ℂ) (Hcont : CcontC h)
    (p v0 v1 v2 : ℂ) (HUp : U p) (HU0 : U v0) (HU1 : U v1) (HU2 : U v2)
    (Hhol : ∀ z, U z → z ≠ p → ∃ d, HasDerivAt h d z)
    (Hbd : ∃ M eta, 0 < eta ∧ ∀ w, ‖w - p‖ < eta → ‖h w‖ ≤ M) :
    tri_int h v0 v1 v2 = 0 := by
  have hsub : ∀ a b, U a → U b → tri_int h p a b = 0 := fun a b ha hb => by
    by_cases hd : sarea p a b = 0
    · exact tri_int_collinear h Hcont p a b hd
    · exact tri_except_vertex U HU h Hcont p a b HUp ha hb hd Hhol Hbd
  rw [tri_split_vertex h p v0 v1 v2, hsub v0 v1 HU0 HU1, hsub v1 v2 HU1 HU2,
    hsub v2 v0 HU2 HU0]; ring

/-! ## The exceptional-point primitive -/

section ExceptPrim

variable (F : ℂ → ℂ) (z0 : ℂ)

/-- ORACLE: spectral-theory/CGoursatExcept.v : PrimE. `PrimE z = ∫_{[z0, z]} F`. -/
noncomputable def PrimE (z : ℂ) : ℂ := seg_int F z0 z

/-- `PrimE F z0 z` is `TDLean.Newman.chordIntegral F z0 z`. -/
theorem PrimE_eq_chordIntegral (HF : CcontC F) (z : ℂ) :
    PrimE F z0 z = TDLean.Newman.chordIntegral F z0 z :=
  seg_int_eq_chordIntegral (continuous_seg_of_CcontC HF z0 z)

variable {U : ℂ → Prop} {F z0} {p : ℂ}

/-- ORACLE: spectral-theory/CGoursatExcept.v : PrimE_diff. -/
theorem PrimE_diff (HU : Convex U) (HF : CcontC F) (HUp : U p)
    (HFhol : ∀ z, U z → z ≠ p → ∃ d, HasDerivAt F d z)
    (HFbd : ∃ M eta, 0 < eta ∧ ∀ w, ‖w - p‖ < eta → ‖F w‖ ≤ M) (HUz0 : U z0) (z k : ℂ)
    (hz : U z) (hzk : U (z + k)) : seg_int F z (z + k) = PrimE F z0 (z + k) - PrimE F z0 z := by
  have HG := tri_int_except U HU F HF p z0 z (z + k) HUp HUz0 hz hzk HFhol HFbd
  rw [tri_int_eq_seg_int _ _ _ _ (continuous_seg_of_CcontC HF _ _)
    (continuous_seg_of_CcontC HF _ _) (continuous_seg_of_CcontC HF _ _)] at HG
  have hrev : seg_int F (z + k) z0 = -seg_int F z0 (z + k) := by
    rw [seg_int_eq (continuous_seg_of_CcontC HF _ _), seg_int_eq (continuous_seg_of_CcontC HF _ _)]
    exact seg_reverse F z0 (z + k)
  rw [hrev] at HG
  simp only [PrimE]
  linear_combination HG

/-- ORACLE: spectral-theory/CGoursatExcept.v : PrimE_deriv.
On an open convex region, `PrimE` is a primitive of `F`, the exceptional point included. -/
theorem PrimE_deriv (HU : Convex U) (HO : Open U) (HF : CcontC F) (HUp : U p)
    (HFhol : ∀ z, U z → z ≠ p → ∃ d, HasDerivAt F d z)
    (HFbd : ∃ M eta, 0 < eta ∧ ∀ w, ‖w - p‖ < eta → ‖F w‖ ≤ M)
    (HFcont : ∀ z, U z → ContinuousAt F z) (HUz0 : U z0) (z : ℂ) (hz : U z) :
    HasDerivAt (PrimE F z0) (F z) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  obtain ⟨del, hdel, hcont⟩ := Metric.continuousAt_iff.1 (HFcont z hz) c hc
  obtain ⟨r, hr, hball⟩ := HO z hz
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hdel hr)] with k hk
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hk
  have hzk : U (z + k) := hball _ (by simpa using hk.2)
  rw [← PrimE_diff HU HF HUp HFhol HFbd HUz0 z k hz hzk,
    seg_int_eq (continuous_seg_of_CcontC HF _ _)]
  have hcF := continuous_seg_of_CcontC HF z (z + k)
  have e : (∫ u in (0 : ℝ)..1, F (seg z (z + k) u) * (z + k - z)) - k • F z =
      edge (fun w => F w - F z) z (z + k) := by
    rw [edge, smul_eq_mul]
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (f := fun u => F (seg z (z + k) u) * (z + k - z))
      (g := fun _ => F z * (z + k - z)) ((hcF.mul continuous_const).intervalIntegrable _ _)
      intervalIntegrable_const]
    simp [mul_comm]
  rw [e]
  refine (seg_int_ML_sharp _ z (z + k) c fun s hs0 hs1 => ?_).trans (by simp)
  refine (le_of_lt ?_)
  have : seg z (z + k) s - z = (s : ℂ) * k := by simp [seg]
  have hd : dist (seg z (z + k) s) z < del := by
    rw [dist_eq_norm, this, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    calc s * ‖k‖ ≤ 1 * ‖k‖ := by gcongr
      _ < del := by simpa using hk.1
  simpa [dist_eq_norm] using hcont hd

/-- ORACLE: spectral-theory/CGoursatExcept.v : pathint_loop_except.
The integral of `F` over a closed `C¹` path in the open convex `U` vanishes. -/
theorem pathint_loop_except (HU : Convex U) (HO : Open U) (HF : CcontC F) (HUp : U p)
    (HFhol : ∀ z, U z → z ≠ p → ∃ d, HasDerivAt F d z)
    (HFbd : ∃ M eta, 0 < eta ∧ ∀ w, ‖w - p‖ < eta → ‖F w‖ ≤ M)
    (HFcont : ∀ z, U z → ContinuousAt F z) (HUz0 : U z0)
    (gam gam' : ℝ → ℂ) (Hf : Ccont fun u => F (gam u) * gam' u) (a b : ℝ) (hab : a ≤ b)
    (hloop : gam a = gam b) (HUgam : ∀ s, a ≤ s ∧ s ≤ b → U (gam s))
    (HgR : ∀ s, a ≤ s ∧ s ≤ b → HasDerivAt (fun r => (gam r).re) (gam' s).re s)
    (HgI : ∀ s, a ≤ s ∧ s ≤ b → HasDerivAt (fun r => (gam r).im) (gam' s).im s) :
    pathint gam gam' F a b = 0 := by
  rw [pathint_eq Hf]
  exact CPathFTC.pathint_primitive_loop (PrimE F z0) F gam gam' ((Ccont_iff _).1 Hf) a b hab
    hloop (fun s h1 h2 => PrimE_deriv HU HO HF HUp HFhol HFbd HFcont HUz0 _ (HUgam s ⟨h1, h2⟩))
    (fun s h1 h2 => HgR s ⟨h1, h2⟩) fun s h1 h2 => HgI s ⟨h1, h2⟩

end ExceptPrim

/-! ## mathlib forms -/

/-- On an open convex set, a continuous function differentiable off one point has a
primitive: `Complex.IsExactOn` (no boundedness hypothesis needed). -/
theorem isExactOn_PrimE {V : Set ℂ} (hV : _root_.Convex ℝ V) (hO : IsOpen V) {G : ℂ → ℂ}
    {p : ℂ} (hp : p ∈ V) (hG : ∀ z ∈ V, z ≠ p → DifferentiableAt ℂ G z) (hcont : Continuous G)
    {w0 : ℂ} (hw0 : w0 ∈ V) : Complex.IsExactOn G V := by
  have hbd : ∃ M eta, 0 < eta ∧ ∀ w, ‖w - p‖ < eta → ‖G w‖ ≤ M := by
    obtain ⟨del, hdel, h⟩ := Metric.continuousAt_iff.1 hcont.continuousAt 1 one_pos
    refine ⟨‖G p‖ + 1, del, hdel, fun w hw => ?_⟩
    have := h (by rwa [dist_eq_norm])
    rw [dist_eq_norm] at this
    linarith [norm_le_insert' (G w) (G p)]
  exact ⟨PrimE G w0, fun z hz => PrimE_deriv (U := (· ∈ V)) ((Convex_iff V).2 hV)
    ((Open_iff V).2 hO) (CcontC_of_continuous hcont) hp
    (fun z hz hne => ⟨_, (hG z hz hne).hasDerivAt⟩) hbd
    (fun z _ => hcont.continuousAt) hw0 z hz⟩

/-- Mathlib's version on circles (any countable exceptional set; here one point):
`∮ z in C(c, R), F z = 0` for `F` continuous on the closed disc, differentiable off `p`. -/
theorem circleIntegral_except_mathlib {F : ℂ → ℂ} {c p : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hc : ContinuousOn F (Metric.closedBall c R))
    (hd : ∀ z ∈ Metric.ball c R \ {p}, DifferentiableAt ℂ F z) :
    (∮ z in C(c, R), F z) = 0 :=
  circleIntegral_eq_zero_of_differentiable_on_off_countable hR (countable_singleton p) hc hd

end TDLean.Spectral.CGoursatExcept
