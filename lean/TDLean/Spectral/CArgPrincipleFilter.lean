/-
  TDLean.Spectral.CArgPrincipleFilter

  ORACLE: spectral-theory/CArgPrincipleFilter.v

  What the Rocq file proves. The argument principle on the rectangle `[x0, x1] × [y0, y1]`
  (`x0 < x1`, `y0 < y1`) counting only the points of `l` strictly inside
  (`arg_principle_rect_filter`): with the hypotheses of `CArgPrincipleRect.arg_principle_rect`
  but "every element of `l` is inside" weakened to "no element of `l` lies on the four
  boundary lines `Re z = x0, x1`, `Im z = y0, y1`" (`OffLines`), the counterclockwise boundary
  integral of `Fd/F` is `#(filter insideb l) · 2πi`. Route: the decidable test `insideb`
  (`insideb_true`, `insideb_false`); off the lines no edge meets the point
  (`offlines_edge_ne`); the pole sum splits on `insideb`, each head pole contributing `2πi`
  (`RectWindingGen.rect_winding_interior`) or `0` (`CRectWindingExt.rect_winding_off_box`)
  (`lsum_rect_filter`); then `edge_reduce` and the cofactor loop (`CLoopCofactor`).

  Transcription. `insideb` is a `Bool` built from `decide` on the four strict inequalities
  (Rocq's `Rlt_dec`); `filter` is `List.filter`, `length` is `List.length`, the four-edge sum
  is `CArgPrincipleRect.rectLoop`. As in `CArgPrincipleRect`, Lean's `pathint` takes no
  continuity witness, so Rocq's `H1`–`H4` (`lsum_rect_filter`) and `M1`–`M4`
  (`arg_principle_rect_filter`) are dropped: the statements are stronger.

  Beyond Rocq. `arg_principle_rect_filter_logDeriv`: over mathlib's `Convex ℝ`, `IsOpen`,
  `DifferentiableOn`, `Continuous`, `∮ logDeriv (prodfac l · G) = #(filter insideb l) · 2πi`.
  `arg_principle_rect_of_filter`: the filtered theorem recovers
  `CArgPrincipleRect.arg_principle_rect` (inside implies off the lines, and then the filter
  keeps everything). `filter_two_poles`: non-vacuity where the unfiltered theorem does not
  apply — `prodfac [0, 5]` round `[-1, 1]²` gives `1 · 2πi`, the pole `5` being outside.

  Findings. All true as stated, none vacuous (`filter_two_poles`). `x0 < x1`, `y0 < y1` are
  genuinely needed (for a reversed box the loop is clockwise and `insideb` is always false,
  while an interior pole still winds `∓2πi`); `offlines_edge_ne` does not use them. As the
  header says, `OffLines` is stronger than "off the contour".

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CArgPrincipleRect
import TDLean.Spectral.CRectWindingExt

namespace TDLean.Spectral.CArgPrincipleFilter

open Complex Set
open TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.CPrimConv
open TDLean.Spectral.CLogDerivList (lsum)
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.RectWindingGen (vseg_ne0 hseg_ne0 vseg_wit hseg_wit rect_winding_interior)
open TDLean.Spectral.CArgPrincipleRect (Inside rectLoop pathint_lsum_nil pathint_lsum_cons
  lsum_seg_wit edge_reduce)

/-! ## Part A: the decidable membership test, and the line condition -/

/-- ORACLE: spectral-theory/CArgPrincipleFilter.v : insideb.
The Boolean test `x0 < Re w < x1 ∧ y0 < Im w < y1`. -/
noncomputable def insideb (x0 x1 y0 y1 : ℝ) (w : ℂ) : Bool :=
  (decide (x0 < w.re) && decide (w.re < x1)) && (decide (y0 < w.im) && decide (w.im < y1))

/-- `insideb` decides `Inside`. -/
theorem insideb_iff (x0 x1 y0 y1 : ℝ) (w : ℂ) :
    insideb x0 x1 y0 y1 w = true ↔ Inside x0 x1 y0 y1 w := by
  simp [insideb, Inside, and_assoc]

/-- ORACLE: spectral-theory/CArgPrincipleFilter.v : insideb_true. -/
theorem insideb_true (x0 x1 y0 y1 : ℝ) (w : ℂ) (H : insideb x0 x1 y0 y1 w = true) :
    Inside x0 x1 y0 y1 w :=
  (insideb_iff x0 x1 y0 y1 w).1 H

/-- ORACLE: spectral-theory/CArgPrincipleFilter.v : insideb_false. -/
theorem insideb_false (x0 x1 y0 y1 : ℝ) (w : ℂ) (H : insideb x0 x1 y0 y1 w = false) :
    ¬ Inside x0 x1 y0 y1 w := fun h => by
  rw [← insideb_iff] at h; rw [h] at H; exact Bool.noConfusion H

/-- ORACLE: spectral-theory/CArgPrincipleFilter.v : OffLines.
`w` lies on none of the four lines `Re z = x0, x1`, `Im z = y0, y1`. -/
def OffLines (x0 x1 y0 y1 : ℝ) (w : ℂ) : Prop :=
  x1 - w.re ≠ 0 ∧ x0 - w.re ≠ 0 ∧ y0 - w.im ≠ 0 ∧ y1 - w.im ≠ 0

/-- An interior point is off the lines. -/
theorem offLines_of_inside {x0 x1 y0 y1 : ℝ} {w : ℂ} (h : Inside x0 x1 y0 y1 w) :
    OffLines x0 x1 y0 y1 w := by
  obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> linarith

/-- ORACLE: spectral-theory/CArgPrincipleFilter.v : offlines_edge_ne.
Off the lines, the point misses every edge `A → B → D → E → A`. -/
theorem offlines_edge_ne (x0 x1 y0 y1 : ℝ) (w : ℂ) (Hw : OffLines x0 x1 y0 y1 w) (u : ℝ) :
    seg ⟨x1, y0⟩ ⟨x1, y1⟩ u - w ≠ 0 ∧ seg ⟨x1, y1⟩ ⟨x0, y1⟩ u - w ≠ 0 ∧
      seg ⟨x0, y1⟩ ⟨x0, y0⟩ u - w ≠ 0 ∧ seg ⟨x0, y0⟩ ⟨x1, y0⟩ u - w ≠ 0 := by
  obtain ⟨HA, HB, HP, HQ⟩ := Hw
  exact ⟨vseg_ne0 w _ _ _ u HA, hseg_ne0 w _ _ _ u HQ, vseg_ne0 w _ _ _ u HB,
    hseg_ne0 w _ _ _ u HP⟩

/-! ## Part B: the pole-sum loop, counting only the poles inside -/

/-- One pole: `∮ dz/(z − w)` is `2πi` if `insideb`, else `0` (off the lines, genuine box). -/
theorem rect_winding_filter (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1) (w : ℂ)
    (Hw : OffLines x0 x1 y0 y1 w) :
    rectLoop x0 x1 y0 y1 (fun z => (z - w)⁻¹) =
      if insideb x0 x1 y0 y1 w then ⟨0, 2 * Real.pi⟩ else 0 := by
  obtain ⟨HA, HB, HP, HQ⟩ := Hw
  cases Ew : insideb x0 x1 y0 y1 w
  · exact CRectWindingExt.rect_winding_off_box w x0 x1 y0 y1 Hbx Hby HA HB HP HQ
      (insideb_false x0 x1 y0 y1 w Ew)
  · obtain ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ := insideb_true x0 x1 y0 y1 w Ew
    exact rect_winding_interior w x0 x1 y0 y1 h0 h1 h2 h3

/-- ORACLE: spectral-theory/CArgPrincipleFilter.v : lsum_rect_filter.
For `l` off the four lines, `∮ lsum l = #(filter insideb l) · 2πi` (Rocq's witnesses
`H1`–`H4` dropped). -/
theorem lsum_rect_filter (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1) (l : List ℂ)
    (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w) :
    rectLoop x0 x1 y0 y1 (lsum l) =
      (((l.filter (insideb x0 x1 y0 y1)).length : ℝ) : ℂ) * ⟨0, 2 * Real.pi⟩ := by
  induction l with
  | nil => simp [rectLoop, pathint_lsum_nil]
  | cons w l ih =>
    have Htl : ∀ v ∈ l, OffLines x0 x1 y0 y1 v := fun v hv => Hoff v (List.mem_cons_of_mem _ hv)
    have Hw := Hoff w List.mem_cons_self
    obtain ⟨HA, HB, HP, HQ⟩ := Hw
    have key : rectLoop x0 x1 y0 y1 (lsum (w :: l)) =
        rectLoop x0 x1 y0 y1 (fun z => (z - w)⁻¹) + rectLoop x0 x1 y0 y1 (lsum l) := by
      simp only [rectLoop]
      rw [pathint_lsum_cons _ _ w l 0 1 (vseg_wit w x1 y0 y1 HA)
          (lsum_seg_wit l _ _ fun v u hv => (offlines_edge_ne _ _ _ _ v (Htl v hv) u).1)
          zero_le_one,
        pathint_lsum_cons _ _ w l 0 1 (hseg_wit w x1 x0 y1 HQ)
          (lsum_seg_wit l _ _ fun v u hv => (offlines_edge_ne _ _ _ _ v (Htl v hv) u).2.1)
          zero_le_one,
        pathint_lsum_cons _ _ w l 0 1 (vseg_wit w x0 y1 y0 HB)
          (lsum_seg_wit l _ _ fun v u hv => (offlines_edge_ne _ _ _ _ v (Htl v hv) u).2.2.1)
          zero_le_one,
        pathint_lsum_cons _ _ w l 0 1 (hseg_wit w x0 x1 y0 HP)
          (lsum_seg_wit l _ _ fun v u hv => (offlines_edge_ne _ _ _ _ v (Htl v hv) u).2.2.2)
          zero_le_one]
      ring
    rw [key, ih Htl, rect_winding_filter x0 x1 y0 y1 Hbx Hby w ⟨HA, HB, HP, HQ⟩,
      List.filter_cons]
    cases insideb x0 x1 y0 y1 w
    · simp
    · simp only [if_true, List.length_cons]; push_cast; ring

/-! ## Part C: the argument principle, filtered -/

/-- ORACLE: spectral-theory/CArgPrincipleFilter.v : arg_principle_rect_filter.
For `F = prodfac l · G`, `G` holomorphic and zero-free on a convex open `U` containing the
corners, `h = G'/G` on `U` (globally `CcontC`, holomorphic on `U`) and `l` off the four lines
of the box `x0 < x1`, `y0 < y1`: `∮ F'/F = #(filter insideb l) · 2πi` (witnesses `M1`–`M4`
dropped). -/
theorem arg_principle_rect_filter (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1)
    (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ) (Hcont : CcontC h) (HU : Convex U)
    (HO : Open U) (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HFd : ∀ z, U z → HasDerivAt F (Fd z) z)
    (HGd : ∀ z, U z → HasDerivAt G (Gd z) z) (HGne : ∀ z, U z → G z ≠ 0)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w) :
    rectLoop x0 x1 y0 y1 (fun z => Fd z * (F z)⁻¹) =
      (((l.filter (insideb x0 x1 y0 y1)).length : ℝ) : ℂ) * ⟨0, 2 * Real.pi⟩ := by
  have Hls := lsum_rect_filter x0 x1 y0 y1 Hbx Hby l Hoff
  have Hcof := CLoopCofactor.rect_loop_axis U HU HO h Hcont Hhol x0 x1 y0 y1 HUA HUB HUD HUE
  simp only [rectLoop] at Hls ⊢
  rw [edge_reduce U F G Fd Gd h l Hcont _ _ HU HUA HUB Hfac HFd HGd HGne Hhag
      fun w u hw => (offlines_edge_ne _ _ _ _ w (Hoff w hw) u).1,
    edge_reduce U F G Fd Gd h l Hcont _ _ HU HUB HUD Hfac HFd HGd HGne Hhag
      fun w u hw => (offlines_edge_ne _ _ _ _ w (Hoff w hw) u).2.1,
    edge_reduce U F G Fd Gd h l Hcont _ _ HU HUD HUE Hfac HFd HGd HGne Hhag
      fun w u hw => (offlines_edge_ne _ _ _ _ w (Hoff w hw) u).2.2.1,
    edge_reduce U F G Fd Gd h l Hcont _ _ HU HUE HUA Hfac HFd HGd HGne Hhag
      fun w u hw => (offlines_edge_ne _ _ _ _ w (Hoff w hw) u).2.2.2]
  linear_combination Hls + Hcof

/-! ## Beyond Rocq -/

/-- The filtered theorem recovers `CArgPrincipleRect.arg_principle_rect`: when every point of
`l` is inside, it is off the lines and the filter keeps all of `l`. -/
theorem arg_principle_rect_of_filter (x0 x1 y0 y1 : ℝ) (Hbx : x0 < x1) (Hby : y0 < y1)
    (U : ℂ → Prop) (F G Fd Gd h : ℂ → ℂ) (l : List ℂ) (Hcont : CcontC h) (HU : Convex U)
    (HO : Open U) (HUA : U ⟨x1, y0⟩) (HUB : U ⟨x1, y1⟩) (HUD : U ⟨x0, y1⟩) (HUE : U ⟨x0, y0⟩)
    (Hfac : ∀ u, F u = prodfac l u * G u) (HFd : ∀ z, U z → HasDerivAt F (Fd z) z)
    (HGd : ∀ z, U z → HasDerivAt G (Gd z) z) (HGne : ∀ z, U z → G z ≠ 0)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) (Hhag : ∀ z, U z → h z = Gd z * (G z)⁻¹)
    (Hin : ∀ w ∈ l, Inside x0 x1 y0 y1 w) :
    rectLoop x0 x1 y0 y1 (fun z => Fd z * (F z)⁻¹) =
      ((l.length : ℝ) : ℂ) * ⟨0, 2 * Real.pi⟩ := by
  rw [arg_principle_rect_filter x0 x1 y0 y1 Hbx Hby U F G Fd Gd h l Hcont HU HO HUA HUB HUD
    HUE Hfac HFd HGd HGne Hhol Hhag fun w hw => offLines_of_inside (Hin w hw),
    List.filter_eq_self.2 fun w hw => (insideb_iff _ _ _ _ _).2 (Hin w hw)]

/-- The filtered argument principle over mathlib's notions: `G` holomorphic and zero-free on a
convex open `U ∋` corners, `h` continuous and equal to `logDeriv G` on `U`, `l` off the lines;
then `∮ logDeriv (prodfac l · G) = #(filter insideb l) · 2πi`. -/
theorem arg_principle_rect_filter_logDeriv {x0 x1 y0 y1 : ℝ} (Hbx : x0 < x1) (Hby : y0 < y1)
    {U : Set ℂ} (HU : _root_.Convex ℝ U) (HO : IsOpen U) {G h : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) (hne : ∀ z ∈ U, G z ≠ 0) (hc : Continuous h)
    (hh : EqOn h (logDeriv G) U) {l : List ℂ}
    (HUA : (⟨x1, y0⟩ : ℂ) ∈ U) (HUB : (⟨x1, y1⟩ : ℂ) ∈ U) (HUD : (⟨x0, y1⟩ : ℂ) ∈ U)
    (HUE : (⟨x0, y0⟩ : ℂ) ∈ U) (Hoff : ∀ w ∈ l, OffLines x0 x1 y0 y1 w) :
    rectLoop x0 x1 y0 y1 (logDeriv fun u => prodfac l u * G u) =
      ((l.filter (insideb x0 x1 y0 y1)).length : ℂ) * (2 * Real.pi * I) := by
  set F : ℂ → ℂ := fun u => prodfac l u * G u with hF
  have hGa : ∀ z ∈ U, DifferentiableAt ℂ G z := fun z hz => hG.differentiableAt
    (HO.mem_nhds hz)
  have hld : DifferentiableOn ℂ (logDeriv G) U :=
    CLoopCofactor.logDeriv_differentiableOn HO hG hne
  have e : logDeriv F = fun z => deriv F z * (F z)⁻¹ := by
    funext z; rw [logDeriv_apply, div_eq_mul_inv]
  have key := arg_principle_rect_filter x0 x1 y0 y1 Hbx Hby (· ∈ U) F G (deriv F) (deriv G) h l
    (CcontC_of_continuous hc) ((Convex_iff U).2 HU) ((Open_iff U).2 HO) HUA HUB HUD HUE
    (fun _ => rfl)
    (fun z hz => (((CArgPrincipleRect.differentiable_prodfac l) z).mul (hGa z hz)).hasDerivAt)
    (fun z hz => (hGa z hz).hasDerivAt)
    hne
    (fun z hz => ⟨_, (((hld z hz).differentiableAt (HO.mem_nhds hz)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (HO.mem_nhds hz) hh)).hasDerivAt⟩)
    (fun z hz => by rw [hh hz, logDeriv_apply, div_eq_mul_inv])
    Hoff
  rw [e, key]
  apply Complex.ext <;> simp

/-- Non-vacuity where the unfiltered theorem does not apply: `F z = z (z − 5)` round
`[-1, 1]²` counts only the zero `0`, so `∮ F'/F = 2πi`. -/
theorem filter_two_poles :
    rectLoop (-1) 1 (-1) 1 (logDeriv fun u => prodfac [0, 5] u * 1) = 2 * Real.pi * I := by
  have h := arg_principle_rect_filter_logDeriv (x0 := -1) (x1 := 1) (y0 := -1) (y1 := 1)
    (U := univ) (G := fun _ => 1) (h := fun _ => 0) (l := [0, 5]) (by norm_num) (by norm_num)
    convex_univ isOpen_univ (differentiableOn_const 1) (fun _ _ => one_ne_zero)
    continuous_const (fun z _ => by simp [logDeriv_apply]) trivial trivial trivial trivial
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> norm_num [OffLines])
  rw [h]
  have : (([0, 5] : List ℂ).filter (insideb (-1) 1 (-1) 1)).length = 1 := by
    norm_num [insideb]
  rw [this]; simp

end TDLean.Spectral.CArgPrincipleFilter
