/-
  TDLean.Spectral.CPrimConv

  ORACLE: spectral-theory/CPrimConv.v

  WHAT IS PROVED. For `F` holomorphic on an open convex `U` (and `CcontC F`), the segment
  integral from a base point `z0 ∈ U`, `PrimC z = ∫_{[z0, z]} F`, is a primitive of `F` on `U`
  (`PrimC_deriv`), so the integral of `F` over every closed `C¹` path in `U` vanishes
  (`pathint_loop_conv`). The input is Goursat for every triangle with vertices in `U`
  (`tri_int_conv_all`), including the collinear ones, which Rocq handles by splitting through
  an off-line apex `w = v0 + λ i (v2 − v0) ∈ U` (`tri_split_vertex`, the signed-area algebra
  `dotp`, `lagrange`, `dotp_ne0`, `sarea_w01`, `sarea_w20`, `sarea_w12`). Helpers: a convex set
  contains the closed triangle on three of its points (`convex_hull_subset`), coincident-vertex
  triangles integrate to `0` (`seg_int_self`, `tri_int_deg01/12/20`). All 21 Rocq results and
  the definitions `Convex`, `Open`, `dotp`, `PrimC` are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `Cmod` the norm, `Cnorm2` `Complex.normSq`,
  `is_Cderiv F z d` is `HasDerivAt F d z`, `tri_int h Hcont` is `CTriangle.tri_int h` (no
  witness), `seg_int`, `pathint` are `CSegInt.seg_int`, `CPathIntegral.pathint`; `cross`,
  `sarea`, `InTri` are `CGoursatConv`'s. The section variables become explicit arguments.

  MATHLIB IDENTIFICATIONS. Rocq's `Convex U` is mathlib's `Convex ℝ U` (`Convex_iff`), `Open U`
  is `IsOpen U` (`Open_iff`). `convex_hull_subset` is `convexHull_min` through
  `CGoursatConv.InTri_iff_mem_convexHull`. `PrimC` witnesses `Complex.IsExactOn F U`
  (`isExactOn_PrimC`; mathlib has this only for balls, `DifferentiableOn.isExactOn_ball`), and
  `PrimC F z0 z = TDLean.Newman.chordIntegral F z0 z` (`PrimC_eq_chordIntegral`). The
  star-shaped analogue used by the Newman argument is `TDLean.Newman.hasDerivAt_radialPrimitive`
  (`TDLean.Newman.StarPrimitive`, which cites this file as its oracle).

  PROOF. `tri_int_conv_all` is `CGoursatConv.tri_int_conv'`, which already covers degenerate
  triangles, so the collinear split is not needed; Rocq's split lemmas are still proved.
  `PrimC_deriv` is Rocq's `ε`-`δ` estimate in little-o form: `PrimC (z+k) − PrimC z − k F z`
  is the segment integral of `F − F z` (`PrimC_diff`), bounded by the sharp ML inequality.

  FINDINGS. All true as stated, none vacuous. `tri_int_conv_all` does not need `Open U`
  (`tri_int_conv_all'`); `seg_int_self`, `tri_int_deg*`, `tri_split_vertex` need no continuity.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CGoursatConv
import TDLean.Spectral.CPrimitive

namespace TDLean.Spectral.CPrimConv

open Complex Set Filter Topology Asymptotics TDLean.Spectral.CIntegral2
  TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt TDLean.Spectral.CTriangle
  TDLean.Spectral.CGoursatConv

/-! ## Convex and open sets -/

/-- ORACLE: spectral-theory/CPrimConv.v : Convex. Rocq's convexity (closed under `seg`). -/
def Convex (U : ℂ → Prop) : Prop :=
  ∀ a b, U a → U b → ∀ s : ℝ, 0 ≤ s ∧ s ≤ 1 → U (seg a b s)

/-- Bridge: Rocq's `Convex` is mathlib's `Convex ℝ`. -/
theorem Convex_iff (U : Set ℂ) : Convex (· ∈ U) ↔ _root_.Convex ℝ U := by
  rw [convex_iff_segment_subset]
  constructor
  · rintro h a ha b hb z ⟨p, q, hp, hq, hpq, rfl⟩
    have := h a b ha hb q ⟨hq, by linarith⟩
    convert this using 1
    rw [show p = 1 - q by linarith]
    simp only [seg, Complex.real_smul]; push_cast; ring
  · intro h a b ha hb s hs
    apply h ha hb
    exact ⟨1 - s, s, by linarith [hs.2], hs.1, by ring,
      by simp only [seg, Complex.real_smul]; push_cast; ring⟩

/-- ORACLE: spectral-theory/CPrimConv.v : Open. Rocq's openness. -/
def Open (U : ℂ → Prop) : Prop :=
  ∀ z, U z → ∃ r, 0 < r ∧ ∀ w, ‖w - z‖ < r → U w

/-- Bridge: Rocq's `Open` is mathlib's `IsOpen`. -/
theorem Open_iff (U : Set ℂ) : Open (· ∈ U) ↔ IsOpen U := by
  rw [Metric.isOpen_iff]
  refine forall₂_congr fun z _ => exists_congr fun r => and_congr_right fun _ => ?_
  exact ⟨fun h w hw => h w (by rwa [Metric.mem_ball, dist_eq_norm] at hw),
    fun h w hw => h (by rwa [Metric.mem_ball, dist_eq_norm])⟩

/-- ORACLE: spectral-theory/CPrimConv.v : convex_hull_subset. -/
theorem convex_hull_subset (U : ℂ → Prop) (HU : Convex U) (v0 v1 v2 : ℂ) (h0 : U v0)
    (h1 : U v1) (h2 : U v2) (z : ℂ) (hz : InTri v0 v1 v2 z) : U z := by
  have hc : _root_.Convex ℝ {w | U w} := (Convex_iff {w | U w}).1 HU
  have hsub : ({v0, v1, v2} : Set ℂ) ⊆ {w | U w} := by
    intro w hw; rcases hw with rfl | rfl | rfl <;> assumption
  exact convexHull_min hsub hc ((InTri_iff_mem_convexHull _ _ _ _).1 hz)

/-! ## Degenerate triangles and splitting -/

/-- ORACLE: spectral-theory/CPrimConv.v : seg_int_self. (No continuity hypothesis.) -/
theorem seg_int_self (f : ℂ → ℂ) (a : ℂ) : seg_int f a a = 0 := by
  have : (fun u => f (seg a a u) * seg' a a u) = fun _ => (0 : ℂ) := by
    funext u; simp [seg']
  rw [seg_int, pathint, this, Cintf_eq ((Ccont_iff _).2 continuous_const)]; simp

theorem edge_self (f : ℂ → ℂ) (a : ℂ) : edge f a a = 0 := by simp [edge]

theorem edge_reverse (f : ℂ → ℂ) (a b : ℂ) : edge f b a = -edge f a b := seg_reverse f a b

/-- ORACLE: spectral-theory/CPrimConv.v : tri_int_deg01. (No continuity hypothesis.) -/
theorem tri_int_deg01 (f : ℂ → ℂ) (a c : ℂ) : tri_int f a a c = 0 := by
  rw [tri_int, edge_self, edge_reverse f a c]; ring

/-- ORACLE: spectral-theory/CPrimConv.v : tri_int_deg12. (No continuity hypothesis.) -/
theorem tri_int_deg12 (f : ℂ → ℂ) (a b : ℂ) : tri_int f a b b = 0 := by
  rw [tri_int, edge_self, edge_reverse f a b]; ring

/-- ORACLE: spectral-theory/CPrimConv.v : tri_int_deg20. (No continuity hypothesis.) -/
theorem tri_int_deg20 (f : ℂ → ℂ) (a b : ℂ) : tri_int f a b a = 0 := by
  rw [tri_int, edge_self, edge_reverse f b a]; ring

/-- ORACLE: spectral-theory/CPrimConv.v : tri_split_vertex. (No continuity hypothesis.) -/
theorem tri_split_vertex (f : ℂ → ℂ) (w a b c : ℂ) :
    tri_int f a b c = tri_int f w a b + (tri_int f w b c + tri_int f w c a) := by
  simp only [tri_int]
  rw [edge_reverse f a w, edge_reverse f b w, edge_reverse f c w]; ring

/-! ## Signed-area algebra -/

/-- ORACLE: spectral-theory/CPrimConv.v : dotp. The real inner product `Re(conj a · b)`. -/
def dotp (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

/-- Bridge: `dotp a b = Re (conj a * b)`. -/
theorem dotp_eq_re_conj_mul (a b : ℂ) : dotp a b = (starRingEnd ℂ a * b).re := by
  simp [dotp]

/-- ORACLE: spectral-theory/CPrimConv.v : lagrange. -/
theorem lagrange (a b : ℂ) : cross a b ^ 2 + dotp a b ^ 2 = normSq a * normSq b := by
  simp only [cross, dotp, normSq_apply]; ring

/-- ORACLE: spectral-theory/CPrimConv.v : Cnorm2_pos. -/
theorem Cnorm2_pos (a : ℂ) (ha : a ≠ 0) : 0 < normSq a := normSq_pos.2 ha

/-- ORACLE: spectral-theory/CPrimConv.v : Cmod_pos_ne0. -/
theorem Cmod_pos_ne0 (c : ℂ) (hc : c ≠ 0) : 0 < ‖c‖ := norm_pos_iff.2 hc

/-- ORACLE: spectral-theory/CPrimConv.v : dotp_ne0. -/
theorem dotp_ne0 (a b : ℂ) (hc : cross a b = 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    dotp a b ≠ 0 := by
  intro hd
  have := lagrange a b
  rw [hc, hd] at this
  have := mul_pos (Cnorm2_pos a ha) (Cnorm2_pos b hb)
  nlinarith

/-- ORACLE: spectral-theory/CPrimConv.v : Cmod_Ci. -/
theorem Cmod_Ci : ‖I‖ = 1 := norm_I

/-- ORACLE: spectral-theory/CPrimConv.v : Cminus_eq0. -/
theorem Cminus_eq0 (a b : ℂ) (h : a - b = 0) : a = b := sub_eq_zero.1 h

/-- ORACLE: spectral-theory/CPrimConv.v : Cminus_ne0. -/
theorem Cminus_ne0 (a b : ℂ) (h : a ≠ b) : a - b ≠ 0 := sub_ne_zero.2 h

/-- ORACLE: spectral-theory/CPrimConv.v : sarea_w01. Here `w = v0 + λ i (v2 − v0)`. -/
theorem sarea_w01 (v0 v1 v2 : ℂ) (lam : ℝ) :
    sarea (v0 + (lam : ℂ) * (I * (v2 - v0))) v0 v1 = lam * dotp (v2 - v0) (v1 - v0) := by
  simp only [sarea, cross, dotp, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im]; ring

/-- ORACLE: spectral-theory/CPrimConv.v : sarea_w20. -/
theorem sarea_w20 (v0 v2 : ℂ) (lam : ℝ) :
    sarea (v0 + (lam : ℂ) * (I * (v2 - v0))) v2 v0 = -(lam * normSq (v2 - v0)) := by
  simp only [sarea, cross, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im]; ring

/-- ORACLE: spectral-theory/CPrimConv.v : sarea_w12. -/
theorem sarea_w12 (v0 v1 v2 : ℂ) (lam : ℝ) (h : sarea v0 v1 v2 = 0) :
    sarea (v0 + (lam : ℂ) * (I * (v2 - v0))) v1 v2 = lam * dotp (v2 - v1) (v2 - v0) := by
  simp only [sarea, cross, dotp, add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re,
    ofReal_im, I_re, I_im] at h ⊢
  linear_combination h

/-! ## Goursat for every triangle in a convex region -/

/-- `tri_int_conv_all` without `Open U`. -/
theorem tri_int_conv_all' (U : ℂ → Prop) (HU : Convex U) (h : ℂ → ℂ) (Hcont : CcontC h)
    (v0 v1 v2 : ℂ) (h0 : U v0) (h1 : U v1) (h2 : U v2)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) : tri_int h v0 v1 v2 = 0 :=
  tri_int_conv' h Hcont v0 v1 v2 fun z hz =>
    Hhol z (convex_hull_subset U HU v0 v1 v2 h0 h1 h2 z hz)

/-- ORACLE: spectral-theory/CPrimConv.v : tri_int_conv_all.
Goursat for every triangle (collinear included) with vertices in a convex region on which `h`
is holomorphic. `Open U` is not needed (`tri_int_conv_all'`). -/
theorem tri_int_conv_all (U : ℂ → Prop) (HU : Convex U) (_HO : Open U) (h : ℂ → ℂ)
    (Hcont : CcontC h) (v0 v1 v2 : ℂ) (h0 : U v0) (h1 : U v1) (h2 : U v2)
    (Hhol : ∀ z, U z → ∃ d, HasDerivAt h d z) : tri_int h v0 v1 v2 = 0 :=
  tri_int_conv_all' U HU h Hcont v0 v1 v2 h0 h1 h2 Hhol

/-! ## The convex-region primitive -/

section ConvexPrim

variable (U : ℂ → Prop) (F : ℂ → ℂ) (z0 : ℂ)

/-- ORACLE: spectral-theory/CPrimConv.v : PrimC. `PrimC z = ∫_{[z0, z]} F`. -/
noncomputable def PrimC (z : ℂ) : ℂ := seg_int F z0 z

/-- `PrimC F z0 z` is `TDLean.Newman.chordIntegral F z0 z`. -/
theorem PrimC_eq_chordIntegral (HF : CcontC F) (z : ℂ) :
    PrimC F z0 z = TDLean.Newman.chordIntegral F z0 z :=
  seg_int_eq_chordIntegral (continuous_seg_of_CcontC HF z0 z)

variable {U F z0}

/-- ORACLE: spectral-theory/CPrimConv.v : Fcont_pt_conv. -/
theorem Fcont_pt_conv (HFhol : ∀ z, U z → ∃ d, HasDerivAt F d z) (z : ℂ) (hz : U z)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ w, ‖w - z‖ < del → ‖F w - F z‖ < eps := by
  obtain ⟨d, hd⟩ := HFhol z hz
  obtain ⟨del, hdel, h⟩ := Metric.continuousAt_iff.1 hd.continuousAt eps heps
  exact ⟨del, hdel, fun w hw => by
    simpa [dist_eq_norm] using h (by simpa [dist_eq_norm] using hw)⟩

/-- ORACLE: spectral-theory/CPrimConv.v : PrimC_diff. -/
theorem PrimC_diff (HU : Convex U) (HO : Open U) (HF : CcontC F)
    (HFhol : ∀ z, U z → ∃ d, HasDerivAt F d z) (HUz0 : U z0) (z k : ℂ) (hz : U z)
    (hzk : U (z + k)) : seg_int F z (z + k) = PrimC F z0 (z + k) - PrimC F z0 z := by
  have HG := tri_int_conv_all U HU HO F HF z0 z (z + k) HUz0 hz hzk HFhol
  rw [tri_int_eq_seg_int _ _ _ _ (continuous_seg_of_CcontC HF _ _)
    (continuous_seg_of_CcontC HF _ _) (continuous_seg_of_CcontC HF _ _)] at HG
  have hrev : seg_int F (z + k) z0 = -seg_int F z0 (z + k) := by
    rw [seg_int_eq (continuous_seg_of_CcontC HF _ _), seg_int_eq (continuous_seg_of_CcontC HF _ _)]
    exact seg_reverse F z0 (z + k)
  rw [hrev] at HG
  simp only [PrimC]
  linear_combination HG

/-- ORACLE: spectral-theory/CPrimConv.v : PrimC_deriv.
On an open convex region, `PrimC` is a primitive of `F`. -/
theorem PrimC_deriv (HU : Convex U) (HO : Open U) (HF : CcontC F)
    (HFhol : ∀ z, U z → ∃ d, HasDerivAt F d z) (HUz0 : U z0) (z : ℂ) (hz : U z) :
    HasDerivAt (PrimC F z0) (F z) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  obtain ⟨del, hdel, hcont⟩ := Fcont_pt_conv HFhol z hz c hc
  obtain ⟨r, hr, hball⟩ := HO z hz
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hdel hr)] with k hk
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hk
  have hzk : U (z + k) := hball _ (by simpa using hk.2)
  rw [← PrimC_diff HU HO HF HFhol HUz0 z k hz hzk,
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
  refine (CGoursatML.seg_int_ML_sharp _ z (z + k) c fun s hs0 hs1 => ?_).trans
    (by simp)
  refine (hcont _ ?_).le
  have : seg z (z + k) s - z = (s : ℂ) * k := by simp [seg]
  rw [this, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  calc s * ‖k‖ ≤ 1 * ‖k‖ := by gcongr
    _ < del := by simpa using hk.1

/-- `PrimC` witnesses mathlib's `Complex.IsExactOn F U` on an open convex set. -/
theorem isExactOn_PrimC {V : Set ℂ} (hV : _root_.Convex ℝ V) (hO : IsOpen V) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G V) (hcont : Continuous G) {w0 : ℂ} (hw0 : w0 ∈ V) :
    Complex.IsExactOn G V :=
  ⟨PrimC G w0, fun z' hz' => PrimC_deriv (U := (· ∈ V)) ((Convex_iff V).2 hV)
    ((Open_iff V).2 hO) (CcontC_of_continuous hcont)
    (fun _ hz => ⟨_, (hG.differentiableAt (hO.mem_nhds hz)).hasDerivAt⟩) hw0 z' hz'⟩

/-- ORACLE: spectral-theory/CPrimConv.v : pathint_loop_conv.
The integral of `F` over a closed `C¹` path lying in the open convex region vanishes. -/
theorem pathint_loop_conv (HU : Convex U) (HO : Open U) (HF : CcontC F)
    (HFhol : ∀ z, U z → ∃ d, HasDerivAt F d z) (HUz0 : U z0)
    (gam gam' : ℝ → ℂ) (Hf : Ccont fun u => F (gam u) * gam' u) (a b : ℝ) (hab : a ≤ b)
    (hloop : gam a = gam b) (HUgam : ∀ s, a ≤ s ∧ s ≤ b → U (gam s))
    (HgR : ∀ s, a ≤ s ∧ s ≤ b → HasDerivAt (fun r => (gam r).re) (gam' s).re s)
    (HgI : ∀ s, a ≤ s ∧ s ≤ b → HasDerivAt (fun r => (gam r).im) (gam' s).im s) :
    pathint gam gam' F a b = 0 := by
  rw [pathint_eq Hf]
  exact CPathFTC.pathint_primitive_loop (PrimC F z0) F gam gam' ((Ccont_iff _).1 Hf) a b hab
    hloop (fun s h1 h2 => PrimC_deriv HU HO HF HFhol HUz0 _ (HUgam s ⟨h1, h2⟩))
    (fun s h1 h2 => HgR s ⟨h1, h2⟩) fun s h1 h2 => HgI s ⟨h1, h2⟩

end ConvexPrim

/-- Non-vacuity: the open unit disc is `Convex` and `Open` in Rocq's sense. -/
theorem ball_Convex_Open :
    Convex (· ∈ Metric.ball (0 : ℂ) 1) ∧ Open (· ∈ Metric.ball (0 : ℂ) 1) :=
  ⟨(Convex_iff _).2 (convex_ball 0 1), (Open_iff _).2 Metric.isOpen_ball⟩

end TDLean.Spectral.CPrimConv
