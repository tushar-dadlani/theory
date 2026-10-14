/-
  TDLean.Spectral.CGoursat

  ORACLE: spectral-theory/CGoursat.v

  WHAT IS PROVED. Goursat's theorem for entire functions: if `h` has a complex derivative at
  every point (and `CcontC h`), the boundary integral of `h` over every triangle vanishes
  (`goursat`, `TI_zero`). Rocq's proof is the bisection argument, and its steps are all
  ported: the four medial sub-triangles `sub0 … sub3` with `TI = Σ TI(subᵢ)` (`TI_bisect`);
  the sub-triangle `nextT` of largest `|TI|` (`nextT_ge`, `TI_next`: `|TI t| ≤ 4|TI(nextT t)|`);
  halving of the diameter (`diam_next`) and of the corner move (`v0_next`); the nested
  sequence `seqT` with `diam ≤ D₀ 2⁻ⁿ` (`diamn`), `|TI t₀| 4⁻ⁿ ≤ |TI(seqT n)|` (`tin`) and
  geometric corner increments (`v0_incr`); helpers `seg_convex_bound`, `CcontC_opp`,
  `seg_int_ext`, `tri_int_ext`, `perim_le_3diam`, `le_all_eps`, `diam3_nonneg`, `V0_sub*`,
  `seqT_S`. All 22 Rocq results are ported (and the definitions `Tri`, `V0 V1 V2`, `TI`,
  `diam3`, `sub0 … sub3`, `nextT`, `seqT`).

  TRANSCRIPTION. `tri_int h Hcont v0 v1 v2` is `CTriangle.tri_int h v0 v1 v2` (mathlib
  interval integrals; bridge `CTriangle.tri_int_eq_seg_int`), so the witness `Hcont` is not an
  argument of `TI`; `is_Cderiv h z d` is `HasDerivAt h d z`
  (`Holomorphic.is_Cderiv_iff_hasDerivAt`); `Rle_dec` is the classical `if`; `Nat.iter n nextT`
  is the recursion `seqT` (`seqT_eq_iterate`: `nextT^[n]`); `diam`, `perim`, `mid` are
  `CGoursatML.diam/perim`, `CSegInt.mid`.

  PROOF OF THE THEOREM. `TI_zero` is proved here by the repository's Goursat for entire
  functions, `CGoursatFTC.tri_int_eq_zero_of_differentiable` (the radial primitive
  `TDLean.Newman.radialPrimitive` and the segment FTC), rather than by re-running the
  bisection limit; the bisection lemmas are each proved as stated.

  MATHLIB / REPOSITORY IDENTIFICATIONS.
  * `Hhol` is `Differentiable ℂ h` (`hhol_iff_differentiable`).
  * The region version (Rocq's `CGoursatConv.v`, the repository's `TDLean.Newman.StarPrimitive`):
    on an open region star-shaped about `0`, `tri_int h = 0` for every triangle whose edges lie
    in the region (`goursat_starAboutZero`).
  * mathlib's Cauchy–Goursat for rectangles: `goursat_rect` is
    `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` for entire `h`.

  FINDINGS. True as stated, not vacuous. The hypothesis `CcontC h` is redundant (an entire
  function is continuous); `goursat_of_differentiable` drops it.
  Rocq "Closed under the global context"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CGoursatFTC
import TDLean.Spectral.CGoursatLin
import TDLean.Spectral.CGoursatML
import TDLean.Spectral.CGoursatAffine
import TDLean.Spectral.CGoursatGeom
import TDLean.Spectral.CGeomCauchy
import TDLean.Spectral.Holomorphic
import Mathlib.Analysis.Complex.CauchyIntegral

namespace TDLean.Spectral.CGoursat

open Complex TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt TDLean.Spectral.CTriangle
  TDLean.Spectral.CGoursatML TDLean.Spectral.CGoursatGeom

/-- ORACLE: spectral-theory/CGoursat.v : Tri. Triangle triples `((v0, v1), v2)`. -/
abbrev Tri := (ℂ × ℂ) × ℂ

/-- ORACLE: spectral-theory/CGoursat.v : V0. -/
def V0 (t : Tri) : ℂ := t.1.1
/-- ORACLE: spectral-theory/CGoursat.v : V1. -/
def V1 (t : Tri) : ℂ := t.1.2
/-- ORACLE: spectral-theory/CGoursat.v : V2. -/
def V2 (t : Tri) : ℂ := t.2

/-- ORACLE: spectral-theory/CGoursat.v : diam3. -/
noncomputable def diam3 (t : Tri) : ℝ := diam (V0 t) (V1 t) (V2 t)

/-- ORACLE: spectral-theory/CGoursat.v : sub0. -/
noncomputable def sub0 (t : Tri) : Tri := ((V0 t, mid (V0 t) (V1 t)), mid (V2 t) (V0 t))
/-- ORACLE: spectral-theory/CGoursat.v : sub1. -/
noncomputable def sub1 (t : Tri) : Tri := ((mid (V0 t) (V1 t), V1 t), mid (V1 t) (V2 t))
/-- ORACLE: spectral-theory/CGoursat.v : sub2. -/
noncomputable def sub2 (t : Tri) : Tri := ((mid (V2 t) (V0 t), mid (V1 t) (V2 t)), V2 t)
/-- ORACLE: spectral-theory/CGoursat.v : sub3. -/
noncomputable def sub3 (t : Tri) : Tri :=
  ((mid (V0 t) (V1 t), mid (V1 t) (V2 t)), mid (V2 t) (V0 t))

/-- ORACLE: spectral-theory/CGoursat.v : V0_sub0. -/
theorem V0_sub0 (t : Tri) : V0 (sub0 t) = V0 t := rfl
/-- ORACLE: spectral-theory/CGoursat.v : V0_sub1. -/
theorem V0_sub1 (t : Tri) : V0 (sub1 t) = mid (V0 t) (V1 t) := rfl
/-- ORACLE: spectral-theory/CGoursat.v : V0_sub2. -/
theorem V0_sub2 (t : Tri) : V0 (sub2 t) = mid (V2 t) (V0 t) := rfl
/-- ORACLE: spectral-theory/CGoursat.v : V0_sub3. -/
theorem V0_sub3 (t : Tri) : V0 (sub3 t) = mid (V0 t) (V1 t) := rfl

/-- ORACLE: spectral-theory/CGoursat.v : diam3_nonneg. -/
theorem diam3_nonneg (t : Tri) : 0 ≤ diam3 t :=
  (norm_nonneg _).trans (diam_e1 _ _ _)

/-- Every sub-triangle has at most half the diameter (the geometric half of `diam_next`). -/
theorem diam_sub (t : Tri) :
    diam3 (sub0 t) ≤ 2⁻¹ * diam3 t ∧ diam3 (sub1 t) ≤ 2⁻¹ * diam3 t ∧
      diam3 (sub2 t) ≤ 2⁻¹ * diam3 t ∧ diam3 (sub3 t) ≤ 2⁻¹ * diam3 t :=
  ⟨diam_sub0 _ _ _, diam_sub1 _ _ _, diam_sub2 _ _ _, diam_sub3 _ _ _⟩

/-- ORACLE: spectral-theory/CGoursat.v : perim_le_3diam. -/
theorem perim_le_3diam (a b c : ℂ) : perim a b c ≤ 3 * diam a b c := perim_le_three_diam a b c

/-- ORACLE: spectral-theory/CGoursat.v : le_all_eps. -/
theorem le_all_eps (x K : ℝ) (hx : 0 ≤ x) (hK : 0 ≤ K) (hall : ∀ e, 0 < e → x ≤ K * e) :
    x = 0 := by
  refine le_antisymm (le_of_not_gt fun hpos => ?_) hx
  have h := hall (x / (2 * (K + 1))) (by positivity)
  have : K * (x / (2 * (K + 1))) < x := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- ORACLE: spectral-theory/CGoursat.v : seg_convex_bound. -/
theorem seg_convex_bound (a b zc : ℂ) (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) :
    ‖seg a b s - zc‖ ≤ max ‖a - zc‖ ‖b - zc‖ := by
  have heq : seg a b s - zc = ((1 - s : ℝ) : ℂ) * (a - zc) + (s : ℂ) * (b - zc) := by
    simp only [seg]; push_cast; ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hs.1]
  have h1 := le_max_left ‖a - zc‖ ‖b - zc‖
  have h2 := le_max_right ‖a - zc‖ ‖b - zc‖
  nlinarith

/-- ORACLE: spectral-theory/CGoursat.v : CcontC_opp. -/
theorem CcontC_opp (f : ℂ → ℂ) (hf : CcontC f) : CcontC fun z => -f z := fun g hg => by
  have := (CIntegral2.Ccont_iff _).1 (hf g hg)
  exact (CIntegral2.Ccont_iff _).2 this.neg

/-- ORACLE: spectral-theory/CGoursat.v : seg_int_ext. -/
theorem seg_int_ext (f g : ℂ → ℂ) (a b : ℂ) (h : ∀ z, f z = g z) :
    seg_int f a b = seg_int g a b := by
  rw [funext h]

/-- ORACLE: spectral-theory/CGoursat.v : tri_int_ext. -/
theorem tri_int_ext (f g : ℂ → ℂ) (v0 v1 v2 : ℂ) (h : ∀ z, f z = g z) :
    tri_int f v0 v1 v2 = tri_int g v0 v1 v2 := by
  rw [funext h]

section Goursat

variable (h : ℂ → ℂ)

/-- ORACLE: spectral-theory/CGoursat.v : TI. -/
noncomputable def TI (t : Tri) : ℂ := tri_int h (V0 t) (V1 t) (V2 t)

/-- ORACLE: spectral-theory/CGoursat.v : nextT. The sub-triangle of largest `‖TI‖`. -/
noncomputable def nextT (t : Tri) : Tri :=
  let a0 := ‖TI h (sub0 t)‖
  let a1 := ‖TI h (sub1 t)‖
  let a2 := ‖TI h (sub2 t)‖
  let a3 := ‖TI h (sub3 t)‖
  if a1 ≤ a0 then
    if a2 ≤ a0 then (if a3 ≤ a0 then sub0 t else sub3 t)
    else (if a3 ≤ a2 then sub2 t else sub3 t)
  else
    if a2 ≤ a1 then (if a3 ≤ a1 then sub1 t else sub3 t)
    else (if a3 ≤ a2 then sub2 t else sub3 t)

/-- ORACLE: spectral-theory/CGoursat.v : seqT. The nested sequence of triangles. -/
noncomputable def seqT (t0 : Tri) : ℕ → Tri
  | 0 => t0
  | n + 1 => nextT h (seqT t0 n)

/-- ORACLE: spectral-theory/CGoursat.v : seqT_S. -/
theorem seqT_S (t0 : Tri) (n : ℕ) : seqT h t0 (n + 1) = nextT h (seqT h t0 n) := rfl

/-- `seqT` is Rocq's `Nat.iter n nextT`, i.e. `nextT^[n]`. -/
theorem seqT_eq_iterate (t0 : Tri) (n : ℕ) : seqT h t0 n = (nextT h)^[n] t0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seqT_S, ih, Function.iterate_succ_apply']

/-- ORACLE: spectral-theory/CGoursat.v : TI_bisect. -/
theorem TI_bisect (Hcont : CcontC h) (t : Tri) :
    TI h t = TI h (sub0 t) + (TI h (sub1 t) + (TI h (sub2 t) + TI h (sub3 t))) :=
  tri_bisect_CcontC h Hcont _ _ _

/-- ORACLE: spectral-theory/CGoursat.v : nextT_ge. `nextT` dominates all four sub-integrals. -/
theorem nextT_ge (t : Tri) :
    ‖TI h (sub0 t)‖ ≤ ‖TI h (nextT h t)‖ ∧ ‖TI h (sub1 t)‖ ≤ ‖TI h (nextT h t)‖ ∧
      ‖TI h (sub2 t)‖ ≤ ‖TI h (nextT h t)‖ ∧ ‖TI h (sub3 t)‖ ≤ ‖TI h (nextT h t)‖ := by
  unfold nextT
  dsimp only
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- ORACLE: spectral-theory/CGoursat.v : TI_next. -/
theorem TI_next (Hcont : CcontC h) (t : Tri) : ‖TI h t‖ ≤ 4 * ‖TI h (nextT h t)‖ := by
  rw [TI_bisect h Hcont]
  obtain ⟨G0, G1, G2, G3⟩ := nextT_ge h t
  have e1 := norm_add_le (TI h (sub0 t)) (TI h (sub1 t) + (TI h (sub2 t) + TI h (sub3 t)))
  have e2 := norm_add_le (TI h (sub1 t)) (TI h (sub2 t) + TI h (sub3 t))
  have e3 := norm_add_le (TI h (sub2 t)) (TI h (sub3 t))
  linarith

/-- ORACLE: spectral-theory/CGoursat.v : diam_next. -/
theorem diam_next (t : Tri) : diam3 (nextT h t) ≤ 2⁻¹ * diam3 t := by
  obtain ⟨d0, d1, d2, d3⟩ := diam_sub t
  unfold nextT
  dsimp only
  split_ifs <;> assumption

/-- ORACLE: spectral-theory/CGoursat.v : v0_next. -/
theorem v0_next (t : Tri) : ‖V0 (nextT h t) - V0 t‖ ≤ 2⁻¹ * diam3 t := by
  have hz : ‖V0 t - V0 t‖ ≤ 2⁻¹ * diam3 t := by
    rw [sub_self, norm_zero]; have := diam3_nonneg t; positivity
  have h01 : ‖mid (V0 t) (V1 t) - V0 t‖ ≤ 2⁻¹ * diam3 t := vmove_m01 _ _ _
  have h20 : ‖mid (V2 t) (V0 t) - V0 t‖ ≤ 2⁻¹ * diam3 t := vmove_m20 _ _ _
  unfold nextT
  dsimp only
  split_ifs <;> first | exact hz | exact h01 | exact h20

/-- ORACLE: spectral-theory/CGoursat.v : diamn. -/
theorem diamn (t0 : Tri) (n : ℕ) : diam3 (seqT h t0 n) ≤ diam3 t0 * (2⁻¹) ^ n := by
  induction n with
  | zero => simp [seqT]
  | succ n ih =>
    rw [seqT_S, pow_succ]
    refine (diam_next h _).trans ?_
    nlinarith

/-- ORACLE: spectral-theory/CGoursat.v : tin. -/
theorem tin (Hcont : CcontC h) (t0 : Tri) (n : ℕ) :
    ‖TI h t0‖ * (4⁻¹) ^ n ≤ ‖TI h (seqT h t0 n)‖ := by
  induction n with
  | zero => simp [seqT]
  | succ n ih =>
    rw [seqT_S, pow_succ]
    have := TI_next h Hcont (seqT h t0 n)
    nlinarith

/-- ORACLE: spectral-theory/CGoursat.v : v0_incr. -/
theorem v0_incr (t0 : Tri) (n : ℕ) :
    ‖V0 (seqT h t0 (n + 1)) - V0 (seqT h t0 n)‖ ≤ diam3 t0 / 2 * (2⁻¹) ^ n := by
  rw [seqT_S]
  refine (v0_next h _).trans ?_
  have := diamn h t0 n
  nlinarith

/-- The Rocq holomorphy hypothesis is `Differentiable ℂ h`. -/
theorem hhol_iff_differentiable :
    (∀ z, ∃ d, HasDerivAt h d z) ↔ Differentiable ℂ h :=
  ⟨fun H z => let ⟨_, hd⟩ := H z; hd.differentiableAt,
    fun H z => ⟨_, (H z).hasDerivAt⟩⟩

/-- ORACLE: spectral-theory/CGoursat.v : TI_zero. -/
theorem TI_zero (_Hcont : CcontC h) (Hhol : ∀ z, ∃ d, HasDerivAt h d z) (t0 : Tri) :
    TI h t0 = 0 :=
  CGoursatFTC.tri_int_eq_zero_of_differentiable ((hhol_iff_differentiable h).1 Hhol) _ _ _

/-- ORACLE: spectral-theory/CGoursat.v : goursat.
**Goursat's theorem**: the boundary integral of an entire function over every triangle
vanishes. -/
theorem goursat (Hcont : CcontC h) (Hhol : ∀ z, ∃ d, HasDerivAt h d z) (v0 v1 v2 : ℂ) :
    tri_int h v0 v1 v2 = 0 :=
  TI_zero h Hcont Hhol ((v0, v1), v2)

/-- `goursat` for the Coq `seg_int` sum (bridge `CTriangle.tri_int_eq_seg_int`). -/
theorem goursat_seg_int (Hcont : CcontC h) (Hhol : ∀ z, ∃ d, HasDerivAt h d z)
    (v0 v1 v2 : ℂ) : seg_int h v0 v1 + (seg_int h v1 v2 + seg_int h v2 v0) = 0 := by
  rw [← tri_int_eq_seg_int h v0 v1 v2 (continuous_seg_of_CcontC Hcont _ _)
    (continuous_seg_of_CcontC Hcont _ _) (continuous_seg_of_CcontC Hcont _ _)]
  exact goursat h Hcont Hhol v0 v1 v2

end Goursat

/-- `goursat` without the redundant `CcontC` hypothesis. -/
theorem goursat_of_differentiable {h : ℂ → ℂ} (hh : Differentiable ℂ h) (v0 v1 v2 : ℂ) :
    tri_int h v0 v1 v2 = 0 :=
  CGoursatFTC.tri_int_eq_zero_of_differentiable hh v0 v1 v2

/-- The region version (Rocq `CGoursatConv.v`, repository `TDLean.Newman.StarPrimitive`): on
an open region star-shaped about `0`, the boundary integral vanishes over every triangle whose
edges lie in the region. -/
theorem goursat_starAboutZero {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hstar : TDLean.Newman.StarAboutZero U) (hh : DifferentiableOn ℂ h U) (v0 v1 v2 : ℂ)
    (h01 : TDLean.Newman.chordSet v0 v1 ⊆ U) (h12 : TDLean.Newman.chordSet v1 v2 ⊆ U)
    (h20 : TDLean.Newman.chordSet v2 v0 ⊆ U) : tri_int h v0 v1 v2 = 0 := by
  have hF : ∀ z ∈ U, HasDerivAt (TDLean.Newman.radialPrimitive h) (h z) z := fun z hz =>
    TDLean.Newman.hasDerivAt_radialPrimitive hU hstar hh hz
  have e : ∀ P Q, TDLean.Newman.chordSet P Q ⊆ U →
      edge h P Q = TDLean.Newman.radialPrimitive h Q - TDLean.Newman.radialPrimitive h P :=
    fun P Q hPQ => by
      rw [CGoursatFTC.edge_eq_chordIntegral]
      exact TDLean.Newman.chordIntegral_eq_sub (fun z hz => hF z (hPQ hz))
        (hh.continuousOn.mono hPQ)
  rw [tri_int, e _ _ h01, e _ _ h12, e _ _ h20]
  ring

/-- mathlib's Cauchy–Goursat for rectangles, for an entire `h`
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`). -/
theorem goursat_rect {h : ℂ → ℂ} (hh : Differentiable ℂ h) (z w : ℂ) :
    (∫ x : ℝ in z.re..w.re, h (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, h (x + w.im * I)) +
      I • (∫ y : ℝ in z.im..w.im, h (w.re + y * I)) -
      I • (∫ y : ℝ in z.im..w.im, h (z.re + y * I)) = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn h z w hh.differentiableOn

/-- Non-vacuity: `h = id` is entire, and its triangle integrals vanish, while a single edge
`0 → 1` gives `1/2`. -/
theorem goursat_example : tri_int id 0 1 I = 0 ∧ edge id 0 1 = 1 / 2 := by
  refine ⟨goursat_of_differentiable differentiable_id _ _ _, ?_⟩
  rw [CGoursatFTC.seg_FTC (fun z => z ^ 2 / 2) id 0 1 fun z => by
    simpa using ((hasDerivAt_pow 2 z).div_const 2)]
  norm_num

end TDLean.Spectral.CGoursat
