/-
  TDLean.Spectral.CGoursatConv

  ORACLE: spectral-theory/CGoursatConv.v

  WHAT IS PROVED. Goursat's theorem for a function `h` that is continuous (`CcontC h`) and has
  a complex derivative only at the points of the CLOSED triangle `v0 v1 v2` (non-degenerate:
  `sarea v0 v1 v2 ≠ 0`): `tri_int h v0 v1 v2 = 0` (`tri_int_conv`). Rocq re-runs the bisection
  argument of `CGoursat` (`seqT`, `tin`, `diamn`, `v0_incr`); the one new obligation is that the
  limit `zc` of the nested triangles lies in the closed triangle. Rocq gets this from a
  signed-area description of the triangle (`InTri_sign_fwd/bwd`, the barycentric identities
  `sarea_bary_*`, `sarea_sum`, `sarea_recon`) whose sign conditions are closed
  (`sarea_lip`, `bilin_lip`, `sarea_arg2_lip`, `sarea_arg3_lip`, `nonneg_limit_geom`), and the
  nested triangles stay in the triangle (`vertex*_in_tri`, `midpoint_in_tri`, `TriHull_nextT`,
  `TriHull_all`). All 23 Rocq results (and `cross`, `sarea`, `combo`, `InTri`, `TriHull`) are
  ported, each as stated.

  TRANSCRIPTION (`DICTIONARY.md`). `C` is `ℂ`, `RtoC` the cast, `Cmod` the norm, `is_Cderiv h z
  d` is `HasDerivAt h d z`, `tri_int h Hcont` is `CTriangle.tri_int h` (no witness), `mid` is
  `CSegInt.mid`, the Section variables become explicit arguments, and the nested sequence is
  `CGoursat.seqT h` (Rocq's `seqT h Hcont`).

  PROOF OF THE THEOREM. As in Rocq, the bisection: `CGoursat.tin`/`diamn`/`v0_incr`, the corner
  sequence converges (mathlib `cauchySeq_of_le_geometric_two`), the limit is in the closed
  triangle, the affine part integrates to `0` (`CGoursatAffine.affine_tri_zero`), and the
  remainder is `o(|z − zc|)` (`hasDerivAt_iff_isLittleO`). The closedness of the triangle is
  taken from mathlib instead of the sign conditions: `InTri v0 v1 v2 z ↔ z ∈ convexHull ℝ
  {v0, v1, v2}` (`InTri_iff_mem_convexHull`) and the convex hull of a finite set is compact.

  MATHLIB IDENTIFICATIONS. `InTri v0 v1 v2 = convexHull ℝ {v0, v1, v2}` (`InTri_eq_convexHull`);
  `cross a b = (conj a * b).im` (`cross_eq_im_conj_mul`); `mid = midpoint ℝ`
  (`CGoursatGeom.mid_eq_midpoint`). Related repository results: entire `h`
  (`CGoursat.goursat_of_differentiable`) and open star-shaped regions
  (`CGoursat.goursat_starAboutZero`, from `TDLean.Newman.hasDerivAt_radialPrimitive`, whose
  header names this file as its oracle but proves the open-region version by the radial
  primitive instead). mathlib's Goursat is for rectangles only.

  FINDINGS. All true as stated. The non-degeneracy hypothesis `sarea v0 v1 v2 ≠ 0` is only
  needed by Rocq's sign description of the triangle; with the convex hull it is unnecessary
  (`tri_int_conv'` holds for degenerate triangles too). `nonneg_limit_geom` needs no
  hypothesis `0 ≤ M` (it follows from the bound at `n = 0`); kept as stated. Rocq "Closed under
  the global context"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CGoursat
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination

namespace TDLean.Spectral.CGoursatConv

open Complex Filter Topology Set TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.CTriangle TDLean.Spectral.CGoursatML TDLean.Spectral.CGoursatGeom
  TDLean.Spectral.CGoursatLin TDLean.Spectral.CGoursatAffine TDLean.Spectral.CGoursat

/-! ## Tiny field helpers -/

/-- ORACLE: spectral-theory/CGoursatConv.v : RtoC_neq0. -/
theorem RtoC_neq0 (r : ℝ) (hr : r ≠ 0) : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr

/-- ORACLE: spectral-theory/CGoursatConv.v : Cmul_cancel_l. -/
theorem Cmul_cancel_l (a b c : ℂ) (ha : a ≠ 0) (h : a * b = a * c) : b = c :=
  mul_left_cancel₀ ha h

/-- ORACLE: spectral-theory/CGoursatConv.v : div_sign. -/
theorem div_sign (x s : ℝ) (hs : s ≠ 0) (h : 0 ≤ x * s) : 0 ≤ x / s := by
  have : x / s = x * s / (s * s) := by field_simp
  rw [this]; exact div_nonneg h (mul_self_nonneg s)

/-! ## Signed area, convex combinations -/

/-- ORACLE: spectral-theory/CGoursatConv.v : cross. The 2D cross product. -/
def cross (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- `cross a b = Im (conj a · b)`. -/
theorem cross_eq_im_conj_mul (a b : ℂ) : cross a b = (starRingEnd ℂ a * b).im := by
  simp [cross, mul_im]; ring

/-- ORACLE: spectral-theory/CGoursatConv.v : sarea. Twice the signed area of `p q r`. -/
def sarea (p q r : ℂ) : ℝ := cross (q - p) (r - p)

/-- ORACLE: spectral-theory/CGoursatConv.v : combo. -/
def combo (a b c : ℝ) (v0 v1 v2 : ℂ) : ℂ := (a : ℂ) * v0 + ((b : ℂ) * v1 + (c : ℂ) * v2)

/-- ORACLE: spectral-theory/CGoursatConv.v : InTri. The closed triangle. -/
def InTri (v0 v1 v2 z : ℂ) : Prop :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ z = combo a b c v0 v1 v2

/-- ORACLE: spectral-theory/CGoursatConv.v : combo_scal. -/
theorem combo_scal (k a b c : ℝ) (v0 v1 v2 : ℂ) :
    (k : ℂ) * combo a b c v0 v1 v2 = combo (k * a) (k * b) (k * c) v0 v1 v2 := by
  simp only [combo]; push_cast; ring

/-- ORACLE: spectral-theory/CGoursatConv.v : sarea_bary_a. -/
theorem sarea_bary_a (a b c : ℝ) (v0 v1 v2 : ℂ) (h : a + b + c = 1) :
    sarea (combo a b c v0 v1 v2) v1 v2 = a * sarea v0 v1 v2 := by
  obtain rfl : c = 1 - a - b := by linarith
  simp only [sarea, cross, combo, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im]
  ring

/-- ORACLE: spectral-theory/CGoursatConv.v : sarea_bary_b. -/
theorem sarea_bary_b (a b c : ℝ) (v0 v1 v2 : ℂ) (h : a + b + c = 1) :
    sarea v0 (combo a b c v0 v1 v2) v2 = b * sarea v0 v1 v2 := by
  obtain rfl : c = 1 - a - b := by linarith
  simp only [sarea, cross, combo, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im]
  ring

/-- ORACLE: spectral-theory/CGoursatConv.v : sarea_bary_c. -/
theorem sarea_bary_c (a b c : ℝ) (v0 v1 v2 : ℂ) (h : a + b + c = 1) :
    sarea v0 v1 (combo a b c v0 v1 v2) = c * sarea v0 v1 v2 := by
  obtain rfl : c = 1 - a - b := by linarith
  simp only [sarea, cross, combo, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im]
  ring

/-- ORACLE: spectral-theory/CGoursatConv.v : sarea_sum. -/
theorem sarea_sum (v0 v1 v2 z : ℂ) :
    sarea z v1 v2 + sarea v0 z v2 + sarea v0 v1 z = sarea v0 v1 v2 := by
  simp only [sarea, cross, sub_re, sub_im]; ring

/-- ORACLE: spectral-theory/CGoursatConv.v : sarea_recon. -/
theorem sarea_recon (v0 v1 v2 z : ℂ) :
    (sarea v0 v1 v2 : ℂ) * z = combo (sarea z v1 v2) (sarea v0 z v2) (sarea v0 v1 z) v0 v1 v2 := by
  apply Complex.ext <;>
  simp only [sarea, cross, combo, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im] <;> ring

/-! ## Sign characterisation of the closed (non-degenerate) triangle -/

/-- ORACLE: spectral-theory/CGoursatConv.v : InTri_sign_fwd. -/
theorem InTri_sign_fwd (v0 v1 v2 z : ℂ) (hz : InTri v0 v1 v2 z) :
    0 ≤ sarea z v1 v2 * sarea v0 v1 v2 ∧ 0 ≤ sarea v0 z v2 * sarea v0 v1 v2 ∧
      0 ≤ sarea v0 v1 z * sarea v0 v1 v2 := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := hz
  rw [sarea_bary_a a b c v0 v1 v2 hs, sarea_bary_b a b c v0 v1 v2 hs,
    sarea_bary_c a b c v0 v1 v2 hs]
  have := mul_self_nonneg (sarea v0 v1 v2)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- ORACLE: spectral-theory/CGoursatConv.v : InTri_sign_bwd. -/
theorem InTri_sign_bwd (v0 v1 v2 z : ℂ) (hs : sarea v0 v1 v2 ≠ 0)
    (h1 : 0 ≤ sarea z v1 v2 * sarea v0 v1 v2) (h2 : 0 ≤ sarea v0 z v2 * sarea v0 v1 v2)
    (h3 : 0 ≤ sarea v0 v1 z * sarea v0 v1 v2) : InTri v0 v1 v2 z := by
  refine ⟨sarea z v1 v2 / sarea v0 v1 v2, sarea v0 z v2 / sarea v0 v1 v2,
    sarea v0 v1 z / sarea v0 v1 v2, div_sign _ _ hs h1, div_sign _ _ hs h2, div_sign _ _ hs h3,
    ?_, ?_⟩
  · rw [← add_div, ← add_div, sarea_sum, div_self hs]
  · apply Cmul_cancel_l (sarea v0 v1 v2 : ℂ) _ _ (RtoC_neq0 _ hs)
    rw [combo_scal, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs]
    exact sarea_recon v0 v1 v2 z

/-! ## Convex-combination closure -/

/-- ORACLE: spectral-theory/CGoursatConv.v : vertex0_in_tri. -/
theorem vertex0_in_tri (v0 v1 v2 : ℂ) : InTri v0 v1 v2 v0 :=
  ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp [combo]⟩

/-- ORACLE: spectral-theory/CGoursatConv.v : vertex1_in_tri. -/
theorem vertex1_in_tri (v0 v1 v2 : ℂ) : InTri v0 v1 v2 v1 :=
  ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp [combo]⟩

/-- ORACLE: spectral-theory/CGoursatConv.v : vertex2_in_tri. -/
theorem vertex2_in_tri (v0 v1 v2 : ℂ) : InTri v0 v1 v2 v2 :=
  ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp [combo]⟩

/-- The closed triangle is convex. -/
theorem convex_InTri (v0 v1 v2 : ℂ) : Convex ℝ {z | InTri v0 v1 v2 z} := by
  rintro _ ⟨a, b, c, ha, hb, hc, hs, rfl⟩ _ ⟨a', b', c', ha', hb', hc', hs', rfl⟩ s t hs0 ht0 hst
  refine ⟨s * a + t * a', s * b + t * b', s * c + t * c', by positivity, by positivity,
    by positivity, by linear_combination s * hs + t * hs' + hst, ?_⟩
  simp only [combo, Complex.real_smul]; push_cast; ring

/-- ORACLE: spectral-theory/CGoursatConv.v : midpoint_in_tri. -/
theorem midpoint_in_tri (v0 v1 v2 a b : ℂ) (ha : InTri v0 v1 v2 a) (hb : InTri v0 v1 v2 b) :
    InTri v0 v1 v2 (mid a b) := by
  have := convex_InTri v0 v1 v2 ha hb (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  convert this using 1
  simp only [mid, Complex.real_smul]; ring

/-- **The closed triangle is mathlib's convex hull** of its vertices. -/
theorem InTri_iff_mem_convexHull (v0 v1 v2 z : ℂ) :
    InTri v0 v1 v2 z ↔ z ∈ convexHull ℝ {v0, v1, v2} := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    have hmem := (convex_convexHull ℝ ({v0, v1, v2} : Set ℂ)).sum_mem
      (t := Finset.univ) (w := ![a, b, c]) (z := ![v0, v1, v2])
      (by intro i _; fin_cases i <;> simp [ha, hb, hc])
      (by simp [Fin.sum_univ_three, hs])
      (by intro i _; fin_cases i <;> apply subset_convexHull <;> simp)
    simpa [Fin.sum_univ_three, combo, Complex.real_smul, add_assoc] using hmem
  · intro hz
    refine convexHull_min ?_ (convex_InTri v0 v1 v2) hz
    rintro w (rfl | rfl | rfl)
    exacts [vertex0_in_tri _ _ _, vertex1_in_tri _ _ _, vertex2_in_tri _ _ _]

/-- `InTri v0 v1 v2` as a set is `convexHull ℝ {v0, v1, v2}`. -/
theorem InTri_eq_convexHull (v0 v1 v2 : ℂ) :
    {z | InTri v0 v1 v2 z} = convexHull ℝ {v0, v1, v2} :=
  Set.ext fun z => InTri_iff_mem_convexHull v0 v1 v2 z

/-- The closed triangle is closed (compact). -/
theorem isClosed_InTri (v0 v1 v2 : ℂ) : IsClosed {z | InTri v0 v1 v2 z} := by
  rw [InTri_eq_convexHull]
  exact ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).isClosed

/-! ## Lipschitz bounds making the sign conditions limit-stable -/

/-- ORACLE: spectral-theory/CGoursatConv.v : sarea_lip. -/
theorem sarea_lip (v1 v2 a b : ℂ) :
    |sarea a v1 v2 - sarea b v1 v2| ≤ (|v1.im - v2.im| + |v2.re - v1.re|) * ‖a - b‖ := by
  have e : sarea a v1 v2 - sarea b v1 v2
      = (a - b).re * (v1.im - v2.im) + (a - b).im * (v2.re - v1.re) := by
    simp only [sarea, cross, sub_re, sub_im]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := abs_re_le_norm (a - b)
  have h2 := abs_im_le_norm (a - b)
  nlinarith [abs_nonneg (v1.im - v2.im), abs_nonneg (v2.re - v1.re)]

/-- ORACLE: spectral-theory/CGoursatConv.v : bilin_lip. -/
theorem bilin_lip (p q : ℝ) (a b : ℂ) :
    |p * (a.re - b.re) + q * (a.im - b.im)| ≤ (|p| + |q|) * ‖a - b‖ := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  have h1 : |a.re - b.re| ≤ ‖a - b‖ := by rw [← sub_re]; exact abs_re_le_norm _
  have h2 : |a.im - b.im| ≤ ‖a - b‖ := by rw [← sub_im]; exact abs_im_le_norm _
  gcongr

/-- ORACLE: spectral-theory/CGoursatConv.v : sarea_arg2_lip. -/
theorem sarea_arg2_lip (v0 v2 a b : ℂ) :
    |sarea v0 a v2 - sarea v0 b v2| ≤ (|v2.im - v0.im| + |v2.re - v0.re|) * ‖a - b‖ := by
  have e : sarea v0 a v2 - sarea v0 b v2
      = (v2.im - v0.im) * (a.re - b.re) + (-(v2.re - v0.re)) * (a.im - b.im) := by
    simp only [sarea, cross, sub_re, sub_im]; ring
  rw [e]
  have := bilin_lip (v2.im - v0.im) (-(v2.re - v0.re)) a b
  rwa [abs_neg] at this

/-- ORACLE: spectral-theory/CGoursatConv.v : sarea_arg3_lip. -/
theorem sarea_arg3_lip (v0 v1 a b : ℂ) :
    |sarea v0 v1 a - sarea v0 v1 b| ≤ (|v1.im - v0.im| + |v1.re - v0.re|) * ‖a - b‖ := by
  have e : sarea v0 v1 a - sarea v0 v1 b
      = (-(v1.im - v0.im)) * (a.re - b.re) + (v1.re - v0.re) * (a.im - b.im) := by
    simp only [sarea, cross, sub_re, sub_im]; ring
  rw [e]
  have := bilin_lip (-(v1.im - v0.im)) (v1.re - v0.re) a b
  rwa [abs_neg] at this

/-- ORACLE: spectral-theory/CGoursatConv.v : nonneg_limit_geom. -/
theorem nonneg_limit_geom (u : ℕ → ℝ) (L M : ℝ) (_hM : 0 ≤ M)
    (hb : ∀ n, |u n - L| ≤ M * (2⁻¹) ^ n) (hpos : ∀ n, 0 ≤ u n) : 0 ≤ L := by
  have hlim : Tendsto u atTop (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ => M * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).const_mul M
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
      rw [Real.norm_eq_abs]; exact hb n) h0
  exact ge_of_tendsto' hlim hpos

/-! ## Region Goursat -/

/-- ORACLE: spectral-theory/CGoursatConv.v : TriHull. All three vertices in the triangle. -/
def TriHull (v0 v1 v2 : ℂ) (t : Tri) : Prop :=
  InTri v0 v1 v2 (V0 t) ∧ InTri v0 v1 v2 (V1 t) ∧ InTri v0 v1 v2 (V2 t)

/-- ORACLE: spectral-theory/CGoursatConv.v : TriHull_nextT. -/
theorem TriHull_nextT (h : ℂ → ℂ) (v0 v1 v2 : ℂ) (t : Tri) (ht : TriHull v0 v1 v2 t) :
    TriHull v0 v1 v2 (nextT h t) := by
  obtain ⟨I0, I1, I2⟩ := ht
  have M01 := midpoint_in_tri v0 v1 v2 _ _ I0 I1
  have M12 := midpoint_in_tri v0 v1 v2 _ _ I1 I2
  have M20 := midpoint_in_tri v0 v1 v2 _ _ I2 I0
  unfold nextT
  dsimp only
  split_ifs <;> exact ⟨by assumption, by assumption, by assumption⟩

/-- ORACLE: spectral-theory/CGoursatConv.v : TriHull_all. -/
theorem TriHull_all (h : ℂ → ℂ) (v0 v1 v2 : ℂ) (n : ℕ) :
    TriHull v0 v1 v2 (seqT h ((v0, v1), v2) n) := by
  induction n with
  | zero => exact ⟨vertex0_in_tri _ _ _, vertex1_in_tri _ _ _, vertex2_in_tri _ _ _⟩
  | succ n ih => rw [seqT_S]; exact TriHull_nextT h v0 v1 v2 _ ih

/-- `tri_int_conv` without the non-degeneracy hypothesis: Goursat on a closed triangle
(degenerate or not), for `h` continuous along segments and complex-differentiable at every
point of the triangle. -/
theorem tri_int_conv' (h : ℂ → ℂ) (Hcont : CcontC h) (v0 v1 v2 : ℂ)
    (Hhol_r : ∀ z, InTri v0 v1 v2 z → ∃ d, HasDerivAt h d z) : tri_int h v0 v1 v2 = 0 := by
  set t0 : Tri := ((v0, v1), v2)
  change TI h t0 = 0
  set D := diam3 t0
  have hD : 0 ≤ D := diam3_nonneg t0
  set u : ℕ → ℂ := fun n => V0 (seqT h t0 n)
  have hu : ∀ n, dist (u n) (u (n + 1)) ≤ D / 2 / 2 ^ n := fun n => by
    rw [dist_eq_norm, norm_sub_rev]
    have := v0_incr h t0 n
    simpa [div_eq_mul_inv, inv_pow] using this
  obtain ⟨zc, hzc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hu)
  have hv0 : ∀ n, ‖u n - zc‖ ≤ D * (2⁻¹) ^ n := fun n => by
    have := dist_le_of_le_geometric_two_of_tendsto hu hzc n
    rw [dist_eq_norm] at this
    simpa [div_eq_mul_inv, inv_pow] using this
  -- the limit lies in the closed triangle
  have hzcT : InTri v0 v1 v2 zc :=
    (isClosed_InTri v0 v1 v2).mem_of_tendsto hzc
      (Eventually.of_forall fun n => (TriHull_all h v0 v1 v2 n).1)
  -- every vertex of the n-th triangle is within `2 D 2⁻ⁿ` of `zc`
  have hvert : ∀ n, ‖V0 (seqT h t0 n) - zc‖ ≤ 2 * D * (2⁻¹) ^ n ∧
      ‖V1 (seqT h t0 n) - zc‖ ≤ 2 * D * (2⁻¹) ^ n ∧
      ‖V2 (seqT h t0 n) - zc‖ ≤ 2 * D * (2⁻¹) ^ n := fun n => by
    have hd : diam3 (seqT h t0 n) ≤ D * (2⁻¹) ^ n := diamn h t0 n
    have h0 : ‖V0 (seqT h t0 n) - zc‖ ≤ D * (2⁻¹) ^ n := hv0 n
    have e1 : ‖V1 (seqT h t0 n) - V0 (seqT h t0 n)‖ ≤ diam3 (seqT h t0 n) := diam_e1 _ _ _
    have e3 : ‖V0 (seqT h t0 n) - V2 (seqT h t0 n)‖ ≤ diam3 (seqT h t0 n) := diam_e3 _ _ _
    rw [norm_sub_rev] at e3
    have hp : 0 ≤ D * (2⁻¹ : ℝ) ^ n := by positivity
    have t1 := norm_sub_le_norm_sub_add_norm_sub (V1 (seqT h t0 n)) (V0 (seqT h t0 n)) zc
    have t2 := norm_sub_le_norm_sub_add_norm_sub (V2 (seqT h t0 n)) (V0 (seqT h t0 n)) zc
    refine ⟨by linarith, by linarith, by linarith⟩
  -- the affine approximation at `zc`
  obtain ⟨d, hd⟩ := Hhol_r zc hzcT
  set A := Aff (h zc) d zc
  set rem : ℂ → ℂ := fun z => h z + -A z
  have hAc : CcontC A := Ccont_Aff _ _ _
  have hremc : CcontC rem := CcontC_add h _ Hcont (CcontC_opp A hAc)
  have hTIrem : ∀ t : Tri, TI h t = tri_int rem (V0 t) (V1 t) (V2 t) := fun t => by
    have e : h = fun z => A z + rem z := funext fun z => by simp only [rem]; ring
    rw [TI, e, tri_int_add A rem hAc hremc, affine_tri_zero, zero_add]
  have hlo := (hasDerivAt_iff_isLittleO.1 hd)
  have hall : ∀ e : ℝ, 0 < e → ‖TI h t0‖ ≤ 6 * (D * D) * e := by
    intro e he
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 (hlo.def he)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (2 * D + 1) by positivity)
      (show (2⁻¹ : ℝ) < 1 by norm_num)
    set ρ := 2 * D * (2⁻¹ : ℝ) ^ N
    have hpow : 0 ≤ (2⁻¹ : ℝ) ^ N := by positivity
    have hρδ : ρ < δ := by
      have : (2 * D + 1) * (2⁻¹ : ℝ) ^ N < δ := by
        rw [lt_div_iff₀ (by positivity)] at hN; linarith
      simp only [ρ]; nlinarith
    have hρ0 : 0 ≤ ρ := by positivity
    obtain ⟨b0, b1, b2⟩ := hvert N
    have hedge : ∀ x y : ℂ, ‖x - zc‖ ≤ ρ → ‖y - zc‖ ≤ ρ →
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖rem (seg x y s)‖ ≤ e * ρ := by
      intro x y hx hy s hs0 hs1
      have hz : ‖seg x y s - zc‖ ≤ ρ :=
        (seg_convex_bound x y zc s ⟨hs0, hs1⟩).trans (max_le hx hy)
      have := hδb (show dist (seg x y s) zc < δ by rw [dist_eq_norm]; linarith)
      have e2 : rem (seg x y s) = h (seg x y s) - h zc - (seg x y s - zc) • d := by
        simp only [rem, A, Aff, smul_eq_mul]; ring
      rw [e2]
      exact this.trans (by gcongr)
    have hTN : ‖TI h (seqT h t0 N)‖ ≤ e * ρ * perim (V0 (seqT h t0 N)) (V1 (seqT h t0 N))
        (V2 (seqT h t0 N)) := by
      rw [hTIrem]
      exact tri_int_ML_sharp _ _ _ _ _ (hedge _ _ b0 b1) (hedge _ _ b1 b2) (hedge _ _ b2 b0)
    have hper : perim (V0 (seqT h t0 N)) (V1 (seqT h t0 N)) (V2 (seqT h t0 N))
        ≤ 3 * (D * (2⁻¹ : ℝ) ^ N) :=
      (perim_le_3diam _ _ _).trans (by
        have : diam3 (seqT h t0 N) ≤ D * (2⁻¹) ^ N := diamn h t0 N
        simp only [diam3] at this ⊢; linarith)
    have hlow := tin h Hcont t0 N
    have h4 : (4⁻¹ : ℝ) ^ N = (2⁻¹) ^ N * (2⁻¹) ^ N := by
      rw [← mul_pow]; norm_num
    have hp4 : 0 < (4⁻¹ : ℝ) ^ N := by positivity
    have key : ‖TI h t0‖ * (4⁻¹) ^ N ≤ 6 * (D * D) * e * (4⁻¹) ^ N := by
      have hρe : 0 ≤ e * ρ := by positivity
      calc ‖TI h t0‖ * (4⁻¹) ^ N ≤ e * ρ * (3 * (D * (2⁻¹ : ℝ) ^ N)) :=
            hlow.trans (hTN.trans (mul_le_mul_of_nonneg_left hper hρe))
        _ = 6 * (D * D) * e * (4⁻¹) ^ N := by rw [h4]; simp only [ρ]; ring
    exact le_of_mul_le_mul_right key hp4
  exact norm_eq_zero.1 (le_all_eps _ _ (norm_nonneg _) (by positivity) hall)

/-- ORACLE: spectral-theory/CGoursatConv.v : tri_int_conv.
**Region Goursat**: for `h` continuous, complex-differentiable at every point of the closed
non-degenerate triangle `v0 v1 v2`, the boundary integral over the triangle vanishes. -/
theorem tri_int_conv (h : ℂ → ℂ) (Hcont : CcontC h) (v0 v1 v2 : ℂ)
    (_Hnd : sarea v0 v1 v2 ≠ 0) (Hhol_r : ∀ z, InTri v0 v1 v2 z → ∃ d, HasDerivAt h d z) :
    tri_int h v0 v1 v2 = 0 :=
  tri_int_conv' h Hcont v0 v1 v2 Hhol_r

/-- `tri_int_conv` over mathlib's objects: `h` continuous and differentiable at each point of
`convexHull ℝ {v0, v1, v2}`. -/
theorem tri_int_eq_zero_of_convexHull {h : ℂ → ℂ} (hc : Continuous h) (v0 v1 v2 : ℂ)
    (hd : ∀ z ∈ convexHull ℝ {v0, v1, v2}, DifferentiableAt ℂ h z) :
    tri_int h v0 v1 v2 = 0 :=
  tri_int_conv' h (CcontC_of_continuous hc) v0 v1 v2 fun z hz =>
    ⟨_, (hd z ((InTri_iff_mem_convexHull _ _ _ _).1 hz)).hasDerivAt⟩

/-- Non-vacuity of `Hnd`: the triangle `0, 1, I` is non-degenerate (`sarea = 1`). -/
theorem sarea_example : sarea 0 1 I = 1 := by simp [sarea, cross]

end TDLean.Spectral.CGoursatConv
