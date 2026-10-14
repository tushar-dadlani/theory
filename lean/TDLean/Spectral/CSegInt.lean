/-
  TDLean.Spectral.CSegInt

  ORACLE: spectral-theory/CSegInt.v

  What the Rocq file proves. For `f : C → C` that maps continuous paths to continuous paths
  (`CcontC f`), the segment integral `seg_int f a b := Cintf (u ↦ f (seg a b u) · (b - a)) 0 1`
  satisfies midpoint concatenation `seg_int a c = seg_int a m + seg_int m c`
  (`m = mid a c = (a + c)/2`, `seg_concat`) and reversal `seg_int b a = - seg_int a b`
  (`seg_reverse`). Helpers: continuity of reparametrised segments, extensionality of
  `Cintf`, the affine derivative `dlin`, the midpoint geometry (`seg_half1/2`,
  `scal_ma/cm`), and the real reflection `∫₀¹ -φ(1-u) = -∫₀¹ φ` (`RInt_reflect_opp`).

  mathlib identification.
  * `seg_int f a b = ∫ u in 0..1, f (seg a b u) * (b - a)` (`seg_int_eq`) -- exact when
    `u ↦ f (seg a b u)` is continuous (implied by `CcontC f`); this is
    `TDLean.Newman.chordIntegral f a b` up to commuting the product
    (`seg_int_eq_chordIntegral`).
  * `Continuous f → CcontC f` (`CcontC_of_continuous`), and `CcontC f` gives continuity
    along every segment (`continuous_seg_of_CcontC`), which is all that is used. (The
    converse `CcontC f → Continuous f` is true -- sequential continuity via a polygonal
    path -- but is not needed and not formalised.)
  * Concatenation is `integral_add_adjacent_intervals` + `integral_comp_mul_add`; reversal
    is `integral_comp_sub_left`.
  Results are stated with explicit interval integrals over `ℂ`.

  Findings.
  * `seg_reverse` and `RInt_reflect_opp` need **no** continuity hypothesis at all: the
    reflection `u ↦ 1 - u` preserves the Lebesgue integral of any function. The Lean
    statements drop the hypotheses (stronger).
  * `seg_concat` needs only continuity of `f` along the segment `[a, c]`
    (`Continuous fun u ↦ f (seg a c u)`), weaker than `CcontC f`.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CSegCoV

namespace TDLean.Spectral.CSegInt

open Set MeasureTheory TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral

/-! ## Transcriptions and bridges -/

/-- ORACLE: spectral-theory/CSegInt.v : CcontC. Transcribed (Coq `Ccont`). -/
def CcontC (f : ℂ → ℂ) : Prop := ∀ g : ℝ → ℂ, Ccont g → Ccont fun u => f (g u)

/-- Bridge (one direction): a continuous `f` is `CcontC`. -/
theorem CcontC_of_continuous {f : ℂ → ℂ} (hf : Continuous f) : CcontC f := fun g hg =>
  (Ccont_iff _).2 (hf.comp ((Ccont_iff g).1 hg))

/-- What `CcontC` is used for: continuity along every segment. -/
theorem continuous_seg_of_CcontC {f : ℂ → ℂ} (hf : CcontC f) (a b : ℂ) :
    Continuous fun u => f (seg a b u) :=
  (Ccont_iff _).1 (hf _ ((Ccont_iff _).2 (Ccont_seg a b)))

/-- ORACLE: spectral-theory/CSegInt.v : seg_int. -/
noncomputable def seg_int (f : ℂ → ℂ) (a b : ℂ) : ℂ := pathint (seg a b) (seg' a b) f 0 1

/-- Bridge: `seg_int` is the interval integral along `[0,1]`. Exact (continuous along the
    segment). -/
theorem seg_int_eq {f : ℂ → ℂ} {a b : ℂ} (hf : Continuous fun u => f (seg a b u)) :
    seg_int f a b = ∫ u in (0 : ℝ)..1, f (seg a b u) * (b - a) :=
  pathint_eq ((Ccont_iff _).2 (hf.mul continuous_const)) 0 1

/-- Bridge: `seg_int` is `TDLean.Newman.chordIntegral`. -/
theorem seg_int_eq_chordIntegral {f : ℂ → ℂ} {a b : ℂ}
    (hf : Continuous fun u => f (seg a b u)) :
    seg_int f a b = TDLean.Newman.chordIntegral f a b := by
  rw [seg_int_eq hf, TDLean.Newman.chordIntegral]
  simp only [seg_eq_chord, mul_comm]

/-- ORACLE: spectral-theory/CSegInt.v : mid. -/
noncomputable def mid (a c : ℂ) : ℂ := ((2⁻¹ : ℝ) : ℂ) * (a + c)

/-! ## The Coq results -/

/-- ORACLE: spectral-theory/CSegInt.v : Ccont_RtoC. -/
theorem Ccont_RtoC (g : ℝ → ℝ) (hg : Continuous g) : Continuous fun v => (g v : ℂ) :=
  Complex.continuous_ofReal.comp hg

/-- ORACLE: spectral-theory/CSegInt.v : Ccont_seg_comp. -/
theorem Ccont_seg_comp (a c : ℂ) (g : ℝ → ℝ) (hg : Continuous g) :
    Continuous fun v => seg a c (g v) := (Ccont_seg a c).comp hg

/-- ORACLE: spectral-theory/CSegInt.v : Cintf_ext. -/
theorem Cintf_ext (f1 f2 : ℝ → ℂ) (a b : ℝ) (h : ∀ u, f1 u = f2 u) :
    ∫ u in a..b, f1 u = ∫ u in a..b, f2 u := by
  rw [show f1 = f2 from funext h]

/-- ORACLE: spectral-theory/CSegInt.v : dlin. -/
theorem dlin (p q t : ℝ) : HasDerivAt (fun v => p * v + q) p t := by
  simpa using ((hasDerivAt_id t).const_mul p).add_const q

/-- ORACLE: spectral-theory/CSegInt.v : seg_ig_cont. -/
theorem seg_ig_cont {f : ℂ → ℂ} (hf : CcontC f) (a b : ℂ) :
    Continuous fun u => f (seg a b u) * seg' a b u :=
  (continuous_seg_of_CcontC hf a b).mul (Ccont_seg' a b)

/-- ORACLE: spectral-theory/CSegInt.v : seg_half1. -/
theorem seg_half1 (a c : ℂ) (v : ℝ) : seg a c (2⁻¹ * v + 0) = seg a (mid a c) v := by
  simp only [seg, mid]; push_cast; ring

/-- ORACLE: spectral-theory/CSegInt.v : seg_half2. -/
theorem seg_half2 (a c : ℂ) (v : ℝ) : seg a c (2⁻¹ * v + 2⁻¹) = seg (mid a c) c v := by
  simp only [seg, mid]; push_cast; ring

/-- ORACLE: spectral-theory/CSegInt.v : scal_ma. -/
theorem scal_ma (a c : ℂ) : ((2⁻¹ : ℝ) : ℂ) * (c - a) = mid a c - a := by
  simp only [mid]; push_cast; ring

/-- ORACLE: spectral-theory/CSegInt.v : scal_cm. -/
theorem scal_cm (a c : ℂ) : ((2⁻¹ : ℝ) : ℂ) * (c - a) = c - mid a c := by
  simp only [mid]; push_cast; ring

/-- ORACLE: spectral-theory/CSegInt.v : HGhalf1. -/
theorem HGhalf1 {f : ℂ → ℂ} {a c : ℂ} (hf : Continuous fun u => f (seg a c u)) :
    Continuous fun v : ℝ => ((2⁻¹ : ℝ) : ℂ) * (f (seg a c (2⁻¹ * v + 0)) * seg' a c 0) :=
  continuous_const.mul ((hf.comp ((continuous_const.mul continuous_id).add
    continuous_const)).mul continuous_const)

/-- ORACLE: spectral-theory/CSegInt.v : HGhalf2. -/
theorem HGhalf2 {f : ℂ → ℂ} {a c : ℂ} (hf : Continuous fun u => f (seg a c u)) :
    Continuous fun v : ℝ => ((2⁻¹ : ℝ) : ℂ) * (f (seg a c (2⁻¹ * v + 2⁻¹)) * seg' a c 0) :=
  continuous_const.mul ((hf.comp ((continuous_const.mul continuous_id).add
    continuous_const)).mul continuous_const)

/-- One half of the concatenation: `∫₀¹ F (v/2 + d) / 2 = ∫_d^{d+1/2} F`. -/
theorem half_integral (F : ℝ → ℂ) (d : ℝ) :
    ∫ v in (0 : ℝ)..1, ((2⁻¹ : ℝ) : ℂ) * F (2⁻¹ * v + d) =
      ∫ u in d..(2⁻¹ + d), F u := by
  have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) F
    (by norm_num : (2⁻¹ : ℝ) ≠ 0) d
  have h2 : ∫ v in (0 : ℝ)..1, ((2⁻¹ : ℝ) : ℂ) * F (2⁻¹ * v + d) =
      ((2⁻¹ : ℝ) : ℂ) * ∫ v in (0 : ℝ)..1, F (2⁻¹ * v + d) :=
    intervalIntegral.integral_const_mul _ _
  rw [h2, h]
  simp only [mul_zero, zero_add, mul_one, inv_inv]
  rw [two_smul]
  push_cast
  ring

/-- ORACLE: spectral-theory/CSegInt.v : seg_concat. (Hypothesis: `f` continuous along
    `[a, c]`, implied by `CcontC f`.) -/
theorem seg_concat (f : ℂ → ℂ) (a c : ℂ) (hf : Continuous fun u => f (seg a c u)) :
    ∫ u in (0 : ℝ)..1, f (seg a c u) * (c - a) =
      (∫ u in (0 : ℝ)..1, f (seg a (mid a c) u) * (mid a c - a)) +
        ∫ u in (0 : ℝ)..1, f (seg (mid a c) c u) * (c - mid a c) := by
  set F : ℝ → ℂ := fun u => f (seg a c u) * (c - a) with hF
  have hFc : Continuous F := hf.mul continuous_const
  have h1 : ∫ u in (0 : ℝ)..1, f (seg a (mid a c) u) * (mid a c - a) =
      ∫ u in (0 : ℝ)..(2⁻¹ + 0), F u := by
    rw [← half_integral F 0]
    refine Cintf_ext _ _ 0 1 fun v => ?_
    simp only [hF, seg_half1, ← scal_ma]; ring
  have h2 : ∫ u in (0 : ℝ)..1, f (seg (mid a c) c u) * (c - mid a c) =
      ∫ u in (2⁻¹ : ℝ)..1, F u := by
    rw [show (1 : ℝ) = 2⁻¹ + 2⁻¹ by norm_num, ← half_integral F 2⁻¹,
      show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num]
    refine Cintf_ext _ _ 0 1 fun v => ?_
    simp only [hF, seg_half2, ← scal_cm]; ring
  rw [add_zero] at h1
  rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _)
    (hFc.intervalIntegrable _ _)]

/-- ORACLE: spectral-theory/CSegInt.v : RInt_reflect_opp. (No continuity hypothesis.) -/
theorem RInt_reflect_opp (φ : ℝ → ℝ) : ∫ u in (0 : ℝ)..1, -φ (1 - u) = -∫ u in (0 : ℝ)..1, φ u := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left (fun u => φ u) 1]
  norm_num

/-- ORACLE: spectral-theory/CSegInt.v : seg_reflect. -/
theorem seg_reflect (a b : ℂ) (u : ℝ) : seg b a u = seg a b (1 - u) := by
  simp only [seg]; push_cast; ring

/-- ORACLE: spectral-theory/CSegInt.v : seg_rev_pt. -/
theorem seg_rev_pt (f : ℂ → ℂ) (a b : ℂ) (u : ℝ) :
    f (seg b a u) * seg' b a u = -(f (seg a b (1 - u)) * seg' a b (1 - u)) := by
  rw [seg_reflect]; simp only [seg']; ring

/-- ORACLE: spectral-theory/CSegInt.v : seg_reverse. (No continuity hypothesis.) -/
theorem seg_reverse (f : ℂ → ℂ) (a b : ℂ) :
    ∫ u in (0 : ℝ)..1, f (seg b a u) * (a - b) = -∫ u in (0 : ℝ)..1, f (seg a b u) * (b - a) := by
  have := seg_rev_pt f a b
  simp only [seg'] at this
  simp only [this, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun u => f (seg a b u) * (b - a)) 1]
  norm_num

end TDLean.Spectral.CSegInt
