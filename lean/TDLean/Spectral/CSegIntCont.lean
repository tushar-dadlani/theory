/-
  TDLean.Spectral.CSegIntCont

  ORACLE: spectral-theory/CSegIntCont.v

  WHAT THE ROCQ FILE PROVES. The segment integral `seg_int f a b` is continuous in its
  endpoint `b` when `f` is continuous (`seg_int_endpoint_cont`, conclusion `CcontC`). In four
  parts: (A) pointwise ε–δ continuity gives `CcontC` (`Cmodcont_CcontC`); (B) a Heine
  finite-cover argument on `[0, 1]` for the segment sweep (`seg_joint_cont`, `SEbox`,
  `SEbox_bound`, `SEbox_ne`, `sdelc` with `sdelc_lub`, `sdelc_pos`, `halfsdelc_pos`, `posdelc`,
  `SEbox_down`, `SEbox_half`, the cover `sgfam`/`sffam` with `sgfam_cond`, `sffam_cover_open`)
  giving uniform continuity `seg_f_unif`; (C) ε–δ continuity of `b ↦ seg_int f a b`
  (`seg_int_cmod_cont`); (D) assembly. Helpers `Ccont_sub_loc`, `Cmod_Cminus_sym`.
  All 16 Rocq results and the 5 definitions are ported with their names.

  TRANSCRIPTION (`DICTIONARY.md`). `Cmod` is `‖·‖`, `Cminus` is `-`; `seg`, `seg_int`, `CcontC`
  are `CPathIntegral`'s / `CSegInt`'s (Lean's `seg_int` has no continuity witness); `Ccont` is
  `Continuous` (`CIntegral2.Ccont_iff`). The ε–δ hypothesis `Hfcont`/`Hfcm` ("pointwise
  Cmod-continuity of `f`") is `CUnifCont.PCont f`, which is mathlib's `Continuous f`
  (`CUnifCont.PCont_iff`). Rocq's `bound`/`is_lub`/`completeness` are `BddAbove`/`IsLUB`/`sSup`;
  `disc vs r t` is `|t − vs| < r`; the `family` record `sffam` is the indexed family of sets
  `{t | sgfam vs t}` and `covering_open_set` is "covers `[0, 1]`, each set open".

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `continuous_seg_int`: for continuous `f`, `b ↦ ∫ u in 0..1, f(a + u(b − a))(b − a)` is
    continuous (`intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`); the
    Lean proofs of `seg_int_cmod_cont`, `seg_int_endpoint_cont` use it.
  * `seg_f_unif` is proved from Heine–Cantor on a closed ball
    (`IsCompact.uniformContinuousOn_of_continuous`), not from the explicit finite subcover.

  FINDINGS. All true as stated, nothing vacuous. In `seg_int_cmod_cont` and
  `seg_int_endpoint_cont` the hypothesis `Hf : CcontC f` is implied by `Hfcm` (which is
  `Continuous f`); in Rocq it is needed only as the witness argument of `seg_int`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CSegInt
import TDLean.Spectral.CGoursatML
import TDLean.Spectral.CGoursatLin
import TDLean.Spectral.CLeibniz
import TDLean.Spectral.CSeries
import TDLean.Spectral.CDerivConst
import TDLean.Spectral.CHoloCcontC
import TDLean.Spectral.PerronEdge
import TDLean.Spectral.CUnifCont
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

namespace TDLean.Spectral.CSegIntCont

open Complex Set Filter Topology TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CSegInt
open TDLean.Spectral.CUnifCont (PCont PCont_iff)

/-- ORACLE: spectral-theory/CSegIntCont.v : Ccont_sub_loc. -/
theorem Ccont_sub_loc {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun u => f u - g u := hf.sub hg

/-- ORACLE: spectral-theory/CSegIntCont.v : Cmod_Cminus_sym. -/
theorem Cmod_Cminus_sym (a b : ℂ) : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b

/-! ## Part A: pointwise continuity gives `CcontC` -/

/-- ORACLE: spectral-theory/CSegIntCont.v : Cmodcont_CcontC. (The hypothesis is mathlib's
`Continuous F`, `CUnifCont.PCont_iff`.) -/
theorem Cmodcont_CcontC (F : ℂ → ℂ) (HFcm : PCont F) : CcontC F :=
  CcontC_of_continuous ((PCont_iff F).1 HFcm)

/-! ## Part B: uniform continuity along the segment sweep -/

theorem continuous_seg_uncurry (a : ℂ) : Continuous fun p : ℝ × ℂ => seg a p.2 p.1 := by
  simp only [seg]; fun_prop

/-- ORACLE: spectral-theory/CSegIntCont.v : seg_joint_cont. Joint continuity of
`(v, b) ↦ seg a b v`. -/
theorem seg_joint_cont (a b0 : ℂ) (vs eps' : ℝ) (heps : 0 < eps') : ∃ beta, 0 < beta ∧
    ∀ (v : ℝ) (b : ℂ), |v - vs| < beta → ‖b - b0‖ < beta →
      ‖seg a b v - seg a b0 vs‖ < eps' := by
  obtain ⟨beta, hb, h⟩ := Metric.continuous_iff.1 (continuous_seg_uncurry a) (vs, b0) eps' heps
  refine ⟨beta, hb, fun v b hv hbb => ?_⟩
  have := h (v, b) (by rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]; exact max_lt hv hbb)
  rwa [dist_eq_norm] at this

section SegCover

variable (f : ℂ → ℂ) (a b0 : ℂ) (eps : ℝ)

/-- ORACLE: spectral-theory/CSegIntCont.v : SEbox. A good box radius at `vs`. -/
def SEbox (vs z : ℝ) : Prop :=
  (0 < z ∧ z ≤ 1) ∧
    ∀ (v : ℝ) (b : ℂ), |v - vs| < z → ‖b - b0‖ < z →
      ‖f (seg a b v) - f (seg a b0 vs)‖ < eps / 2

/-- ORACLE: spectral-theory/CSegIntCont.v : SEbox_bound. -/
theorem SEbox_bound (vs : ℝ) : BddAbove {z | SEbox f a b0 eps vs z} :=
  ⟨1, fun _ hz => hz.1.2⟩

variable {f eps}

/-- ORACLE: spectral-theory/CSegIntCont.v : SEbox_ne. -/
theorem SEbox_ne (Hfcont : PCont f) (Heps : 0 < eps) (vs : ℝ) :
    ∃ z, SEbox f a b0 eps vs z := by
  obtain ⟨eta, heta, hc⟩ := Hfcont (seg a b0 vs) (eps / 2) (by linarith)
  obtain ⟨beta, hbeta, hj⟩ := seg_joint_cont a b0 vs eta heta
  exact ⟨min beta 1, ⟨lt_min hbeta one_pos, min_le_right _ _⟩, fun v b hv hb =>
    hc _ (hj v b (hv.trans_le (min_le_left _ _)) (hb.trans_le (min_le_left _ _)))⟩

variable (f eps)

/-- ORACLE: spectral-theory/CSegIntCont.v : sdelc. The supremum of good box radii. -/
noncomputable def sdelc (vs : ℝ) : ℝ := sSup {z | SEbox f a b0 eps vs z}

variable {f eps}

/-- ORACLE: spectral-theory/CSegIntCont.v : sdelc_lub. -/
theorem sdelc_lub (Hfcont : PCont f) (Heps : 0 < eps) (vs : ℝ) :
    IsLUB {z | SEbox f a b0 eps vs z} (sdelc f a b0 eps vs) :=
  isLUB_csSup (SEbox_ne a b0 Hfcont Heps vs) (SEbox_bound f a b0 eps vs)

/-- ORACLE: spectral-theory/CSegIntCont.v : sdelc_pos. -/
theorem sdelc_pos (Hfcont : PCont f) (Heps : 0 < eps) (vs : ℝ) :
    0 < sdelc f a b0 eps vs := by
  obtain ⟨z, hz⟩ := SEbox_ne a b0 Hfcont Heps vs
  exact hz.1.1.trans_le ((sdelc_lub a b0 Hfcont Heps vs).1 hz)

/-- ORACLE: spectral-theory/CSegIntCont.v : halfsdelc_pos. -/
theorem halfsdelc_pos (Hfcont : PCont f) (Heps : 0 < eps) (vs : ℝ) :
    0 < sdelc f a b0 eps vs / 2 := by
  have := sdelc_pos a b0 Hfcont Heps vs; linarith

/-- ORACLE: spectral-theory/CSegIntCont.v : posdelc. `sdelc vs / 2` as a positive real. -/
noncomputable def posdelc (Hfcont : PCont f) (Heps : 0 < eps) (vs : ℝ) : {r : ℝ // 0 < r} :=
  ⟨sdelc f a b0 eps vs / 2, halfsdelc_pos a b0 Hfcont Heps vs⟩

/-- ORACLE: spectral-theory/CSegIntCont.v : SEbox_down. -/
theorem SEbox_down (vs z z' : ℝ) (hz : SEbox f a b0 eps vs z) (hz'1 : 0 < z') (hz'2 : z' ≤ z) :
    SEbox f a b0 eps vs z' :=
  ⟨⟨hz'1, hz'2.trans hz.1.2⟩, fun v b hv hb => hz.2 v b (hv.trans_le hz'2) (hb.trans_le hz'2)⟩

/-- ORACLE: spectral-theory/CSegIntCont.v : SEbox_half. -/
theorem SEbox_half (Hfcont : PCont f) (Heps : 0 < eps) (vs : ℝ) :
    SEbox f a b0 eps vs (sdelc f a b0 eps vs / 2) := by
  have hpos := sdelc_pos a b0 Hfcont Heps vs
  obtain ⟨z, hz, hlt⟩ := exists_lt_of_lt_csSup (SEbox_ne a b0 Hfcont Heps vs)
    (show sdelc f a b0 eps vs / 2 < sSup {z | SEbox f a b0 eps vs z} by
      change sdelc f a b0 eps vs / 2 < sdelc f a b0 eps vs; linarith)
  exact SEbox_down a b0 vs z _ hz (by linarith) hlt.le

variable (f eps)

/-- ORACLE: spectral-theory/CSegIntCont.v : sgfam. The disc of radius `sdelc vs / 2` about an
index `vs ∈ [0, 1]`. -/
def sgfam (vs t : ℝ) : Prop := (0 ≤ vs ∧ vs ≤ 1) ∧ |t - vs| < sdelc f a b0 eps vs / 2

/-- ORACLE: spectral-theory/CSegIntCont.v : sgfam_cond. -/
theorem sgfam_cond (vs : ℝ) (h : ∃ t, sgfam f a b0 eps vs t) : 0 ≤ vs ∧ vs ≤ 1 := by
  obtain ⟨_, h, _⟩ := h; exact h

/-- ORACLE: spectral-theory/CSegIntCont.v : sffam. The family `{t | sgfam vs t}`, indexed by
`vs ∈ [0, 1]`. -/
def sffam (vs : ℝ) : Set ℝ := {t | sgfam f a b0 eps vs t}

variable {f eps}

/-- ORACLE: spectral-theory/CSegIntCont.v : sffam_cover_open.
The family covers `[0, 1]` and each member is open. -/
theorem sffam_cover_open (Hfcont : PCont f) (Heps : 0 < eps) :
    (∀ th, 0 ≤ th ∧ th ≤ 1 → ∃ vs, sgfam f a b0 eps vs th) ∧
      ∀ vs, IsOpen (sffam f a b0 eps vs) := by
  refine ⟨fun th hth => ⟨th, hth, by simpa using halfsdelc_pos a b0 Hfcont Heps th⟩,
    fun vs => ?_⟩
  by_cases h : 0 ≤ vs ∧ vs ≤ 1
  · have : sffam f a b0 eps vs = Metric.ball vs (sdelc f a b0 eps vs / 2) := by
      ext t; simp [sffam, sgfam, h, Real.dist_eq]
    rw [this]; exact Metric.isOpen_ball
  · have : sffam f a b0 eps vs = ∅ := by
      ext t; simp only [sffam, sgfam, mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun h' => h h'.1
    rw [this]; exact isOpen_empty

/-- ORACLE: spectral-theory/CSegIntCont.v : seg_f_unif. `f (seg a b v)` is continuous in the
endpoint `b`, uniformly in `v ∈ [0, 1]`. (Proof: Heine–Cantor for `f` on a closed ball.) -/
theorem seg_f_unif (Hfcont : PCont f) (Heps : 0 < eps) : ∃ del, 0 < del ∧
    ∀ (v : ℝ) (b : ℂ), 0 ≤ v ∧ v ≤ 1 → ‖b - b0‖ < del →
      ‖f (seg a b v) - f (seg a b0 v)‖ < eps := by
  have hf := (PCont_iff f).1 Hfcont
  set R := ‖a‖ + ‖b0 - a‖ + 1
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous hf.continuousOn) eps Heps
  have hmem : ∀ (v : ℝ) (b : ℂ), 0 ≤ v ∧ v ≤ 1 → ‖b - b0‖ < 1 →
      seg a b v ∈ Metric.closedBall (0 : ℂ) R := by
    intro v b hv hb
    rw [mem_closedBall_zero_iff, seg]
    have hv' : ‖(v : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hv.1, hv.2]
    have hba : ‖b - a‖ ≤ ‖b - b0‖ + ‖b0 - a‖ := by
      calc ‖b - a‖ = ‖(b - b0) + (b0 - a)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    calc ‖a + (v : ℂ) * (b - a)‖ ≤ ‖a‖ + ‖(v : ℂ)‖ * ‖b - a‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖a‖ + 1 * (‖b - b0‖ + ‖b0 - a‖) := by gcongr
      _ ≤ R := by simp only [R]; linarith
  refine ⟨min δ 1, lt_min hδ one_pos, fun v b hv hb => ?_⟩
  have hb' := lt_min_iff.1 hb
  have := h _ (hmem v b hv hb'.2) _ (hmem v b0 hv (by simp))
    (by
      rw [dist_eq_norm, seg, seg, show a + (v : ℂ) * (b - a) - (a + (v : ℂ) * (b0 - a)) =
        (v : ℂ) * (b - b0) by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hv.1]
      calc v * ‖b - b0‖ ≤ 1 * ‖b - b0‖ := by gcongr; exact hv.2
        _ < δ := by rw [one_mul]; exact hb'.1)
  rwa [dist_eq_norm] at this

end SegCover

/-! ## Part C: continuity of `seg_int` in the endpoint -/

/-- **The segment integral is continuous in its endpoint** (for continuous `f`): mathlib's
continuity of parametric interval integrals. -/
theorem continuous_seg_int {f : ℂ → ℂ} (hf : Continuous f) (a : ℂ) :
    Continuous fun b => seg_int f a b := by
  have E : (fun b => seg_int f a b) = fun b => ∫ u in (0 : ℝ)..1, f (seg a b u) * (b - a) :=
    funext fun b => seg_int_eq (hf.comp (Ccont_seg a b))
  rw [E]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hs : Continuous fun p : ℂ × ℝ => seg a p.1 p.2 := by simp only [seg]; fun_prop
  exact (hf.comp hs).mul (by fun_prop)

/-- ORACLE: spectral-theory/CSegIntCont.v : seg_int_cmod_cont. ε–δ continuity of
`b ↦ seg_int f a b`. (`Hf` is implied by `Hfcm`.) -/
theorem seg_int_cmod_cont (f : ℂ → ℂ) (_Hf : CcontC f) (a : ℂ) (Hfcm : PCont f) (b0 : ℂ)
    (eps : ℝ) (heps : 0 < eps) : ∃ del, 0 < del ∧
      ∀ b, ‖b - b0‖ < del → ‖seg_int f a b - seg_int f a b0‖ < eps := by
  obtain ⟨del, hdel, h⟩ := Metric.continuous_iff.1
    (continuous_seg_int ((PCont_iff f).1 Hfcm) a) b0 eps heps
  exact ⟨del, hdel, fun b hb => by
    have := h b (by rwa [dist_eq_norm]); rwa [dist_eq_norm] at this⟩

/-! ## Part D: assembly -/

/-- ORACLE: spectral-theory/CSegIntCont.v : seg_int_endpoint_cont. `b ↦ seg_int f a b` is
path-continuous (`CcontC`). (`Hf` is implied by `Hfcm`.) -/
theorem seg_int_endpoint_cont (f : ℂ → ℂ) (Hf : CcontC f) (a : ℂ) (Hfcm : PCont f) :
    CcontC fun b => seg_int f a b :=
  Cmodcont_CcontC _ fun b0 eps heps => seg_int_cmod_cont f Hf a Hfcm b0 eps heps

end TDLean.Spectral.CSegIntCont
