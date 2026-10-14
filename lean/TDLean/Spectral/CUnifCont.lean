/-
  TDLean.Spectral.CUnifCont

  ORACLE: spectral-theory/CUnifCont.v

  WHAT THE ROCQ FILE PROVES. Uniform continuity in the radius of `Fp ∘ arc`, uniformly in the
  angle over `[0, 2π]`, for continuous `Fp` (`arc_Fp_unif`): for every `r0`, `ε > 0` there is
  `δ > 0` with `‖Fp(arc ρ t) − Fp(arc r0 t)‖ < ε` for `t ∈ [0, 2π]`, `|ρ − r0| < δ`. This
  discharges the hypothesis `Harc_uc` of `CCauchyFormula`, giving Cauchy's formula at the
  centre for `F` entire with continuous derivative `Fp` (`cauchy_formula_full`). Ingredients:
  `|f x − f y| ≤ |x − y|` when `|f'| ≤ 1` (`deriv_lip1`; `cos_lip`, `sin_lip`), joint continuity
  of `(ρ, t) ↦ arc ρ t` (`arc_joint_cont`), and Heine's finite-cover argument on `[0, 2π]`
  (`Ebox`, `Ebox_bound`, `Ebox_ne`, `delc` = the supremum of good box radii with `delc_lub`,
  `delc_pos`, `halfdelc_pos`, `posdelc`, `Ebox_down`, `Ebox_half`, the cover `gfam`/`ffam` with
  `gfam_cond`, `ffam_cover_open`). Helper `Cmod_Cminus_sym`.

  TRANSCRIPTION (`DICTIONARY.md`). `arc`, `arc'`, `pathint` are `CPathIntegral`'s
  (`arc r = circleMap 0 r`); `Cmod` is `‖·‖`; `derivable_pt_lim f c l` is `HasDerivAt f l c`;
  `is_Cderiv` is `HasDerivAt`; Rocq's `CcontC`, `Ccont` are `CSegInt.CcontC`, `CIntegral2.Ccont`.
  The section hypothesis `Hpcont` (ε–δ continuity of `Fp` at every point) is `PCont Fp`, which
  is mathlib's `Continuous Fp` (`PCont_iff`). Rocq's `bound`/`is_lub`/`completeness` are
  `BddAbove`/`IsLUB`/`sSup` (`delc_lub` is `isLUB_csSup`); `disc ts r t` is `|t − ts| < r`;
  Rocq's `family` record `ffam` (index set `[0, 2π]`, sets `gfam ts`) is the indexed family of
  sets `ffam ts = {t | gfam ts t}`, and `covering_open_set` is "covers `[0, 2π]`, each set
  open".

  MATHLIB IDENTIFICATIONS. `arc_Fp_unif` is uniform continuity of `(ρ, t) ↦ Fp(arc ρ t)` on the
  compact rectangle `[r0 − 1, r0 + 1] × [0, 2π]` (`IsCompact.uniformContinuousOn_of_continuous`,
  Heine–Cantor), i.e. `CCauchyFormula.Harc_uc_of_continuous`; the Lean proof uses it rather
  than the explicit finite subcover. `deriv_lip1` is
  `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`; `cos_lip`, `sin_lip` are mathlib's
  `Real.abs_cos_sub_cos_le`, `Real.abs_sin_sub_sin_le`. `cauchy_formula_full` is
  `∮ z in C(0, R), F z / z = 2πi F(0)` (`CCauchyFormula.cauchy_integral_formula_circleIntegral`).

  FINDINGS. All true as stated, none vacuous. `delc` is defined by `completeness` (a
  supremum), not by choice, in Rocq; in Lean `sSup` on ℝ. In `cauchy_formula_full` the
  hypotheses `CcontC F`, `CcontC Fp`, `Hpcont` are redundant given `HFhol` (wave 10 finding,
  `CCauchyFormula.cauchy_integral_formula_of_differentiable`). Axioms: `[propext,
  Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CCauchyFormula

namespace TDLean.Spectral.CUnifCont

open Complex Set Filter Topology TDLean.Spectral.CIntegral2 TDLean.Spectral.CPathIntegral
  TDLean.Spectral.CSegInt TDLean.Spectral.CCauchyFormula

/-- ORACLE: spectral-theory/CUnifCont.v : Cmod_Cminus_sym. -/
theorem Cmod_Cminus_sym (a b : ℂ) : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b

/-! ## Lipschitz bounds for `sin`, `cos` -/

/-- ORACLE: spectral-theory/CUnifCont.v : deriv_lip1. A real function with derivative bounded
by `1` in absolute value is `1`-Lipschitz. -/
theorem deriv_lip1 (f f' : ℝ → ℝ) (Hd : ∀ c, HasDerivAt f (f' c) c) (Hb : ∀ c, |f' c| ≤ 1)
    (x y : ℝ) : |f x - f y| ≤ |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := 1)
    (s := univ) (x := y) (y := x) (fun c _ => (Hd c).hasDerivWithinAt)
    (fun c _ => by simpa using Hb c) convex_univ (mem_univ _) (mem_univ _)
  simpa using this

/-- ORACLE: spectral-theory/CUnifCont.v : cos_lip. (Mathlib: `Real.abs_cos_sub_cos_le`.) -/
theorem cos_lip (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| :=
  deriv_lip1 Real.cos (fun c => -Real.sin c) Real.hasDerivAt_cos
    (fun c => by rw [abs_neg]; exact Real.abs_sin_le_one c) x y

/-- ORACLE: spectral-theory/CUnifCont.v : sin_lip. (Mathlib: `Real.abs_sin_sub_sin_le`.) -/
theorem sin_lip (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| :=
  deriv_lip1 Real.sin Real.cos Real.hasDerivAt_sin Real.abs_cos_le_one x y

/-! ## Joint continuity of `arc` -/

theorem continuous_arc_uncurry : Continuous fun p : ℝ × ℝ => arc p.1 p.2 := by
  have : (fun p : ℝ × ℝ => arc p.1 p.2) = fun p => (p.1 : ℂ) * exp (p.2 * I) := by
    funext p; rw [arc_eq_circleMap, circleMap_zero]
  rw [this]; fun_prop

/-- ORACLE: spectral-theory/CUnifCont.v : arc_joint_cont. -/
theorem arc_joint_cont (r0 t0 eps : ℝ) (heps : 0 < eps) : ∃ b, 0 < b ∧
    ∀ rho t, |rho - r0| < b → |t - t0| < b → ‖arc rho t - arc r0 t0‖ < eps := by
  obtain ⟨b, hb, h⟩ := Metric.continuous_iff.1 continuous_arc_uncurry (r0, t0) eps heps
  refine ⟨b, hb, fun rho t hr ht => ?_⟩
  have := h (rho, t) (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hr ht)
  rwa [dist_eq_norm] at this

/-! ## The finite-open-cover argument -/

/-- The Rocq section hypothesis `Hpcont`: ε–δ continuity of `Fp` at every point. -/
def PCont (Fp : ℂ → ℂ) : Prop :=
  ∀ w eps, 0 < eps → ∃ del, 0 < del ∧ ∀ w', ‖w' - w‖ < del → ‖Fp w' - Fp w‖ < eps

/-- Bridge: `Hpcont` is mathlib's `Continuous Fp`. -/
theorem PCont_iff (Fp : ℂ → ℂ) : PCont Fp ↔ Continuous Fp := by
  rw [Metric.continuous_iff]
  simp only [PCont, dist_eq_norm, gt_iff_lt]

section Cover

variable (Fp : ℂ → ℂ) (r0 eps : ℝ)

/-- ORACLE: spectral-theory/CUnifCont.v : Ebox. A good box radius at `ts`. -/
def Ebox (ts z : ℝ) : Prop :=
  (0 < z ∧ z ≤ 2 * Real.pi) ∧
    ∀ t rho, |t - ts| < z → |rho - r0| < z → ‖Fp (arc rho t) - Fp (arc r0 ts)‖ < eps / 2

/-- ORACLE: spectral-theory/CUnifCont.v : Ebox_bound. -/
theorem Ebox_bound (ts : ℝ) : BddAbove {z | Ebox Fp r0 eps ts z} :=
  ⟨2 * Real.pi, fun _ hz => hz.1.2⟩

variable {Fp eps}

/-- ORACLE: spectral-theory/CUnifCont.v : Ebox_ne. -/
theorem Ebox_ne (Hpcont : PCont Fp) (Heps : 0 < eps) (ts : ℝ) : ∃ z, Ebox Fp r0 eps ts z := by
  obtain ⟨eta, heta, hc⟩ := Hpcont (arc r0 ts) (eps / 2) (by linarith)
  obtain ⟨beta, hbeta, hj⟩ := arc_joint_cont r0 ts eta heta
  refine ⟨min beta (2 * Real.pi), ⟨lt_min hbeta (by positivity), min_le_right _ _⟩,
    fun t rho ht hr => hc _ (hj rho t (hr.trans_le (min_le_left _ _))
      (ht.trans_le (min_le_left _ _)))⟩

variable (Fp eps)

/-- ORACLE: spectral-theory/CUnifCont.v : delc. The supremum of good box radii. -/
noncomputable def delc (ts : ℝ) : ℝ := sSup {z | Ebox Fp r0 eps ts z}

variable {Fp eps}

/-- ORACLE: spectral-theory/CUnifCont.v : delc_lub. -/
theorem delc_lub (Hpcont : PCont Fp) (Heps : 0 < eps) (ts : ℝ) :
    IsLUB {z | Ebox Fp r0 eps ts z} (delc Fp r0 eps ts) :=
  isLUB_csSup (Ebox_ne r0 Hpcont Heps ts) (Ebox_bound Fp r0 eps ts)

/-- ORACLE: spectral-theory/CUnifCont.v : delc_pos. -/
theorem delc_pos (Hpcont : PCont Fp) (Heps : 0 < eps) (ts : ℝ) : 0 < delc Fp r0 eps ts := by
  obtain ⟨z, hz⟩ := Ebox_ne r0 Hpcont Heps ts
  exact hz.1.1.trans_le ((delc_lub r0 Hpcont Heps ts).1 hz)

/-- ORACLE: spectral-theory/CUnifCont.v : halfdelc_pos. -/
theorem halfdelc_pos (Hpcont : PCont Fp) (Heps : 0 < eps) (ts : ℝ) :
    0 < delc Fp r0 eps ts / 2 := by
  have := delc_pos r0 Hpcont Heps ts; linarith

/-- ORACLE: spectral-theory/CUnifCont.v : posdelc. `delc ts / 2` as a positive real. -/
noncomputable def posdelc (Hpcont : PCont Fp) (Heps : 0 < eps) (ts : ℝ) : {r : ℝ // 0 < r} :=
  ⟨delc Fp r0 eps ts / 2, halfdelc_pos r0 Hpcont Heps ts⟩

/-- ORACLE: spectral-theory/CUnifCont.v : Ebox_down. -/
theorem Ebox_down (ts z z' : ℝ) (hz : Ebox Fp r0 eps ts z) (hz'1 : 0 < z') (hz'2 : z' ≤ z) :
    Ebox Fp r0 eps ts z' :=
  ⟨⟨hz'1, hz'2.trans hz.1.2⟩, fun t rho ht hr =>
    hz.2 t rho (ht.trans_le hz'2) (hr.trans_le hz'2)⟩

/-- ORACLE: spectral-theory/CUnifCont.v : Ebox_half. -/
theorem Ebox_half (Hpcont : PCont Fp) (Heps : 0 < eps) (ts : ℝ) :
    Ebox Fp r0 eps ts (delc Fp r0 eps ts / 2) := by
  have hpos := delc_pos r0 Hpcont Heps ts
  obtain ⟨z, hz, hlt⟩ := exists_lt_of_lt_csSup (Ebox_ne r0 Hpcont Heps ts)
    (show delc Fp r0 eps ts / 2 < sSup {z | Ebox Fp r0 eps ts z} by
      change delc Fp r0 eps ts / 2 < delc Fp r0 eps ts; linarith)
  exact Ebox_down r0 ts z _ hz (by linarith) hlt.le

variable (Fp eps)

/-- ORACLE: spectral-theory/CUnifCont.v : gfam. The disc of radius `delc ts / 2` about an
index `ts ∈ [0, 2π]`. -/
def gfam (ts t : ℝ) : Prop :=
  (0 ≤ ts ∧ ts ≤ 2 * Real.pi) ∧ |t - ts| < delc Fp r0 eps ts / 2

/-- ORACLE: spectral-theory/CUnifCont.v : gfam_cond. -/
theorem gfam_cond (ts : ℝ) (h : ∃ t, gfam Fp r0 eps ts t) : 0 ≤ ts ∧ ts ≤ 2 * Real.pi := by
  obtain ⟨_, h, _⟩ := h; exact h

/-- ORACLE: spectral-theory/CUnifCont.v : ffam. The family of sets `{t | gfam ts t}` indexed
by `ts ∈ [0, 2π]`. -/
def ffam (ts : ℝ) : Set ℝ := {t | gfam Fp r0 eps ts t}

variable {Fp eps}

/-- ORACLE: spectral-theory/CUnifCont.v : ffam_cover_open.
The family covers `[0, 2π]` and each member is open. -/
theorem ffam_cover_open (Hpcont : PCont Fp) (Heps : 0 < eps) :
    (∀ th, 0 ≤ th ∧ th ≤ 2 * Real.pi → ∃ ts, gfam Fp r0 eps ts th) ∧
      ∀ ts, IsOpen (ffam Fp r0 eps ts) := by
  refine ⟨fun th hth => ⟨th, hth, by simpa using halfdelc_pos r0 Hpcont Heps th⟩, fun ts => ?_⟩
  by_cases h : 0 ≤ ts ∧ ts ≤ 2 * Real.pi
  · have : ffam Fp r0 eps ts = Metric.ball ts (delc Fp r0 eps ts / 2) := by
      ext t; simp [ffam, gfam, h, Real.dist_eq]
    rw [this]; exact Metric.isOpen_ball
  · have : ffam Fp r0 eps ts = ∅ := by
      ext t; simp only [ffam, gfam, mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun h' => h h'.1
    rw [this]; exact isOpen_empty

/-- ORACLE: spectral-theory/CUnifCont.v : arc_Fp_unif.
`Fp ∘ arc` is continuous in the radius, uniformly in `t ∈ [0, 2π]`. (Proof: Heine–Cantor on a
compact rectangle, `CCauchyFormula.Harc_uc_of_continuous`.) -/
theorem arc_Fp_unif (Hpcont : PCont Fp) (Heps : 0 < eps) : ∃ del, 0 < del ∧
    ∀ rho t, 0 ≤ t ∧ t ≤ 2 * Real.pi → |rho - r0| < del →
      ‖Fp (arc rho t) - Fp (arc r0 t)‖ < eps :=
  Harc_uc_of_continuous ((PCont_iff Fp).1 Hpcont) r0 eps Heps

end Cover

/-- ORACLE: spectral-theory/CUnifCont.v : cauchy_formula_full.
Cauchy's formula at the centre with "`Fp` continuous" in place of `Harc_uc`:
`∫₀^{2π} F(arc R u) (arc R u)⁻¹ arc' R u du = 2πi · F(0)`. -/
theorem cauchy_formula_full (F Fp : ℂ → ℂ) (HF : CcontC F) (HFp : CcontC Fp)
    (HFhol : ∀ z, HasDerivAt F (Fp z) z) (Hpcont : PCont Fp) (R : ℝ) (hR : 0 < R)
    (Hpf : Ccont fun u => F (arc R u) * (arc R u)⁻¹ * arc' R u) :
    pathint (arc R) (arc' R) (fun z => F z * z⁻¹) 0 (2 * Real.pi) = ⟨0, 2 * Real.pi⟩ * F 0 :=
  cauchy_integral_formula HF HFp HFhol (fun r0 _ heps => arc_Fp_unif r0 Hpcont heps) R hR Hpf

/-- `cauchy_formula_full` in mathlib's notation: `∮ z in C(0, R), F z * z⁻¹ = 2πi F(0)`. -/
theorem cauchy_formula_full_circleIntegral {F : ℂ → ℂ} (hF : Differentiable ℂ F) (R : ℝ)
    (hR : 0 < R) : (∮ z in C(0, R), F z * z⁻¹) = 2 * Real.pi * I * F 0 :=
  cauchy_integral_formula_circleIntegral hF R hR

end TDLean.Spectral.CUnifCont
