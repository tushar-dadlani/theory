/-
  TDLean.Spectral.ZetaEncloseS

  ORACLE: spectral-theory/ZetaEncloseS.v

  WHAT THE ROCQ FILE PROVES. `ZetaEnclose`'s interval evaluator for `ζ`, moved from the
  critical line to any line `Re s = σ` (`σ = sq` rational), with `s = lineC σ t = σ + t i`
  (`ZetaLineS`):
  * the head term `1/(s − 1)` in exact rationals: `Dq = (1 − σ)² + t²`, `uqs = (1 − σ)/Dq`,
    `vqs = t/Dq` (`Q2R_Dq`, `Dq_ne0`, `Q2R_uqs`, `Q2R_vqs`);
  * the four components of `x^{−s}` and `x^{1−s}/(1 − s)` from an enclosure of `ln x`
    (`IquadS`, `QuadOKS`, `IquadS_sound`), the trapezoid term (`mktermS_sound`), the
    linear-cost partial sum (`ISum2S`, `ISum2S_sound`) and the enclosure (`IzetaS`,
    `IzetaS_sound`): if `IzetaS` returns `some (zr, zi)` and `Bq` bounds the tail, then
    `Re ζ(σ + it) ∈ zr`, `Im ζ(σ + it) ∈ zi` (Rocq's `zetaC`, for `σ > 0`, `s ≠ 1`);
  * the tail bound, uniform in `σ ≥ ½`: `Kh(s)(M+1)^{−σ}/(M+1) ≤ (σ+t)(σ+1+t) r/(6(M+1))`
    when `r²(M+1) ≥ 1`, `t ≥ 0` (`Cmod_line_le`, `Cmod_line1_le`, `tail_le_S`).
  All 11 Rocq results and the 7 definitions are ported with their names.

  WHAT IS NOT PROVED (in Rocq). As in `ZetaEnclose`, nothing is evaluated: every result is
  "if the evaluator returns an interval, the interval is correct". Nothing about zeros.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `zetaC = TDLean.Zeta.zetaCont` (`CZeta.zetaC_eq_zetaCont`), so `IzetaS_sound_zetaCont`
    encloses the repository's continued `ζ(σ + it)`, the tail hypothesis discharged by
    `tail_le_S` (`σ ≥ ½`, `t ≥ 0`, `r²(M+1) ≥ 1`).
  * Non-vacuity, kernel-evaluated (`decide +kernel`): `zetaCont_two_enclosure`,
    `1.60 ≤ Re ζ(2) ≤ 1.69` (`ζ(2) = π²/6 = 1.6449…`), off the critical line.

  FINDINGS. All true as stated, none vacuous. The hypotheses `0 < Dts σ t` of `Q2R_uqs`,
  `Q2R_vqs`, `IquadS_sound`, `ISum2S_sound`, `IzetaS_sound` are not needed in Lean (casts of
  `ℚ` division are exact, `0⁻¹ = 0`, `ZetaLineS.Re_GC_line'`); they are kept for fidelity.
  `tail_le_S` is loose by the factor `(M+1)^{σ−½}` for `σ > ½`, as the Rocq header says.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CSeries
import TDLean.Spectral.CZetaTerm
import TDLean.Spectral.CZeta
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.IntervalArith
import TDLean.Spectral.IntervalArithFun
import TDLean.Spectral.IntervalCos
import TDLean.Spectral.IntervalLn
import TDLean.Spectral.IntervalGint
import TDLean.Spectral.IntervalAtan
import TDLean.Spectral.IntervalTrig
import TDLean.Spectral.IntervalLnSeries
import TDLean.Spectral.LnSeries
import TDLean.Spectral.CertifiedPi
import TDLean.Spectral.ZetaCrit
import TDLean.Spectral.ZetaTrap
import TDLean.Spectral.ZetaEM
import TDLean.Spectral.ZetaEnclose
import TDLean.Spectral.ZetaLineS

namespace TDLean.Spectral.ZetaEncloseS

open Complex
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.IntervalArithFun (Iround Iround_sound)
open TDLean.Spectral.IntervalGint (Iexp_itvc Iexp_itvc_sound)
open TDLean.Spectral.CZetaTerm (gC GC)
open TDLean.Spectral.ZetaTrap (htermC)
open TDLean.Spectral.ZetaEM (Kh Kh_nonneg Hsum htermC_tail zetaC_trapezoid)
open TDLean.Spectral.CSeries (Cpsum)
open TDLean.Spectral.CZeta (zetaC)
open TDLean.Spectral.CoqReals (ln ln_of_pos Rpower)
open TDLean.Spectral.ZetaEnclose (Icos_itvc Isin_itvc Icos_itvc_sound Isin_itvc_sound mkterm
  Lnext Lnext_sound Re_htermC Im_htermC Q2R_phalf inv_sqrt_le)
open TDLean.Spectral.ZetaLineS (lineC Dts Re_gC_line Im_gC_line Re_GC_line' Im_GC_line'
  Re_Cinv_line' Im_Cinv_line')

/-! ## The head term `1/(s − 1)` in exact rationals -/

/-- ORACLE (definition): spectral-theory/ZetaEncloseS.v : Dq. `(1 − σ)² + t²`. -/
def Dq (sq tq : ℚ) : ℚ := (1 - sq) * (1 - sq) + tq * tq

/-- ORACLE (definition): spectral-theory/ZetaEncloseS.v : uqs. `(1 − σ)/Dq`. -/
def uqs (sq tq : ℚ) : ℚ := (1 - sq) / Dq sq tq

/-- ORACLE (definition): spectral-theory/ZetaEncloseS.v : vqs. `t/Dq`. -/
def vqs (sq tq : ℚ) : ℚ := tq / Dq sq tq

/-- ORACLE: spectral-theory/ZetaEncloseS.v : Q2R_Dq. -/
theorem Q2R_Dq (sq tq : ℚ) : ((Dq sq tq : ℚ) : ℝ) = Dts (sq : ℝ) (tq : ℝ) := by
  simp only [Dq, Dts]; push_cast; ring

/-- ORACLE: spectral-theory/ZetaEncloseS.v : Dq_ne0. -/
theorem Dq_ne0 (sq tq : ℚ) (HD : 0 < Dts (sq : ℝ) (tq : ℝ)) : Dq sq tq ≠ 0 := by
  intro h
  have := Q2R_Dq sq tq
  rw [h, Rat.cast_zero] at this
  linarith

/-- ORACLE: spectral-theory/ZetaEncloseS.v : Q2R_uqs. (`HD` unused: `ℚ`-division casts
exactly.) -/
theorem Q2R_uqs (sq tq : ℚ) (_HD : 0 < Dts (sq : ℝ) (tq : ℝ)) :
    ((uqs sq tq : ℚ) : ℝ) = (1 - (sq : ℝ)) / Dts (sq : ℝ) (tq : ℝ) := by
  rw [uqs, Rat.cast_div, Q2R_Dq]; push_cast; ring

/-- ORACLE: spectral-theory/ZetaEncloseS.v : Q2R_vqs. (`HD` unused.) -/
theorem Q2R_vqs (sq tq : ℚ) (_HD : 0 < Dts (sq : ℝ) (tq : ℝ)) :
    ((vqs sq tq : ℚ) : ℝ) = (tq : ℝ) / Dts (sq : ℝ) (tq : ℝ) := by
  rw [vqs, Rat.cast_div, Q2R_Dq]

/-! ## The four components at one point -/

/-- ORACLE (definition): spectral-theory/ZetaEncloseS.v : IquadS.
`Iquad'` with `−½ ↦ −σ` and `½ ↦ 1 − σ`. -/
def IquadS (p m pr pc mc nc : ℕ) (sq tq : ℚ) (L : Itv) : Option (Itv × Itv × Itv × Itv) :=
  match Iexp_itvc p m (Iround pr (Imul (Iconst (-sq)) L)),
      Iexp_itvc p m (Iround pr (Imul (Iconst (1 - sq)) L)),
      Icos_itvc pc mc nc (Iround pr (Imul (Iconst tq) L)),
      Isin_itvc pc mc nc (Iround pr (Imul (Iconst tq) L)) with
  | some P, some Qv, some A, some Sv =>
      some (Imul P A, Ineg (Imul P Sv),
        Imul Qv (Iadd (Imul A (Iconst (uqs sq tq))) (Imul Sv (Iconst (vqs sq tq)))),
        Imul Qv (Isub (Imul A (Iconst (vqs sq tq))) (Imul Sv (Iconst (uqs sq tq)))))
  | _, _, _, _ => none

/-- ORACLE (definition): spectral-theory/ZetaEncloseS.v : QuadOKS. -/
def QuadOKS (sq tq : ℚ) (x : ℝ) (q : Itv × Itv × Itv × Itv) : Prop :=
  Icontains q.1 (gC (lineC sq tq) x).re ∧ Icontains q.2.1 (gC (lineC sq tq) x).im
    ∧ Icontains q.2.2.1 (GC (lineC sq tq) x).re ∧ Icontains q.2.2.2 (GC (lineC sq tq) x).im

/-- ORACLE: spectral-theory/ZetaEncloseS.v : IquadS_sound. -/
theorem IquadS_sound (p m pr pc mc nc : ℕ) (sq tq : ℚ) (L : Itv) (x : ℝ)
    (q : Itv × Itv × Itv × Itv) (HD : 0 < Dts (sq : ℝ) (tq : ℝ)) (HL : Icontains L (ln x))
    (H : IquadS p m pr pc mc nc sq tq L = some q) : QuadOKS sq tq x q := by
  have HAR : Icontains (Iround pr (Imul (Iconst tq) L)) ((tq : ℝ) * ln x) :=
    Iround_sound _ _ _ (Imul_sound _ _ _ _ (Iconst_sound _) HL)
  have Hm : Icontains (Iround pr (Imul (Iconst (-sq)) L)) (-(sq : ℝ) * ln x) := by
    have := Iround_sound pr _ _ (Imul_sound _ _ _ _ (Iconst_sound (-sq)) HL)
    push_cast at this; exact this
  have Hp : Icontains (Iround pr (Imul (Iconst (1 - sq)) L)) ((1 - (sq : ℝ)) * ln x) := by
    have := Iround_sound pr _ _ (Imul_sound _ _ _ _ (Iconst_sound (1 - sq)) HL)
    push_cast at this; exact this
  unfold IquadS at H
  split at H
  · rename_i P Qv A Sv hP hQ hA hS
    cases H
    have HPc := Iexp_itvc_sound _ _ _ _ _ hP Hm
    have HQc := Iexp_itvc_sound _ _ _ _ _ hQ Hp
    have HAc := Icos_itvc_sound _ _ _ _ _ _ HAR hA
    have HSc := Isin_itvc_sound _ _ _ _ _ _ HAR hS
    have Hu := Iconst_sound (uqs sq tq)
    have Hv := Iconst_sound (vqs sq tq)
    rw [Q2R_uqs sq tq HD] at Hu
    rw [Q2R_vqs sq tq HD] at Hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Re_gC_line]; exact Imul_sound _ _ _ _ HPc HAc
    · rw [Im_gC_line]; exact Ineg_sound _ _ (Imul_sound _ _ _ _ HPc HSc)
    · rw [Re_GC_line']
      exact Imul_sound _ _ _ _ HQc
        (Iadd_sound _ _ _ _ (Imul_sound _ _ _ _ HAc Hu) (Imul_sound _ _ _ _ HSc Hv))
    · rw [Im_GC_line']
      exact Imul_sound _ _ _ _ HQc
        (Isub_sound _ _ _ _ (Imul_sound _ _ _ _ HAc Hv) (Imul_sound _ _ _ _ HSc Hu))
  · cases H

/-- ORACLE: spectral-theory/ZetaEncloseS.v : mktermS_sound.
`mkterm` is `σ`-free; only its soundness statement mentions the line. -/
theorem mktermS_sound (sq tq : ℚ) (n : ℕ) (qa qb : Itv × Itv × Itv × Itv) (tr ti : Itv)
    (Ha : QuadOKS sq tq ((n + 1 : ℕ) : ℝ) qa) (Hb : QuadOKS sq tq ((n + 2 : ℕ) : ℝ) qb)
    (H : mkterm qa qb = (tr, ti)) :
    Icontains tr (htermC (lineC sq tq) n).re ∧ Icontains ti (htermC (lineC sq tq) n).im := by
  obtain ⟨A1, A2, A3, A4⟩ := Ha
  obtain ⟨B1, B2, B3, B4⟩ := Hb
  push_cast at A1 A2 A3 A4 B1 B2 B3 B4
  simp only [mkterm, Prod.mk.injEq] at H
  obtain ⟨rfl, rfl⟩ := H
  have h2 := Iconst_sound (1 / 2)
  rw [Q2R_phalf] at h2
  refine ⟨?_, ?_⟩
  · rw [Re_htermC]
    exact Isub_sound _ _ _ _ (Imul_sound _ _ _ _ h2 (Iadd_sound _ _ _ _ A1 B1))
      (Isub_sound _ _ _ _ B3 A3)
  · rw [Im_htermC]
    exact Isub_sound _ _ _ _ (Imul_sound _ _ _ _ h2 (Iadd_sound _ _ _ _ A2 B2))
      (Isub_sound _ _ _ _ B4 A4)

/-! ## The linear-cost sum -/

/-- ORACLE (definition): spectral-theory/ZetaEncloseS.v : ISum2S. `ISum2` with `σ` threaded
through. -/
def ISum2S (p m pl pr pc mc nc K : ℕ) (sq tq : ℚ) :
    ℕ → Option (Itv × Itv × Itv × (Itv × Itv × Itv × Itv))
  | 0 =>
      match IquadS p m pr pc mc nc sq tq (Iconst 0),
          IquadS p m pr pc mc nc sq tq (Lnext pl K 1 (Iconst 0)) with
      | some q1, some q2 =>
          some ((mkterm q1 q2).1, (mkterm q1 q2).2, Lnext pl K 1 (Iconst 0), q2)
      | _, _ => none
  | k + 1 =>
      match ISum2S p m pl pr pc mc nc K sq tq k with
      | some (r, i, Lb, qb) =>
          match IquadS p m pr pc mc nc sq tq (Lnext pl K (k + 2) Lb) with
          | some qc =>
              some (Iround pr (Iadd r (mkterm qb qc).1), Iround pr (Iadd i (mkterm qb qc).2),
                Lnext pl K (k + 2) Lb, qc)
          | none => none
      | none => none

/-- ORACLE: spectral-theory/ZetaEncloseS.v : ISum2S_sound. -/
theorem ISum2S_sound (p m pl pr pc mc nc K : ℕ) (sq tq : ℚ) (M : ℕ) (r i Lb : Itv)
    (qb : Itv × Itv × Itv × Itv) (HD : 0 < Dts (sq : ℝ) (tq : ℝ))
    (H : ISum2S p m pl pr pc mc nc K sq tq M = some (r, i, Lb, qb)) :
    Icontains r (Cpsum (htermC (lineC sq tq)) M).re
      ∧ Icontains i (Cpsum (htermC (lineC sq tq)) M).im
      ∧ Icontains Lb (Real.log ((M + 2 : ℕ) : ℝ)) ∧ QuadOKS sq tq ((M + 2 : ℕ) : ℝ) qb := by
  induction M generalizing r i Lb qb with
  | zero =>
    simp only [ISum2S] at H
    split at H
    · rename_i q1 q2 h1 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at H
      obtain ⟨rfl, rfl, rfl, rfl⟩ := H
      have HL1 : Icontains (Iconst 0) (ln ((0 + 1 : ℕ) : ℝ)) := by
        simpa [ln_of_pos] using Iconst_sound 0
      have HL2 : Icontains (Lnext pl K 1 (Iconst 0)) (Real.log ((0 + 2 : ℕ) : ℝ)) := by
        have := Lnext_sound pl K 1 (Iconst 0) le_rfl (by simpa using Iconst_sound 0)
        simpa using this
      have Q1 := IquadS_sound _ _ _ _ _ _ _ _ _ _ _ HD HL1 h1
      have Q2 := IquadS_sound _ _ _ _ _ _ _ _ _ ((0 + 2 : ℕ) : ℝ) _ HD
        (by rw [ln_of_pos (by positivity)]; exact HL2) h2
      obtain ⟨T1, T2⟩ := mktermS_sound sq tq 0 q1 q2 _ _ Q1 Q2 rfl
      exact ⟨T1, T2, HL2, Q2⟩
    · cases H
  | succ M ih =>
    simp only [ISum2S] at H
    split at H
    · rename_i r0 i0 Lb0 qb0 hs
      split at H
      · rename_i qc hc
        simp only [Option.some.injEq, Prod.mk.injEq] at H
        obtain ⟨rfl, rfl, rfl, rfl⟩ := H
        obtain ⟨S1, S2, S3, S4⟩ := ih r0 i0 Lb0 qb0 hs
        have HLc : Icontains (Lnext pl K (M + 2) Lb0) (Real.log ((M + 1 + 2 : ℕ) : ℝ)) := by
          have := Lnext_sound pl K (M + 2) Lb0 (by omega) S3
          convert this using 3
        have Qc := IquadS_sound _ _ _ _ _ _ _ _ _ ((M + 1 + 2 : ℕ) : ℝ) _ HD
          (by rw [ln_of_pos (by positivity)]; exact HLc) hc
        obtain ⟨T1, T2⟩ := mktermS_sound sq tq (M + 1) qb0 qc _ _ S4 Qc rfl
        simp only [Cpsum, add_re, add_im]
        exact ⟨Iround_sound _ _ _ (Iadd_sound _ _ _ _ S1 T1),
          Iround_sound _ _ _ (Iadd_sound _ _ _ _ S2 T2), HLc, Qc⟩
      · cases H
    · cases H

/-! ## The enclosure -/

/-- ORACLE (definition): spectral-theory/ZetaEncloseS.v : IzetaS. -/
def IzetaS (p m pl pr pc mc nc K : ℕ) (sq tq : ℚ) (M : ℕ) (Bq : ℚ) : Option (Itv × Itv) :=
  match ISum2S p m pl pr pc mc nc K sq tq M with
  | some (sr, si, _, _) =>
      some (Iadd (Iadd (Iconst (-uqs sq tq)) (Iconst (1 / 2))) (Iadd sr ⟨-Bq, Bq⟩),
        Iadd (Iconst (-vqs sq tq)) (Iadd si ⟨-Bq, Bq⟩))
  | none => none

/-- ORACLE: spectral-theory/ZetaEncloseS.v : IzetaS_sound.
If `IzetaS` returns `(zr, zi)` and `Bq` bounds the tail, `Re ζ(σ + it) ∈ zr`, `Im ∈ zi`. -/
theorem IzetaS_sound (p m pl pr pc mc nc K : ℕ) (sq tq : ℚ) (M : ℕ) (Bq : ℚ) (zr zi : Itv)
    (H0 : 0 < (lineC sq tq).re) (H1 : 1 - lineC sq tq ≠ 0) (HD : 0 < Dts (sq : ℝ) (tq : ℝ))
    (HB : Kh (lineC sq tq) * Rpower ((M : ℝ) + 1) (-(lineC sq tq).re) / ((M : ℝ) + 1) ≤ Bq)
    (H : IzetaS p m pl pr pc mc nc K sq tq M Bq = some (zr, zi)) :
    Icontains zr (zetaC (lineC sq tq) H0 H1).re ∧ Icontains zi (zetaC (lineC sq tq) H0 H1).im := by
  unfold IzetaS at H
  split at H
  · rename_i sr si _ _ hs
    cases H
    obtain ⟨S1, S2, -, -⟩ := ISum2S_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD hs
    set s := lineC (sq : ℝ) (tq : ℝ)
    set Ps := Cpsum (htermC s) M
    set Hs := Hsum s H0 H1
    have Htail : ‖Hs - Ps‖ ≤ Bq := (htermC_tail s H0 H1 M).trans HB
    have HTr : Icontains ⟨-Bq, Bq⟩ (Hs - Ps).re := by
      have := (abs_re_le_norm (Hs - Ps)).trans Htail
      rw [abs_le] at this
      exact ⟨by push_cast; linarith, this.2⟩
    have HTi : Icontains ⟨-Bq, Bq⟩ (Hs - Ps).im := by
      have := (abs_im_le_norm (Hs - Ps)).trans Htail
      rw [abs_le] at this
      exact ⟨by push_cast; linarith, this.2⟩
    rw [zetaC_trapezoid s H0 H1]
    have Hu := Iconst_sound (-uqs sq tq)
    have Hv := Iconst_sound (-vqs sq tq)
    have Hh := Iconst_sound (1 / 2)
    rw [Rat.cast_neg, Q2R_uqs sq tq HD] at Hu
    rw [Rat.cast_neg, Q2R_vqs sq tq HD] at Hv
    rw [Q2R_phalf] at Hh
    refine ⟨?_, ?_⟩
    · have e : ((s - 1)⁻¹ + ((2⁻¹ : ℝ) : ℂ) + Hs).re
          = (-((1 - (sq : ℝ)) / Dts sq tq) + 2⁻¹) + (Ps.re + (Hs - Ps).re) := by
        simp only [add_re, sub_re, ofReal_re, s, Re_Cinv_line']; ring
      rw [e]
      exact Iadd_sound _ _ _ _ (Iadd_sound _ _ _ _ Hu Hh) (Iadd_sound _ _ _ _ S1 HTr)
    · have e : ((s - 1)⁻¹ + ((2⁻¹ : ℝ) : ℂ) + Hs).im
          = -((tq : ℝ) / Dts sq tq) + (Ps.im + (Hs - Ps).im) := by
        simp only [add_im, sub_im, ofReal_im, s, Im_Cinv_line']; ring
      rw [e]
      exact Iadd_sound _ _ _ _ Hv (Iadd_sound _ _ _ _ S2 HTi)
  · cases H

/-! ## The tail bound, uniform in `σ ≥ ½` -/

/-- ORACLE: spectral-theory/ZetaEncloseS.v : Cmod_line_le. `|σ + t i| ≤ σ + t`. -/
theorem Cmod_line_le (sg t : ℝ) (Hs : 0 ≤ sg) (Ht : 0 ≤ t) : ‖lineC sg t‖ ≤ sg + t := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp [lineC, abs_of_nonneg Hs, abs_of_nonneg Ht]

/-- ORACLE: spectral-theory/ZetaEncloseS.v : Cmod_line1_le. `|σ + 1 + t i| ≤ σ + 1 + t`. -/
theorem Cmod_line1_le (sg t : ℝ) (Hs : 0 ≤ sg) (Ht : 0 ≤ t) :
    ‖lineC sg t + 1‖ ≤ sg + 1 + t := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp only [add_re, add_im, one_re, one_im, lineC, add_zero, abs_of_nonneg Ht]
  rw [abs_of_nonneg (by linarith)]

/-- ORACLE: spectral-theory/ZetaEncloseS.v : tail_le_S.
For `σ ≥ ½`, `t ≥ 0`, `r > 0`, `r²(M+1) ≥ 1`:
`Kh(σ + it)(M+1)^{−σ}/(M+1) ≤ (σ + t)(σ + 1 + t) r/(6(M+1))`. -/
theorem tail_le_S (sg t : ℝ) (M : ℕ) (r : ℝ) (Hsg : 2⁻¹ ≤ sg) (Ht : 0 ≤ t) (Hr : 0 < r)
    (H : 1 ≤ r ^ 2 * ((M : ℝ) + 1)) :
    Kh (lineC sg t) * Rpower ((M : ℝ) + 1) (-sg) / ((M : ℝ) + 1)
      ≤ 6⁻¹ * ((sg + t) * (sg + 1 + t)) * r / ((M : ℝ) + 1) := by
  have HN : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have HN1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) M; linarith
  have Hmono : Rpower ((M : ℝ) + 1) (-sg) ≤ Rpower ((M : ℝ) + 1) (-2⁻¹) := by
    rw [CoqReals.Rpower_eq_rpow HN, CoqReals.Rpower_eq_rpow HN]
    exact Real.rpow_le_rpow_of_exponent_le HN1 (by linarith)
  have Hp : Rpower ((M : ℝ) + 1) (-2⁻¹) = (Real.sqrt ((M : ℝ) + 1))⁻¹ := by
    rw [CoqReals.Rpower_eq_rpow HN, Real.sqrt_eq_rpow, ← Real.rpow_neg HN.le]
    norm_num
  rw [Hp] at Hmono
  have Hsq := inv_sqrt_le _ r HN Hr H
  have Hpos : 0 ≤ Rpower ((M : ℝ) + 1) (-sg) := (Real.exp_pos _).le
  have HK : Kh (lineC sg t) ≤ 6⁻¹ * ((sg + t) * (sg + 1 + t)) := by
    unfold Kh
    have C1 := Cmod_line_le sg t (by linarith) Ht
    have C2 := Cmod_line1_le sg t (by linarith) Ht
    have := mul_le_mul C1 C2 (norm_nonneg _) (by linarith)
    linarith
  have HK0 := Kh_nonneg (lineC sg t)
  apply div_le_div_of_nonneg_right _ HN.le
  exact mul_le_mul HK (Hmono.trans Hsq) Hpos (by positivity)

/-! ## Beyond Rocq: the repository's `ζ` -/

/-- `IzetaS_sound` for the repository's continued `ζ` (`TDLean.Zeta.zetaCont`) at
`s = σ + it`, `σ ≥ ½`, `t ≥ 0`, `s ≠ 1`, with the tail hypothesis discharged by `tail_le_S`. -/
theorem IzetaS_sound_zetaCont (p m pl pr pc mc nc K : ℕ) (sq tq : ℚ) (M : ℕ) (Bq : ℚ)
    (zr zi : Itv) (r : ℝ) (Hsg : 2⁻¹ ≤ (sq : ℝ)) (Ht : 0 ≤ (tq : ℝ))
    (HD : 0 < Dts (sq : ℝ) (tq : ℝ)) (Hr : 0 < r) (Hr2 : 1 ≤ r ^ 2 * ((M : ℝ) + 1))
    (HB : 6⁻¹ * (((sq : ℝ) + tq) * ((sq : ℝ) + 1 + tq)) * r / ((M : ℝ) + 1) ≤ Bq)
    (H : IzetaS p m pl pr pc mc nc K sq tq M Bq = some (zr, zi)) :
    Icontains zr (TDLean.Zeta.zetaCont ((sq : ℝ) + (tq : ℝ) * I)).re
      ∧ Icontains zi (TDLean.Zeta.zetaCont ((sq : ℝ) + (tq : ℝ) * I)).im := by
  have H0 : 0 < (lineC sq tq).re := by simp only [lineC]; linarith
  have H1 : 1 - lineC sq tq ≠ 0 := by
    have := (ZetaLineS.Dts_pos_iff_ne_one _ _).1 HD
    exact sub_ne_zero.2 (Ne.symm this)
  have h := IzetaS_sound p m pl pr pc mc nc K sq tq M Bq zr zi H0 H1 HD
    ((tail_le_S _ _ M r Hsg Ht Hr Hr2).trans HB) H
  rwa [CZeta.zetaC_eq_zetaCont, ZetaLineS.lineC_eq] at h

/-- The evaluator's verdict at `s = 2`, `M = 8`, tail `1/25` (a `Bool`, run in the kernel). -/
def zeta_two_check : Bool :=
  match IzetaS 80 28 60 40 60 8 5 8 2 0 8 (1 / 25) with
  | some (zr, _) => decide (8 / 5 ≤ zr.ilo) && decide (zr.ihi ≤ 169 / 100)
  | none => false

/-- **Non-vacuity, kernel-evaluated** (`decide +kernel`, no `native_decide`), off the critical
line: `1.60 ≤ Re ζ(2) ≤ 1.69` for the repository's continued `ζ` (`ζ(2) = π²/6 = 1.6449…`). -/
theorem zetaCont_two_enclosure :
    (8 / 5 : ℝ) ≤ (TDLean.Zeta.zetaCont 2).re ∧ (TDLean.Zeta.zetaCont 2).re ≤ 169 / 100 := by
  have hc : zeta_two_check = true := by decide +kernel
  unfold zeta_two_check at hc
  split at hc
  · rename_i zr zi hz
    have h := (IzetaS_sound_zetaCont 80 28 60 40 60 8 5 8 2 0 8 (1 / 25) zr zi (1 / 3)
      (by norm_num) (by simp) (by simp [Dts]; norm_num) (by norm_num) (by norm_num)
      (by norm_num) hz).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have h1 : ((8 / 5 : ℚ) : ℝ) ≤ (zr.ilo : ℝ) := by exact_mod_cast hc.1
    have h2 : (zr.ihi : ℝ) ≤ ((169 / 100 : ℚ) : ℝ) := by exact_mod_cast hc.2
    have e : ((((2 : ℚ) : ℝ) : ℂ) + (((0 : ℚ) : ℝ) : ℂ) * I) = 2 := by push_cast; ring
    rw [e] at h
    push_cast at h1 h2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · cases hc

end TDLean.Spectral.ZetaEncloseS
