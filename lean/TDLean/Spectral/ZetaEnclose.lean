/-
  TDLean.Spectral.ZetaEnclose

  ORACLE: spectral-theory/ZetaEnclose.v

  WHAT THE ROCQ FILE PROVES. Soundness of an interval evaluator for `ζ(½ + it)`, `t` rational,
  from the trapezoid representation `ζ(s) = 1/(s−1) + ½ + Σ_{n≤M} htermC s n + E`,
  `|E| ≤ Kh(s)(M+1)^{−Re s}/(M+1)` (`ZetaEM.zetaC_trapezoid`, `htermC_tail`):
  * guarded interval `cos`/`sin` (`Icos_itvc_sound`, `Isin_itvc_sound`);
  * `uq`, `vq` (`Q2R_uq`, `Q2R_vq`: `½/D`, `t/D`, `D = ¼ + t²`), the four real components of
    `n^{−s}` and `n^{1−s}/(1−s)` (`Iquad_sound`, `Iquad'_sound`), the trapezoid term
    (`Re_htermC`, `Im_htermC`, `IH_sound`, `mkterm_sound`), the truncated sum (`ISum_sound`, and
    the linear-cost `ISum2_sound` threading `log n` via `Lnext_sound`), the head `1/(s−1)`
    (`Re_Cinv_crit`, `Im_Cinv_crit`), and the final enclosures `Izeta_sound`, `Izeta2_sound`:
    if the evaluator returns `some (zr, zi)` and `Bq` bounds the tail, then
    `Re ζ(½ + it) ∈ zr`, `Im ζ(½ + it) ∈ zi`;
  * the tail bound by rational arithmetic (`Cmod_crit_le`, `Cmod_crit1_le`, `inv_sqrt_le`,
    `tail_le`).
  All 23 Rocq results and the 14 definitions are ported with their names.

  WHAT IS NOT PROVED (in Rocq). The Rocq file evaluates nothing: there is no concrete enclosure of any
  `ζ(½ + it)` value, and nothing about zeros. Every result is "if the evaluator returns an
  interval, the interval is correct". The header's "a certified interval for zeta on the
  critical line" is the soundness theorem, not a computed interval.

  TRANSCRIPTION. Rocq's `Q`/`Q2R` are `ℚ`/the cast; `INR (S n)` is `((n + 1 : ℕ) : ℝ)`;
  `mkI a b` is `⟨a, b⟩ : Itv`; `Qopp` is `-`; Rocq's `ln` is `CoqReals.ln` where the argument
  may be arbitrary (`Iquad'_sound`) and `Real.log` at positive integers.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq). `zetaC = TDLean.Zeta.zetaCont`
  (`CZeta.zetaC_eq_zetaCont`), so `Izeta2_sound_zetaCont` encloses `Re/Im` of the repository's
  continued `ζ(½ + it)`. Non-vacuity, kernel-evaluated: `zetaCont_half_enclosure`,
  `−1.47 ≤ ζ(½) ≤ −1.45` (`decide +kernel` on `Izeta2` at `t = 0`, `M = 8`).
  `Isin_itvc_sound`/`Icos_itvc_sound` hold without the guard
  (`IntervalTrig.Icos_itv_sound'`); the guards only decide `some`/`none`.

  FINDINGS. All true as stated; none vacuous (soundness theorems over an executable evaluator).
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

namespace TDLean.Spectral.ZetaEnclose

open Complex
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.IntervalArithFun (Iround Iround_sound Qp2)
open TDLean.Spectral.IntervalTrig (Imid Icos_itv Isin_itv Icos_itv_sound' Isin_itv_sound')
open TDLean.Spectral.IntervalAtan (Ihalfpi)
open TDLean.Spectral.IntervalGint (inrangec Iexp_itvc Iexp_itvc_sound)
open TDLean.Spectral.IntervalLnSeries (Ilntab Ilntab_sound Ilnstep Ilnstep_sound)
open TDLean.Spectral.CoherenceSingularity (crit crit_eq)
open TDLean.Spectral.CZetaTerm (gC GC)
open TDLean.Spectral.ZetaCrit (Dt Dt_pos Re_gC_crit Im_gC_crit Re_GC_crit Im_GC_crit)
open TDLean.Spectral.ZetaTrap (htermC)
open TDLean.Spectral.ZetaEM (Kh Kh_nonneg Hsum htermC_tail zetaC_trapezoid)
open TDLean.Spectral.CSeries (Cpsum)
open TDLean.Spectral.CZeta (zetaC)
open TDLean.Spectral.CoqReals (ln ln_of_pos Rpower)

/-! ## Guarded interval trigonometry -/

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : Icos_itvc. -/
def Icos_itvc (p m n : ℕ) (j : Itv) : Option Itv :=
  if inrangec m (Imid j) then some (Icos_itv p m n j) else none

/-- ORACLE: spectral-theory/ZetaEnclose.v : Icos_itvc_sound. (The guard is not needed.) -/
theorem Icos_itvc_sound (p m n : ℕ) (j i : Itv) (x : ℝ) (Hx : Icontains j x)
    (H : Icos_itvc p m n j = some i) : Icontains i (Real.cos x) := by
  unfold Icos_itvc at H
  split_ifs at H
  cases H
  exact Icos_itv_sound' p m n j x Hx

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : Isin_itvc. -/
def Isin_itvc (p m n : ℕ) (j : Itv) : Option Itv :=
  if inrangec m (Imid (Isub j Ihalfpi)) then some (Isin_itv p m n j) else none

/-- ORACLE: spectral-theory/ZetaEnclose.v : Isin_itvc_sound. (The guard is not needed.) -/
theorem Isin_itvc_sound (p m n : ℕ) (j i : Itv) (x : ℝ) (Hx : Icontains j x)
    (H : Isin_itvc p m n j = some i) : Icontains i (Real.sin x) := by
  unfold Isin_itvc at H
  split_ifs at H
  cases H
  exact Isin_itv_sound' p m n j x Hx

/-! ## The four components at one point -/

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : uq. `½ / (¼ + t²)`. -/
def uq (tq : ℚ) : ℚ := (1 / 2) / (1 / 4 + tq * tq)

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : vq. `t / (¼ + t²)`. -/
def vq (tq : ℚ) : ℚ := tq / (1 / 4 + tq * tq)

/-- ORACLE: spectral-theory/ZetaEnclose.v : Q2R_uq. -/
theorem Q2R_uq (tq : ℚ) : ((uq tq : ℚ) : ℝ) = 2⁻¹ / Dt (tq : ℝ) := by
  simp only [uq, Dt]; push_cast; ring

/-- ORACLE: spectral-theory/ZetaEnclose.v : Q2R_vq. -/
theorem Q2R_vq (tq : ℚ) : ((vq tq : ℚ) : ℝ) = (tq : ℝ) / Dt (tq : ℝ) := by
  simp only [vq, Dt]; push_cast; ring

/-- ORACLE: spectral-theory/ZetaEnclose.v : Q2R_mhalf. -/
theorem Q2R_mhalf : (((-1 / 2 : ℚ)) : ℝ) = -2⁻¹ := by push_cast; ring

/-- ORACLE: spectral-theory/ZetaEnclose.v : Q2R_phalf. -/
theorem Q2R_phalf : (((1 / 2 : ℚ)) : ℝ) = 2⁻¹ := by push_cast; ring

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : Iquad'. The four components from an
enclosure `L` of `ln x`. -/
def Iquad' (p m pr pc mc nc : ℕ) (tq : ℚ) (L : Itv) : Option (Itv × Itv × Itv × Itv) :=
  match Iexp_itvc p m (Iround pr (Imul (Iconst (-1 / 2)) L)),
      Iexp_itvc p m (Iround pr (Imul (Iconst (1 / 2)) L)),
      Icos_itvc pc mc nc (Iround pr (Imul (Iconst tq) L)),
      Isin_itvc pc mc nc (Iround pr (Imul (Iconst tq) L)) with
  | some P, some Qv, some A, some Sv =>
      some (Imul P A, Ineg (Imul P Sv),
        Imul Qv (Iadd (Imul A (Iconst (uq tq))) (Imul Sv (Iconst (vq tq)))),
        Imul Qv (Isub (Imul A (Iconst (vq tq))) (Imul Sv (Iconst (uq tq)))))
  | _, _, _, _ => none

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : Iquad. The four components at the
integer `j`, with `ln j` from `Ilntab`. -/
def Iquad (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (j : ℕ) : Option (Itv × Itv × Itv × Itv) :=
  match Iexp_itvc p m (Iround pr (Imul (Iconst (-1 / 2)) (Ilntab pl K j))),
      Iexp_itvc p m (Iround pr (Imul (Iconst (1 / 2)) (Ilntab pl K j))),
      Icos_itvc pc mc nc (Iround pr (Imul (Iconst tq) (Ilntab pl K j))),
      Isin_itvc pc mc nc (Iround pr (Imul (Iconst tq) (Ilntab pl K j))) with
  | some P, some Qv, some A, some Sv =>
      some (Imul P A, Ineg (Imul P Sv),
        Imul Qv (Iadd (Imul A (Iconst (uq tq))) (Imul Sv (Iconst (vq tq)))),
        Imul Qv (Isub (Imul A (Iconst (vq tq))) (Imul Sv (Iconst (uq tq)))))
  | _, _, _, _ => none

theorem Iquad_eq (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (j : ℕ) :
    Iquad p m pl pr pc mc nc K tq j = Iquad' p m pr pc mc nc tq (Ilntab pl K j) := rfl

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : QuadOK. -/
def QuadOK (tq : ℚ) (x : ℝ) (q : Itv × Itv × Itv × Itv) : Prop :=
  Icontains q.1 (gC (crit tq) x).re ∧ Icontains q.2.1 (gC (crit tq) x).im
    ∧ Icontains q.2.2.1 (GC (crit tq) x).re ∧ Icontains q.2.2.2 (GC (crit tq) x).im

/-- ORACLE: spectral-theory/ZetaEnclose.v : Iquad'_sound. -/
theorem Iquad'_sound (p m pr pc mc nc : ℕ) (tq : ℚ) (L : Itv) (x : ℝ)
    (q : Itv × Itv × Itv × Itv) (HL : Icontains L (ln x))
    (H : Iquad' p m pr pc mc nc tq L = some q) : QuadOK tq x q := by
  have HAR : Icontains (Iround pr (Imul (Iconst tq) L)) ((tq : ℝ) * ln x) :=
    Iround_sound _ _ _ (Imul_sound _ _ _ _ (Iconst_sound _) HL)
  have Hm : Icontains (Iround pr (Imul (Iconst (-1 / 2)) L)) (-2⁻¹ * ln x) := by
    rw [← Q2R_mhalf]; exact Iround_sound _ _ _ (Imul_sound _ _ _ _ (Iconst_sound _) HL)
  have Hp : Icontains (Iround pr (Imul (Iconst (1 / 2)) L)) (2⁻¹ * ln x) := by
    rw [← Q2R_phalf]; exact Iround_sound _ _ _ (Imul_sound _ _ _ _ (Iconst_sound _) HL)
  unfold Iquad' at H
  split at H
  · rename_i P Qv A Sv hP hQ hA hS
    cases H
    have HPc := Iexp_itvc_sound _ _ _ _ _ hP Hm
    have HQc := Iexp_itvc_sound _ _ _ _ _ hQ Hp
    have HAc := Icos_itvc_sound _ _ _ _ _ _ HAR hA
    have HSc := Isin_itvc_sound _ _ _ _ _ _ HAR hS
    have Hu := Iconst_sound (uq tq)
    have Hv := Iconst_sound (vq tq)
    rw [Q2R_uq] at Hu
    rw [Q2R_vq] at Hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Re_gC_crit]; exact Imul_sound _ _ _ _ HPc HAc
    · rw [Im_gC_crit]; exact Ineg_sound _ _ (Imul_sound _ _ _ _ HPc HSc)
    · rw [Re_GC_crit]
      exact Imul_sound _ _ _ _ HQc
        (Iadd_sound _ _ _ _ (Imul_sound _ _ _ _ HAc Hu) (Imul_sound _ _ _ _ HSc Hv))
    · rw [Im_GC_crit]
      exact Imul_sound _ _ _ _ HQc
        (Isub_sound _ _ _ _ (Imul_sound _ _ _ _ HAc Hv) (Imul_sound _ _ _ _ HSc Hu))
  · cases H

/-- ORACLE: spectral-theory/ZetaEnclose.v : Iquad_sound. -/
theorem Iquad_sound (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (j : ℕ) (rg ig rG iG : Itv)
    (Hj : 1 ≤ j) (H : Iquad p m pl pr pc mc nc K tq j = some (rg, ig, rG, iG)) :
    Icontains rg (gC (crit tq) j).re ∧ Icontains ig (gC (crit tq) j).im
      ∧ Icontains rG (GC (crit tq) j).re ∧ Icontains iG (GC (crit tq) j).im := by
  have hj : (0 : ℝ) < j := by exact_mod_cast Hj
  have HL : Icontains (Ilntab pl K j) (ln (j : ℝ)) := by
    rw [ln_of_pos hj]; exact Ilntab_sound pl K j Hj
  exact Iquad'_sound _ _ _ _ _ _ _ _ _ _ HL H

/-! ## The trapezoid term -/

/-- ORACLE: spectral-theory/ZetaEnclose.v : Re_htermC. -/
theorem Re_htermC (s : ℂ) (n : ℕ) :
    (htermC s n).re = 2⁻¹ * ((gC s ((n : ℝ) + 1)).re + (gC s ((n : ℝ) + 2)).re)
      - ((GC s ((n : ℝ) + 2)).re - (GC s ((n : ℝ) + 1)).re) := by
  simp [htermC]

/-- ORACLE: spectral-theory/ZetaEnclose.v : Im_htermC. -/
theorem Im_htermC (s : ℂ) (n : ℕ) :
    (htermC s n).im = 2⁻¹ * ((gC s ((n : ℝ) + 1)).im + (gC s ((n : ℝ) + 2)).im)
      - ((GC s ((n : ℝ) + 2)).im - (GC s ((n : ℝ) + 1)).im) := by
  simp [htermC]

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : mkterm. -/
def mkterm (a b : Itv × Itv × Itv × Itv) : Itv × Itv :=
  (Isub (Imul (Iconst (1 / 2)) (Iadd a.1 b.1)) (Isub b.2.2.1 a.2.2.1),
    Isub (Imul (Iconst (1 / 2)) (Iadd a.2.1 b.2.1)) (Isub b.2.2.2 a.2.2.2))

/-- ORACLE: spectral-theory/ZetaEnclose.v : mkterm_sound. -/
theorem mkterm_sound (tq : ℚ) (n : ℕ) (qa qb : Itv × Itv × Itv × Itv) (tr ti : Itv)
    (Ha : QuadOK tq ((n + 1 : ℕ) : ℝ) qa) (Hb : QuadOK tq ((n + 2 : ℕ) : ℝ) qb)
    (H : mkterm qa qb = (tr, ti)) :
    Icontains tr (htermC (crit tq) n).re ∧ Icontains ti (htermC (crit tq) n).im := by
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

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : IH. -/
def IH (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (n : ℕ) : Option (Itv × Itv) :=
  match Iquad p m pl pr pc mc nc K tq (n + 1), Iquad p m pl pr pc mc nc K tq (n + 2) with
  | some a, some b => some (mkterm a b)
  | _, _ => none

/-- ORACLE: spectral-theory/ZetaEnclose.v : IH_sound. -/
theorem IH_sound (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (n : ℕ) (hr hi : Itv)
    (H : IH p m pl pr pc mc nc K tq n = some (hr, hi)) :
    Icontains hr (htermC (crit tq) n).re ∧ Icontains hi (htermC (crit tq) n).im := by
  unfold IH at H
  split at H
  · rename_i a b ha hb
    cases H
    have Qa := Iquad_sound _ _ _ _ _ _ _ _ _ _ a.1 a.2.1 a.2.2.1 a.2.2.2 (by omega) ha
    have Qb := Iquad_sound _ _ _ _ _ _ _ _ _ _ b.1 b.2.1 b.2.2.1 b.2.2.2 (by omega) hb
    exact mkterm_sound tq n a b _ _ Qa Qb rfl
  · cases H

/-! ## The truncated sum -/

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : ISum. -/
def ISum (p m pl pr pc mc nc K : ℕ) (tq : ℚ) : ℕ → Option (Itv × Itv)
  | 0 => IH p m pl pr pc mc nc K tq 0
  | k + 1 =>
      match ISum p m pl pr pc mc nc K tq k, IH p m pl pr pc mc nc K tq (k + 1) with
      | some (ar, ai), some (br, bi) => some (Iround pr (Iadd ar br), Iround pr (Iadd ai bi))
      | _, _ => none

/-- ORACLE: spectral-theory/ZetaEnclose.v : ISum_sound. -/
theorem ISum_sound (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (sr si : Itv)
    (H : ISum p m pl pr pc mc nc K tq M = some (sr, si)) :
    Icontains sr (Cpsum (htermC (crit tq)) M).re
      ∧ Icontains si (Cpsum (htermC (crit tq)) M).im := by
  induction M generalizing sr si with
  | zero => exact IH_sound _ _ _ _ _ _ _ _ _ _ _ _ H
  | succ M ih =>
    simp only [ISum] at H
    split at H
    · rename_i ar ai br bi hs hh
      cases H
      obtain ⟨S1, S2⟩ := ih ar ai hs
      obtain ⟨T1, T2⟩ := IH_sound _ _ _ _ _ _ _ _ _ _ _ _ hh
      simp only [Cpsum, add_re, add_im]
      exact ⟨Iround_sound _ _ _ (Iadd_sound _ _ _ _ S1 T1),
        Iround_sound _ _ _ (Iadd_sound _ _ _ _ S2 T2)⟩
    · cases H

/-! ## The head `1/(s − 1)` -/

/-- ORACLE: spectral-theory/ZetaEnclose.v : Re_Cinv_crit. -/
theorem Re_Cinv_crit (t : ℝ) : ((crit t - 1)⁻¹).re = -(2⁻¹ / Dt t) := by
  have hD := Dt_pos t
  simp only [inv_re, normSq_apply, crit, sub_re, sub_im, one_re, one_im]
  simp only [Dt] at hD ⊢
  field_simp
  ring

/-- ORACLE: spectral-theory/ZetaEnclose.v : Im_Cinv_crit. -/
theorem Im_Cinv_crit (t : ℝ) : ((crit t - 1)⁻¹).im = -(t / Dt t) := by
  have hD := Dt_pos t
  simp only [inv_im, normSq_apply, crit, sub_re, sub_im, one_re, one_im]
  simp only [Dt] at hD ⊢
  field_simp
  ring

/-! ## ζ -/

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : Izeta. -/
def Izeta (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ) : Option (Itv × Itv) :=
  match ISum p m pl pr pc mc nc K tq M with
  | some (sr, si) =>
      some (Iadd (Iadd (Iconst (-uq tq)) (Iconst (1 / 2))) (Iadd sr ⟨-Bq, Bq⟩),
        Iadd (Iconst (-vq tq)) (Iadd si ⟨-Bq, Bq⟩))
  | none => none

/-- The common last step of `Izeta_sound`, `Izeta2_sound`: from enclosures of the partial sum
and a tail bound `Bq`, enclose `ζ(½ + it)`. -/
theorem zeta_assemble (tq : ℚ) (M : ℕ) (Bq : ℚ) (sr si : Itv) (H0 : 0 < (crit tq).re)
    (H1 : 1 - crit tq ≠ 0)
    (HB : Kh (crit tq) * Rpower ((M : ℝ) + 1) (-(crit tq).re) / ((M : ℝ) + 1) ≤ Bq)
    (S1 : Icontains sr (Cpsum (htermC (crit tq)) M).re)
    (S2 : Icontains si (Cpsum (htermC (crit tq)) M).im) :
    Icontains (Iadd (Iadd (Iconst (-uq tq)) (Iconst (1 / 2))) (Iadd sr ⟨-Bq, Bq⟩))
        (zetaC (crit tq) H0 H1).re
      ∧ Icontains (Iadd (Iconst (-vq tq)) (Iadd si ⟨-Bq, Bq⟩)) (zetaC (crit tq) H0 H1).im := by
  set s := crit (tq : ℝ)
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
  have Hu := Iconst_sound (-uq tq)
  have Hv := Iconst_sound (-vq tq)
  have Hh := Iconst_sound (1 / 2)
  push_cast at Hu Hv
  rw [Q2R_uq] at Hu
  rw [Q2R_vq] at Hv
  rw [Q2R_phalf] at Hh
  refine ⟨?_, ?_⟩
  · have e : ((s - 1)⁻¹ + ((2⁻¹ : ℝ) : ℂ) + Hs).re
        = (-(2⁻¹ / Dt tq) + 2⁻¹) + (Ps.re + (Hs - Ps).re) := by
      simp only [add_re, sub_re, ofReal_re, s, Re_Cinv_crit]; ring
    rw [e]
    exact Iadd_sound _ _ _ _ (Iadd_sound _ _ _ _ Hu Hh) (Iadd_sound _ _ _ _ S1 HTr)
  · have e : ((s - 1)⁻¹ + ((2⁻¹ : ℝ) : ℂ) + Hs).im
        = -((tq : ℝ) / Dt tq) + (Ps.im + (Hs - Ps).im) := by
      simp only [add_im, sub_im, ofReal_im, s, Im_Cinv_crit]; ring
    rw [e]
    exact Iadd_sound _ _ _ _ Hv (Iadd_sound _ _ _ _ S2 HTi)

/-- ORACLE: spectral-theory/ZetaEnclose.v : Izeta_sound.
If `Izeta` returns `(zr, zi)` and `Bq` bounds the tail, `Re ζ(½ + it) ∈ zr`, `Im ∈ zi`. -/
theorem Izeta_sound (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ) (zr zi : Itv)
    (H0 : 0 < (crit tq).re) (H1 : 1 - crit tq ≠ 0)
    (HB : Kh (crit tq) * Rpower ((M : ℝ) + 1) (-(crit tq).re) / ((M : ℝ) + 1) ≤ Bq)
    (H : Izeta p m pl pr pc mc nc K tq M Bq = some (zr, zi)) :
    Icontains zr (zetaC (crit tq) H0 H1).re ∧ Icontains zi (zetaC (crit tq) H0 H1).im := by
  unfold Izeta at H
  split at H
  · rename_i sr si hs
    cases H
    obtain ⟨S1, S2⟩ := ISum_sound _ _ _ _ _ _ _ _ _ _ _ _ hs
    exact zeta_assemble tq M Bq sr si H0 H1 HB S1 S2
  · cases H

/-! ## The linear-cost version -/

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : Lnext. -/
def Lnext (pl K j : ℕ) (L : Itv) : Itv := Iround pl (Iadd L (Ilnstep K j))

/-- ORACLE: spectral-theory/ZetaEnclose.v : Lnext_sound. -/
theorem Lnext_sound (pl K j : ℕ) (L : Itv) (Hj : 1 ≤ j) (HL : Icontains L (Real.log j)) :
    Icontains (Lnext pl K j L) (Real.log ((j + 1 : ℕ) : ℝ)) := by
  have hpos : (0 : ℝ) < j := by exact_mod_cast Hj
  have ha : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have E : Real.log ((j + 1 : ℕ) : ℝ) = Real.log j + Real.log (((j + 1 : ℕ) : ℝ) / j) := by
    rw [← LnSeries.ln_quot2 _ _ ha hpos]; ring
  rw [E]
  exact Iround_sound _ _ _ (Iadd_sound _ _ _ _ HL (Ilnstep_sound K j Hj))

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : ISum2. Returns the sum enclosures,
the enclosure of `ln (M+2)` and the four components at `M + 2`. -/
def ISum2 (p m pl pr pc mc nc K : ℕ) (tq : ℚ) :
    ℕ → Option (Itv × Itv × Itv × (Itv × Itv × Itv × Itv))
  | 0 =>
      match Iquad' p m pr pc mc nc tq (Iconst 0),
          Iquad' p m pr pc mc nc tq (Lnext pl K 1 (Iconst 0)) with
      | some q1, some q2 =>
          some ((mkterm q1 q2).1, (mkterm q1 q2).2, Lnext pl K 1 (Iconst 0), q2)
      | _, _ => none
  | k + 1 =>
      match ISum2 p m pl pr pc mc nc K tq k with
      | some (r, i, Lb, qb) =>
          match Iquad' p m pr pc mc nc tq (Lnext pl K (k + 2) Lb) with
          | some qc =>
              some (Iround pr (Iadd r (mkterm qb qc).1), Iround pr (Iadd i (mkterm qb qc).2),
                Lnext pl K (k + 2) Lb, qc)
          | none => none
      | none => none

/-- ORACLE: spectral-theory/ZetaEnclose.v : ISum2_sound. -/
theorem ISum2_sound (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (r i Lb : Itv)
    (qb : Itv × Itv × Itv × Itv) (H : ISum2 p m pl pr pc mc nc K tq M = some (r, i, Lb, qb)) :
    Icontains r (Cpsum (htermC (crit tq)) M).re ∧ Icontains i (Cpsum (htermC (crit tq)) M).im
      ∧ Icontains Lb (Real.log ((M + 2 : ℕ) : ℝ)) ∧ QuadOK tq ((M + 2 : ℕ) : ℝ) qb := by
  induction M generalizing r i Lb qb with
  | zero =>
    simp only [ISum2] at H
    split at H
    · rename_i q1 q2 h1 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at H
      obtain ⟨rfl, rfl, rfl, rfl⟩ := H
      have HL1 : Icontains (Iconst 0) (ln ((0 + 1 : ℕ) : ℝ)) := by
        simpa [ln_of_pos] using Iconst_sound 0
      have HL2 : Icontains (Lnext pl K 1 (Iconst 0)) (Real.log ((0 + 2 : ℕ) : ℝ)) := by
        have := Lnext_sound pl K 1 (Iconst 0) le_rfl (by simpa using Iconst_sound 0)
        simpa using this
      have Q1 := Iquad'_sound _ _ _ _ _ _ _ _ _ _ HL1 h1
      have Q2 := Iquad'_sound _ _ _ _ _ _ _ _ ((0 + 2 : ℕ) : ℝ) _
        (by rw [ln_of_pos (by positivity)]; exact HL2) h2
      obtain ⟨T1, T2⟩ := mkterm_sound tq 0 q1 q2 _ _ Q1 Q2 rfl
      exact ⟨T1, T2, HL2, Q2⟩
    · cases H
  | succ M ih =>
    simp only [ISum2] at H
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
        have Qc := Iquad'_sound _ _ _ _ _ _ _ _ ((M + 1 + 2 : ℕ) : ℝ) _
          (by rw [ln_of_pos (by positivity)]; exact HLc) hc
        obtain ⟨T1, T2⟩ := mkterm_sound tq (M + 1) qb0 qc _ _ S4 Qc rfl
        simp only [Cpsum, add_re, add_im]
        exact ⟨Iround_sound _ _ _ (Iadd_sound _ _ _ _ S1 T1),
          Iround_sound _ _ _ (Iadd_sound _ _ _ _ S2 T2), HLc, Qc⟩
      · cases H
    · cases H

/-- ORACLE (definition): spectral-theory/ZetaEnclose.v : Izeta2. -/
def Izeta2 (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ) : Option (Itv × Itv) :=
  match ISum2 p m pl pr pc mc nc K tq M with
  | some (sr, si, _, _) =>
      some (Iadd (Iadd (Iconst (-uq tq)) (Iconst (1 / 2))) (Iadd sr ⟨-Bq, Bq⟩),
        Iadd (Iconst (-vq tq)) (Iadd si ⟨-Bq, Bq⟩))
  | none => none

/-- ORACLE: spectral-theory/ZetaEnclose.v : Izeta2_sound.
If `Izeta2` returns `(zr, zi)` and `Bq` bounds the tail, `Re ζ(½ + it) ∈ zr`, `Im ∈ zi`. -/
theorem Izeta2_sound (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ) (zr zi : Itv)
    (H0 : 0 < (crit tq).re) (H1 : 1 - crit tq ≠ 0)
    (HB : Kh (crit tq) * Rpower ((M : ℝ) + 1) (-(crit tq).re) / ((M : ℝ) + 1) ≤ Bq)
    (H : Izeta2 p m pl pr pc mc nc K tq M Bq = some (zr, zi)) :
    Icontains zr (zetaC (crit tq) H0 H1).re ∧ Icontains zi (zetaC (crit tq) H0 H1).im := by
  unfold Izeta2 at H
  split at H
  · rename_i sr si _ _ hs
    cases H
    obtain ⟨S1, S2, -, -⟩ := ISum2_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs
    exact zeta_assemble tq M Bq sr si H0 H1 HB S1 S2
  · cases H

/-! ## Discharging the tail bound -/

/-- ORACLE: spectral-theory/ZetaEnclose.v : Cmod_crit_le. -/
theorem Cmod_crit_le (t : ℝ) (Ht : 0 ≤ t) : ‖crit t‖ ≤ 2⁻¹ + t := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp [crit, abs_of_nonneg Ht]

/-- ORACLE: spectral-theory/ZetaEnclose.v : Cmod_crit1_le. -/
theorem Cmod_crit1_le (t : ℝ) (Ht : 0 ≤ t) : ‖crit t + 1‖ ≤ 3 / 2 + t := by
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  simp only [add_re, add_im, one_re, one_im, crit, add_zero, abs_of_nonneg Ht]
  rw [abs_of_pos (by norm_num)]; norm_num

/-- ORACLE: spectral-theory/ZetaEnclose.v : inv_sqrt_le. -/
theorem inv_sqrt_le (N r : ℝ) (HN : 0 < N) (Hr : 0 < r) (H : 1 ≤ r ^ 2 * N) :
    (Real.sqrt N)⁻¹ ≤ r := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 HN
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt HN.le
  have hge : 1 ≤ r * Real.sqrt N := by
    have hp : 0 < r * Real.sqrt N := mul_pos Hr hs
    by_contra hc
    push_neg at hc
    have : (r * Real.sqrt N) * (r * Real.sqrt N) < 1 := by nlinarith
    nlinarith
  rw [inv_le_iff_one_le_mul₀ hs]; linarith

/-- ORACLE: spectral-theory/ZetaEnclose.v : tail_le.
`Kh(½+it)(M+1)^{−½}/(M+1) ≤ (1/6)(½ + t)(3/2 + t) r/(M+1)` when `r²(M+1) ≥ 1`, `t ≥ 0`. -/
theorem tail_le (t : ℝ) (M : ℕ) (r : ℝ) (Ht : 0 ≤ t) (Hr : 0 < r)
    (H : 1 ≤ r ^ 2 * ((M : ℝ) + 1)) :
    Kh (crit t) * Rpower ((M : ℝ) + 1) (-(crit t).re) / ((M : ℝ) + 1)
      ≤ 6⁻¹ * ((2⁻¹ + t) * (3 / 2 + t)) * r / ((M : ℝ) + 1) := by
  have HN : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have HRe : (crit t).re = 2⁻¹ := rfl
  have Hp : Rpower ((M : ℝ) + 1) (-(crit t).re) = (Real.sqrt ((M : ℝ) + 1))⁻¹ := by
    rw [HRe, CoqReals.Rpower_eq_rpow HN, Real.sqrt_eq_rpow, ← Real.rpow_neg HN.le]
    norm_num
  rw [Hp]
  have Hsq := inv_sqrt_le _ r HN Hr H
  have Hsq0 : 0 ≤ (Real.sqrt ((M : ℝ) + 1))⁻¹ := by positivity
  have HK : Kh (crit t) ≤ 6⁻¹ * ((2⁻¹ + t) * (3 / 2 + t)) := by
    unfold Kh
    have C1 := Cmod_crit_le t Ht
    have C2 := Cmod_crit1_le t Ht
    have := mul_le_mul C1 C2 (norm_nonneg _) (by linarith)
    linarith
  have HK0 := Kh_nonneg (crit t)
  apply div_le_div_of_nonneg_right _ HN.le
  exact mul_le_mul HK Hsq Hsq0 (by positivity)

/-! ## Beyond Rocq: the repository's `ζ` -/

/-- `Izeta2_sound` for the repository's continued `ζ` (`TDLean.Zeta.zetaCont`), with the
tail hypothesis discharged by `tail_le` (`t ≥ 0`, `r²(M+1) ≥ 1`). -/
theorem Izeta2_sound_zetaCont (p m pl pr pc mc nc K : ℕ) (tq : ℚ) (M : ℕ) (Bq : ℚ)
    (zr zi : Itv) (r : ℝ) (Ht : 0 ≤ (tq : ℝ)) (Hr : 0 < r) (Hr2 : 1 ≤ r ^ 2 * ((M : ℝ) + 1))
    (HB : 6⁻¹ * ((2⁻¹ + (tq : ℝ)) * (3 / 2 + tq)) * r / ((M : ℝ) + 1) ≤ Bq)
    (H : Izeta2 p m pl pr pc mc nc K tq M Bq = some (zr, zi)) :
    Icontains zr (TDLean.Zeta.zetaCont (1 / 2 + (tq : ℝ) * I)).re
      ∧ Icontains zi (TDLean.Zeta.zetaCont (1 / 2 + (tq : ℝ) * I)).im := by
  have H0 : 0 < (crit tq).re := by simp [crit]
  have H1 : 1 - crit tq ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [crit] at this; norm_num at this
  have h := Izeta2_sound p m pl pr pc mc nc K tq M Bq zr zi H0 H1
    ((tail_le _ M r Ht Hr Hr2).trans HB) H
  rwa [CZeta.zetaC_eq_zetaCont, crit_eq] at h

/-- The evaluator's verdict at `t = 0`, `M = 8`, tail `1/200` (a `Bool`, run in the kernel). -/
def zeta_half_check : Bool :=
  match Izeta2 80 28 60 40 60 8 5 8 0 8 (1 / 200) with
  | some (zr, _) => decide (-147 / 100 ≤ zr.ilo) && decide (zr.ihi ≤ -29 / 20)
  | none => false

/-- **Non-vacuity, kernel-evaluated** (`decide +kernel`, no `native_decide`):
`−1.47 ≤ ζ(½) ≤ −1.45` for the repository's continued `ζ` (`ζ(½) = −1.4603…`). -/
theorem zetaCont_half_enclosure :
    (-147 / 100 : ℝ) ≤ (TDLean.Zeta.zetaCont (1 / 2)).re
      ∧ (TDLean.Zeta.zetaCont (1 / 2)).re ≤ -29 / 20 := by
  have hc : zeta_half_check = true := by decide +kernel
  unfold zeta_half_check at hc
  split at hc
  · rename_i zr zi hz
    have h := (Izeta2_sound_zetaCont 80 28 60 40 60 8 5 8 0 8 (1 / 200) zr zi (1 / 3)
      (by simp) (by norm_num) (by norm_num) (by norm_num) hz).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have h1 : ((-147 / 100 : ℚ) : ℝ) ≤ (zr.ilo : ℝ) := by exact_mod_cast hc.1
    have h2 : (zr.ihi : ℝ) ≤ ((-29 / 20 : ℚ) : ℝ) := by exact_mod_cast hc.2
    simp only [Rat.cast_zero, Complex.ofReal_zero, zero_mul, add_zero] at h
    push_cast at h1 h2
    exact ⟨h1.trans h.1, h.2.trans h2⟩
  · cases hc

end TDLean.Spectral.ZetaEnclose
