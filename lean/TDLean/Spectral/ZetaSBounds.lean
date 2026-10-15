/-
  TDLean.Spectral.ZetaSBounds

  ORACLE: spectral-theory/ZetaSBounds.v

  What the Rocq file proves. A certificate wrapper around `ZetaEncloseS.IzetaS_sound`: if the
  boolean "`IzetaS` returns `(zr, zi)` with `lr ≤ ilo zr`, `ihi zr ≤ hr`, `li ≤ ilo zi`,
  `ihi zi ≤ hi`" evaluates to `true`, `σ + it ≠ 1` (`0 < Dts σ t`) and `Bq` bounds the tail,
  then `lr ≤ Re ζ(σ + it) ≤ hr` and `li ≤ Im ζ(σ + it) ≤ hi` (`zetaS_bounds`, Rocq's
  `zetaC`). Helpers: `Re_lineC`, `Im_lineC`, `lineC_ne1` (`0 < Dts σ t → 1 − s ≠ 0`).

  Transcription. `Q2R q` is `(q : ℝ)`, `Qle_bool a b` is `decide (a ≤ b)`, `andb` is `&&`,
  `INR (S M)` is `(M : ℝ) + 1`, `Cminus C1 s` is `1 − s`, `lineC σ t = ⟨σ, t⟩`.

  Repository / mathlib identifications (beyond Rocq). `zetaS_bounds_zetaCont`: the same for
  the repository's continued `TDLean.Zeta.zetaCont (σ + t i)`, with `H0`, `H1` derived and the
  tail hypothesis discharged by `ZetaEncloseS.tail_le_S` (`σ ≥ ½`, `t ≥ 0`, `r²(M+1) ≥ 1`).
  Non-vacuity, kernel-evaluated (`decide +kernel`, no `native_decide`), at a non-real point:
  `zetaCont_two_add_I_bounds`, `1 ≤ Re ζ(2+i) ≤ 5/4`, `−11/20 ≤ Im ζ(2+i) ≤ −7/20`
  (`ζ(2+i) = 1.1504… − 0.4375…i`).

  Findings. All true and not vacuous. The hypothesis `0 < Dts σ t` is redundant given `H1`
  (they are equivalent, `ZetaLineS.Dts_pos_iff_ne_one`); `lineC_ne1` is one direction of that
  equivalence. Nothing is evaluated in the Rocq file and nothing about zeros is stated.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaEncloseS

namespace TDLean.Spectral.ZetaSBounds

open Complex
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.ZetaEM (Kh)
open TDLean.Spectral.CZeta (zetaC)
open TDLean.Spectral.CoqReals (Rpower)
open TDLean.Spectral.ZetaLineS (lineC Dts)
open TDLean.Spectral.ZetaEncloseS (IzetaS IzetaS_sound tail_le_S)

/-- ORACLE: spectral-theory/ZetaSBounds.v : Re_lineC. `Re (σ + it) = σ`. -/
theorem Re_lineC (sg t : ℝ) : (lineC sg t).re = sg := rfl

/-- ORACLE: spectral-theory/ZetaSBounds.v : Im_lineC. `Im (σ + it) = t`. -/
theorem Im_lineC (sg t : ℝ) : (lineC sg t).im = t := rfl

/-- ORACLE: spectral-theory/ZetaSBounds.v : lineC_ne1. `0 < Dts σ t → 1 − (σ + it) ≠ 0`. -/
theorem lineC_ne1 (sg t : ℝ) (HD : 0 < Dts sg t) : 1 - lineC sg t ≠ 0 :=
  sub_ne_zero.2 (Ne.symm ((ZetaLineS.Dts_pos_iff_ne_one sg t).1 HD))

/-- ORACLE: spectral-theory/ZetaSBounds.v : zetaS_bounds.
A `true` evaluator verdict, `s ≠ 1` and a tail bound give explicit rational bounds on
`Re ζ(σ + it)` and `Im ζ(σ + it)`. -/
theorem zetaS_bounds (p m pl pr pc mc nc K : ℕ) (sq tq : ℚ) (M : ℕ) (Bq lr hr li hi : ℚ)
    (H0 : 0 < (lineC sq tq).re) (H1 : 1 - lineC sq tq ≠ 0) (HD : 0 < Dts (sq : ℝ) (tq : ℝ))
    (HB : Kh (lineC sq tq) * Rpower ((M : ℝ) + 1) (-(lineC sq tq).re) / ((M : ℝ) + 1) ≤ Bq)
    (Hc : (match IzetaS p m pl pr pc mc nc K sq tq M Bq with
      | some (zr, zi) =>
          (decide (lr ≤ zr.ilo) && decide (zr.ihi ≤ hr)) &&
            (decide (li ≤ zi.ilo) && decide (zi.ihi ≤ hi))
      | none => false) = true) :
    ((lr : ℝ) ≤ (zetaC (lineC sq tq) H0 H1).re ∧ (zetaC (lineC sq tq) H0 H1).re ≤ hr) ∧
      ((li : ℝ) ≤ (zetaC (lineC sq tq) H0 H1).im ∧ (zetaC (lineC sq tq) H0 H1).im ≤ hi) := by
  split at Hc
  · rename_i zr zi hz
    obtain ⟨⟨Zr1, Zr2⟩, ⟨Zi1, Zi2⟩⟩ := IzetaS_sound p m pl pr pc mc nc K sq tq M Bq zr zi H0 H1 HD
      HB hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at Hc
    obtain ⟨⟨A1, A2⟩, B1, B2⟩ := Hc
    have qa1 : (lr : ℝ) ≤ zr.ilo := by exact_mod_cast A1
    have qa2 : (zr.ihi : ℝ) ≤ hr := by exact_mod_cast A2
    have qb1 : (li : ℝ) ≤ zi.ilo := by exact_mod_cast B1
    have qb2 : (zi.ihi : ℝ) ≤ hi := by exact_mod_cast B2
    exact ⟨⟨qa1.trans Zr1, Zr2.trans qa2⟩, ⟨qb1.trans Zi1, Zi2.trans qb2⟩⟩
  · cases Hc

/-- Beyond Rocq: `zetaS_bounds` for the repository's continued `ζ` at `σ + t i`, `σ ≥ ½`,
`t ≥ 0`, with the tail discharged by `tail_le_S`. -/
theorem zetaS_bounds_zetaCont (p m pl pr pc mc nc K : ℕ) (sq tq : ℚ) (M : ℕ)
    (Bq lr hr li hi : ℚ) (r : ℝ) (Hsg : 2⁻¹ ≤ (sq : ℝ)) (Ht : 0 ≤ (tq : ℝ))
    (HD : 0 < Dts (sq : ℝ) (tq : ℝ)) (Hr : 0 < r) (Hr2 : 1 ≤ r ^ 2 * ((M : ℝ) + 1))
    (HB : 6⁻¹ * (((sq : ℝ) + tq) * ((sq : ℝ) + 1 + tq)) * r / ((M : ℝ) + 1) ≤ Bq)
    (Hc : (match IzetaS p m pl pr pc mc nc K sq tq M Bq with
      | some (zr, zi) =>
          (decide (lr ≤ zr.ilo) && decide (zr.ihi ≤ hr)) &&
            (decide (li ≤ zi.ilo) && decide (zi.ihi ≤ hi))
      | none => false) = true) :
    ((lr : ℝ) ≤ (TDLean.Zeta.zetaCont ((sq : ℝ) + (tq : ℝ) * I)).re ∧
        (TDLean.Zeta.zetaCont ((sq : ℝ) + (tq : ℝ) * I)).re ≤ hr) ∧
      ((li : ℝ) ≤ (TDLean.Zeta.zetaCont ((sq : ℝ) + (tq : ℝ) * I)).im ∧
        (TDLean.Zeta.zetaCont ((sq : ℝ) + (tq : ℝ) * I)).im ≤ hi) := by
  have H0 : 0 < (lineC sq tq).re := by simp only [lineC]; linarith
  have h := zetaS_bounds p m pl pr pc mc nc K sq tq M Bq lr hr li hi H0 (lineC_ne1 _ _ HD) HD
    ((tail_le_S _ _ M r Hsg Ht Hr Hr2).trans HB) Hc
  rwa [CZeta.zetaC_eq_zetaCont, ZetaLineS.lineC_eq] at h

/-- Beyond Rocq, **non-vacuity at a non-real point** (`decide +kernel`): `1 ≤ Re ζ(2+i) ≤ 5/4`
and `−11/20 ≤ Im ζ(2+i) ≤ −7/20` for the repository's continued `ζ`. -/
theorem zetaCont_two_add_I_bounds :
    ((1 : ℝ) ≤ (TDLean.Zeta.zetaCont (2 + I)).re ∧
        (TDLean.Zeta.zetaCont (2 + I)).re ≤ 5 / 4) ∧
      ((-11 / 20 : ℝ) ≤ (TDLean.Zeta.zetaCont (2 + I)).im ∧
        (TDLean.Zeta.zetaCont (2 + I)).im ≤ -7 / 20) := by
  have h := zetaS_bounds_zetaCont 80 28 60 40 60 8 5 8 2 1 8 (1 / 13) 1 (5 / 4) (-11 / 20)
    (-7 / 20) (1 / 3) (by norm_num) (by norm_num) (by simp [Dts]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide +kernel)
  have e : ((((2 : ℚ) : ℝ) : ℂ) + (((1 : ℚ) : ℝ) : ℂ) * I) = 2 + I := by push_cast; ring
  rw [e] at h
  push_cast at h
  exact h

/-- Beyond Rocq: in particular `Im ζ(2+i) < 0`. -/
theorem zetaCont_two_add_I_im_neg : (TDLean.Zeta.zetaCont (2 + I)).im < 0 := by
  linarith [zetaCont_two_add_I_bounds.2.2]

end TDLean.Spectral.ZetaSBounds
