/-
  TDLean.Spectral.ZetaOpenStrip

  ORACLE: spectral-theory/ZetaOpenStrip.v

  WHAT THE ROCQ FILE PROVES (unconditionally).
  * `BfnT_nonzero_ge1`: the regularised `BfnT w = (w − 1)ζ(w)` (`BfnT 1 = 1`) is nonzero on
    the closed half-plane `Re w ≥ 1`; the line `Re w = 1`, `w ≠ 1`, is
    `ZetaLineNonzero.zetaC_line_nonzero` (3-4-1);
  * `XiC_nonzero_ge1`: `XiC w ≠ 0` for `Re w ≥ 1` (via `CZetaStripId.XiC_completed_strip`);
  * `XiC_zeros_in_open_strip`: every zero of `XiC` has `0 < Re z < 1`;
  * helper `C1_ne_C0`. All 4 Rocq results are ported with their names.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `XiC_zeros_in_open_strip_eq`: the same statement as
    `RiemannHypothesisXi.XiC_zeros_in_open_strip` (proved there from `ζ ≠ 0` on `Re ≥ 1`).
  * `Breg_ne_zero_of_one_le_re`: wave 4's `CZetaRegular.Breg` (`= BfnT` on `Re > 0`) is
    nonzero on `Re w ≥ 1`.
  * `zetaCont_zero_re_lt_one`, `zetaCont_zero_mem_open_strip`: a zero of
    `TDLean.Zeta.zetaCont` with `Re s > 0` (so `s ≠ 1` automatically, `ζ(1)` is `γ` there)
    has `Re s < 1`; and `xi_zero_iff_zetaCont_strip`: `ξ(z) = 0 ↔ (0 < Re z < 1 ∧ ζ(z) = 0)`.

  FINDINGS. All true, none vacuous. The open strip is all that is proved: nothing locates a zero
  on `Re z = ½` (RH is open and not proved here). Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.CZetaStripId
import TDLean.Spectral.ZetaLineNonzero
import TDLean.Spectral.CEulerProductZeta
import TDLean.Spectral.GammaCNe0
import TDLean.Spectral.RiemannHypothesisXi

namespace TDLean.Spectral.ZetaOpenStrip

open Complex
open TDLean.Spectral.RiemannXiEntire (XiC XiC_symmetric)
open TDLean.Spectral.CZetaRegular6 (BfnT)
open TDLean.Spectral.CZetaXiComplex (halfz archexp)

/-- ORACLE: spectral-theory/ZetaOpenStrip.v : C1_ne_C0. `(1 : ℂ) ≠ 0`. -/
theorem C1_ne_C0 : (1 : ℂ) ≠ 0 := one_ne_zero

/-- ORACLE: spectral-theory/ZetaOpenStrip.v : BfnT_nonzero_ge1.
`BfnT w ≠ 0` for `Re w ≥ 1` (`Re w = 1` uses `ZetaLineNonzero.zetaC_line_nonzero`). -/
theorem BfnT_nonzero_ge1 (w : ℂ) (Hw : 1 ≤ w.re) : BfnT w ≠ 0 := by
  have H0 : 0 < w.re := by linarith
  by_cases Hc : w = 1
  · subst Hc; rw [CZetaRegular6.BfnT_at1]; exact C1_ne_C0
  have H1 : 1 - w ≠ 0 := fun h => Hc (sub_eq_zero.1 h).symm
  rw [CZetaRegular6.BfnT_eq w H0 H1]
  refine mul_ne_zero (sub_ne_zero.2 Hc) ?_
  rw [ZetaFn.zF_eq w H0 H1]
  rcases lt_or_eq_of_le Hw with Hgt | Heq
  · exact CEulerProductZeta.zetaC_nonzero w Hgt H0 H1
  · -- the boundary line `Re w = 1`: this is where 3-4-1 is spent
    have Hwm : w = ⟨1, w.im⟩ := Complex.ext (by simp [← Heq]) rfl
    have Ht : w.im ≠ 0 := by
      intro hb; apply Hc; apply Complex.ext <;> simp [← Heq, hb]
    have K0 : 0 < (⟨1, w.im⟩ : ℂ).re := by norm_num
    have K1 : 1 - (⟨1, w.im⟩ : ℂ) ≠ 0 := by rw [← Hwm]; exact H1
    rw [ZetaLineNonzero.zetaC_congr w ⟨1, w.im⟩ H0 H1 K0 K1 Hwm]
    exact ZetaLineNonzero.zetaC_line_nonzero w.im Ht K0 K1

/-- ORACLE: spectral-theory/ZetaOpenStrip.v : XiC_nonzero_ge1. `XiC w ≠ 0` for `Re w ≥ 1`. -/
theorem XiC_nonzero_ge1 (w : ℂ) (Hw : 1 ≤ w.re) : XiC w ≠ 0 := by
  have H0 : 0 < w.re := by linarith
  rw [CZetaStripId.XiC_completed_strip w H0, CZetaStripId.RHSc]
  have hw : w ≠ 0 := by rintro rfl; simp at H0
  have ha : archexp w ≠ 0 := by rw [CZetaXiComplex.archexp_eq]; simp [Real.pi_ne_zero]
  have hg := CZetaStripId.GammaC_halfz_ne_zero w H0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hw) (mul_ne_zero ha hg))
    (BfnT_nonzero_ge1 w Hw)

/-- ORACLE: spectral-theory/ZetaOpenStrip.v : XiC_zeros_in_open_strip.
Every zero of `XiC` lies in the OPEN strip `0 < Re z < 1` (unconditional). -/
theorem XiC_zeros_in_open_strip (z : ℂ) (Hz : XiC z = 0) : 0 < z.re ∧ z.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra H
    refine XiC_nonzero_ge1 (1 - z) ?_ (by rw [← XiC_symmetric]; exact Hz)
    simp; linarith
  · by_contra H
    exact XiC_nonzero_ge1 z (not_lt.1 H) Hz

/-! ## Beyond Rocq -/

/-- The same statement as `RiemannHypothesisXi.XiC_zeros_in_open_strip`. -/
theorem XiC_zeros_in_open_strip_eq (z : ℂ) (Hz : XiC z = 0) :
    XiC_zeros_in_open_strip z Hz = RiemannHypothesisXi.XiC_zeros_in_open_strip Hz := rfl

/-- `CZetaRegular.Breg w = (w − 1)ζ(w)` (regularised) is nonzero on `Re w ≥ 1`. -/
theorem Breg_ne_zero_of_one_le_re (w : ℂ) (Hw : 1 ≤ w.re) : CZetaRegular.Breg w ≠ 0 := by
  rw [← CZetaRegular6.BfnT_eq_Breg w (by linarith)]; exact BfnT_nonzero_ge1 w Hw

/-- A zero of `ζ = TDLean.Zeta.zetaCont` with `Re s > 0` has `Re s < 1`. -/
theorem zetaCont_zero_re_lt_one {s : ℂ} (H0 : 0 < s.re) (Hz : TDLean.Zeta.zetaCont s = 0) :
    s.re < 1 := by
  by_cases H1 : s = 1
  · subst H1
    have := (ZetaFn.zF_one).2
    rw [this] at Hz
    have hg : (0 : ℝ) < Real.eulerMascheroniConstant := by
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    exact absurd Hz (by exact_mod_cast hg.ne')
  by_contra H
  exact TDLean.Zeta.zetaCont_ne_zero_of_one_le_re (not_lt.1 H) H1 Hz

/-- The zeros of `ζ` on `Re s > 0` lie in the open strip `0 < Re s < 1`. -/
theorem zetaCont_zero_mem_open_strip {s : ℂ} (H0 : 0 < s.re)
    (Hz : TDLean.Zeta.zetaCont s = 0) : 0 < s.re ∧ s.re < 1 :=
  ⟨H0, zetaCont_zero_re_lt_one H0 Hz⟩

/-- **`ξ(z) = 0 ↔ (0 < Re z < 1 ∧ ζ(z) = 0)`** (`ξ = TDLean.FE.xi`, `ζ = zetaCont`). -/
theorem xi_zero_iff_zetaCont_strip (z : ℂ) :
    TDLean.FE.xi z = 0 ↔ (0 < z.re ∧ z.re < 1) ∧ TDLean.Zeta.zetaCont z = 0 := by
  constructor
  · intro h
    have hs := XiC_zeros_in_open_strip z (by rw [RiemannXiEntire.XiC_eq_xi]; exact h)
    have h1 : z ≠ 1 := by rintro rfl; simp at hs
    exact ⟨hs, (CZetaStripId.xi_eq_zero_iff_zetaCont_eq_zero z hs.1 h1).1 h⟩
  · rintro ⟨hs, h⟩
    have h1 : z ≠ 1 := by rintro rfl; simp at hs
    exact (CZetaStripId.xi_eq_zero_iff_zetaCont_eq_zero z hs.1 h1).2 h

end TDLean.Spectral.ZetaOpenStrip
