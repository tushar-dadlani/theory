/-
  TDLean.Spectral.RiemannHypothesisXi

  ORACLE: spectral-theory/RiemannHypothesisXi.v

  WHAT THE ROCQ FILE PROVES. It DEFINES two propositions and proves one triviality:
  * `RiemannHypothesis` (a `def … : Prop`): every zero of `XiC` has `Re z = ½`;
  * `RH_zeta` (a `def … : Prop`): every zero of `zetaC` on `Re z > 0`, `z ≠ 1` has `Re z = ½`;
  * `RH_implies_strip`: `RiemannHypothesis` implies every zero of `XiC` has `0 ≤ Re z ≤ 1`
    (immediate, since `Re z = ½`).
  THE RIEMANN HYPOTHESIS IS NOT PROVED, here or anywhere in the repository. `RiemannHypothesis`
  and `RH_zeta` are only stated; both are open.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `XiC_zeros_in_open_strip`: unconditionally, every zero of `XiC` has `0 < Re z < 1` (from
    `ζ ≠ 0` on `Re s ≥ 1`, `TDLean.Zeta.zetaCont_ne_zero_of_one_le_re`, and `XiC z = XiC (1−z)`).
    The Rocq header attributes this to `ZetaOpenStrip.v`; here it is proved directly.
  * `XiC_eq_zero_iff_zetaCont`: for `Re z > 0`, `z ≠ 1`, `XiC z = 0 ↔ ζ(z) = 0`
    (`ζ = TDLean.Zeta.zetaCont`).
  * `RH_zeta_iff`: `RH_zeta ↔ TDLean.Zeta.RiemannHypothesis` (the repository's statement);
    `RiemannHypothesis_iff_RH_zeta`: the two Rocq statements are equivalent. These are
    equivalences between unproved statements; neither side is proved.

  FINDINGS. `RH_implies_strip` is true and trivial (it uses only `Re z = ½ ∈ [0, 1]`); the
  unconditional closed-strip result is `RiemannXiEntire.XiC_zeros_in_strip`. Nothing here
  exhibits a zero of `XiC` or `ζ`, or locates one on the critical line.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.CZeta
import TDLean.Spectral.ComplexField
import TDLean.FE.Transfer
import TDLean.FE.Strip
import TDLean.Zeta.CriticalLine

namespace TDLean.Spectral.RiemannHypothesisXi

open Complex TDLean.Spectral.RiemannXiEntire TDLean.Spectral.CZeta

/-- ORACLE (definition): spectral-theory/RiemannHypothesisXi.v : RiemannHypothesis.
Every zero of `XiC` lies on `Re z = ½`. A STATEMENT ONLY: it is not proved (RH is open). -/
def RiemannHypothesis : Prop :=
  ∀ z : ℂ, XiC z = 0 → z.re = 2⁻¹

/-- ORACLE (definition): spectral-theory/RiemannHypothesisXi.v : RH_zeta.
Every zero of `zetaC` with `Re z > 0`, `z ≠ 1`, has `Re z = ½`. Not proved (RH is open). -/
def RH_zeta : Prop :=
  ∀ (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0), zetaC z H0 H1 = 0 → z.re = 2⁻¹

/-- ORACLE: spectral-theory/RiemannHypothesisXi.v : RH_implies_strip.
IF `RiemannHypothesis` holds, every zero of `XiC` has `0 ≤ Re z ≤ 1`. Trivial: `½ ∈ [0, 1]`.
(The unconditional version is `RiemannXiEntire.XiC_zeros_in_strip`.) -/
theorem RH_implies_strip :
    RiemannHypothesis → ∀ z : ℂ, XiC z = 0 → 0 ≤ z.re ∧ z.re ≤ 1 := by
  intro hRH z hz
  have h := hRH z hz
  constructor <;> linarith [show (2⁻¹ : ℝ) = 1 / 2 by norm_num]

/-! ## Beyond Rocq: unconditional facts about the zeros of `XiC` -/

theorem ne_zero_of_XiC_eq_zero {z : ℂ} (h : XiC z = 0) : z ≠ 0 := by
  rintro rfl; rw [XiC_zero_one.1] at h; norm_num at h

theorem ne_one_of_XiC_eq_zero {z : ℂ} (h : XiC z = 0) : z ≠ 1 := by
  rintro rfl; rw [XiC_zero_one.2] at h; norm_num at h

/-- For `Re z > 0`, `z ≠ 1`: `XiC z = 0 ↔ ζ(z) = 0` (`TDLean.Zeta.zetaCont`). -/
theorem XiC_eq_zero_iff_zetaCont {z : ℂ} (h0 : 0 < z.re) (h1 : z ≠ 1) :
    XiC z = 0 ↔ TDLean.Zeta.zetaCont z = 0 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at h0
  rw [XiC_eq_zero_iff hz0 h1, TDLean.FE.completedZeta_eq_zero_iff h0 h1]

/-- `XiC` has no zero on `Re z ≥ 1` (`ζ ≠ 0` there). -/
theorem XiC_ne_zero_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) : XiC z ≠ 0 := by
  intro h
  have h1 := ne_one_of_XiC_eq_zero h
  exact TDLean.Zeta.zetaCont_ne_zero_of_one_le_re hz h1
    ((XiC_eq_zero_iff_zetaCont (by linarith) h1).1 h)

/-- **Every zero of `XiC` lies in the OPEN strip `0 < Re z < 1`** (unconditional). -/
theorem XiC_zeros_in_open_strip {z : ℂ} (h : XiC z = 0) : 0 < z.re ∧ z.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hc
    refine XiC_ne_zero_of_one_le_re (z := 1 - z) ?_ (by rw [← XiC_symmetric]; exact h)
    simp only [sub_re, one_re]; linarith
  · by_contra hc
    exact XiC_ne_zero_of_one_le_re (not_lt.1 hc) h

/-- `RH_zeta` is the repository's `TDLean.Zeta.RiemannHypothesis`. Neither is proved. -/
theorem RH_zeta_iff : RH_zeta ↔ TDLean.Zeta.RiemannHypothesis := by
  have e : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
  constructor
  · intro h s h0 h1 hz
    rw [← e]
    exact h s h0 (sub_ne_zero.2 (Ne.symm h1)) (by rw [zetaC_eq_zetaCont]; exact hz)
  · intro h s h0 h1 hz
    rw [e]
    refine h s h0 (fun hc => h1 (by rw [hc]; ring)) ?_
    rw [← zetaC_eq_zetaCont s h0 h1]; exact hz

/-- The two Rocq statements are equivalent: `RiemannHypothesis ↔ RH_zeta`. Neither is proved. -/
theorem RiemannHypothesis_iff_RH_zeta : RiemannHypothesis ↔ RH_zeta := by
  rw [RH_zeta_iff]
  have e : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
  constructor
  · intro h s h0 h1 hz
    rw [← e]; exact h s ((XiC_eq_zero_iff_zetaCont h0 h1).2 hz)
  · intro h z hz
    have hs := XiC_zeros_in_open_strip hz
    rw [e]
    exact h z hs.1 (ne_one_of_XiC_eq_zero hz)
      ((XiC_eq_zero_iff_zetaCont hs.1 (ne_one_of_XiC_eq_zero hz)).1 hz)

/-- `RiemannHypothesis ↔ TDLean.Zeta.RiemannHypothesis`. Neither is proved. -/
theorem RiemannHypothesis_iff : RiemannHypothesis ↔ TDLean.Zeta.RiemannHypothesis :=
  RiemannHypothesis_iff_RH_zeta.trans RH_zeta_iff

end TDLean.Spectral.RiemannHypothesisXi
