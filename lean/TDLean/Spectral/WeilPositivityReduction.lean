/-
  TDLean.Spectral.WeilPositivityReduction

  ORACLE: spectral-theory/WeilPositivityReduction.v

  WHAT THE ROCQ FILE PROVES.
  * A. `line_defect z = (2 Re z − 1)²` is `≥ 0` and vanishes iff `Re z = ½`
    (`line_defect_nonneg`, `line_defect_zero_iff`). No zero of anything is involved.
  * B. A zero `z` of `XiC` with `Re z ≠ ½` gives zeros at `z, 1 − z, z̄, 1 − z̄` and
    `line_defect z > 0` (`offline_zero_quadruple`): `ZetaZeroQuadruple.XiC_zero_quadruple`
    plus A. No off-line zero is exhibited (none is known).
  * C. In a Rocq `Section` with variables `rho : ℕ → ℂ`, `Wform : (ℕ → ℝ) → ℝ` and hypotheses
      `rho_zero`  : every `rho n` is a zero of `XiC`,
      `rho_onto`  : every zero of `XiC` is some `rho n`,
      `W_sos_of_RH` : `(∀ n, Re (rho n) = ½) → ∀ f, 0 ≤ Wform f`,
      `W_neg_of_offline` : `(∃ n, Re (rho n) ≠ ½) → ∃ f, Wform f < 0`,
    it proves `(∀ z, XiC z = 0 → Re z = ½) ↔ WeilPositive` (`RH_iff_WeilPositive`), with
    `WeilPositive := ∀ f, 0 ≤ Wform f`, its one-sided form (`weil_positive_iff_no_left`, via
    `SpectralReflectionBridge.RH_iff_no_left`) and the bundle `weil_positivity_reduction`.
    Here the Section hypotheses are explicit arguments. All 6 results and `line_defect`,
    `WeilPositive` are ported with their names.

  THE RIEMANN HYPOTHESIS IS NOT PROVED, and neither is any Weil positivity statement.
  `WeilPositive Wform` is nonnegativity of an ARBITRARY functional `Wform` on sequences
  `ℕ → ℝ`; it is not Weil's quadratic form (no explicit formula, no test functions, no
  convolution `f ∗ f*` appears anywhere). Nothing is proved about any concrete `Wform`.

  FINDINGS — THE REDUCTION IS CIRCULAR. Given `rho_zero`, `rho_onto`, the two `W` hypotheses
  together are EQUIVALENT to the conclusion `RH ↔ WeilPositive Wform`
  (`W_hyps_iff_conclusion`): the theorem only repackages its assumptions, as the Rocq header
  itself admits ("a ROUTING result"). Any Prop can play RH's role with a matching `Wform`:
  `Wtriv := fun _ => if RH then 0 else −1` satisfies both `W` hypotheses
  (`Wtriv_sos_of_RH`, `Wtriv_neg_of_offline`) for every enumeration `rho`, so the hypotheses
  carry no analytic information. Moreover `rho_zero` alone asserts that `XiC` HAS a zero
  (`exists_zero_of_rho_zero`), which the repository does not prove; so the Section
  hypotheses are not dischargeable here (the header's `XiEnumOnto` is not ported/used).
  A and B are true, unconditional and elementary.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `line_defect_eq_dist_sq`: `line_defect z = dist z (1 − z̄)²`, the squared distance from `z`
    to its mirror image `TDLean.Zeta.refl z` across the critical line.
  * `RH_iff_WeilPositive'`: the left side is `RiemannHypothesisXi.RiemannHypothesis`, which is
    equivalent to `TDLean.Zeta.RiemannHypothesis` (all unproved).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.ZetaZeroPairing
import TDLean.Spectral.ZetaZeroQuadruple
import TDLean.Spectral.SpectralReflectionBridge

namespace TDLean.Spectral.WeilPositivityReduction

open Complex TDLean.Spectral.RiemannXiEntire

local notation "cj" => starRingEnd ℂ

/-! ## A. The per-zero scalar `line_defect` -/

/-- ORACLE (definition): spectral-theory/WeilPositivityReduction.v : line_defect.
`(2 Re z − 1)²`. -/
def line_defect (z : ℂ) : ℝ := (2 * z.re - 1) ^ 2

/-- ORACLE: spectral-theory/WeilPositivityReduction.v : line_defect_nonneg. -/
theorem line_defect_nonneg (z : ℂ) : 0 ≤ line_defect z := sq_nonneg _

/-- ORACLE: spectral-theory/WeilPositivityReduction.v : line_defect_zero_iff.
`line_defect z = 0 ↔ Re z = ½` (every `z`; no zeros involved). -/
theorem line_defect_zero_iff (z : ℂ) : line_defect z = 0 ↔ z.re = 2⁻¹ := by
  rw [line_defect, sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- `line_defect z` is the squared distance from `z` to its mirror `1 − z̄` across the line. -/
theorem line_defect_eq_dist_sq (z : ℂ) : line_defect z = dist z (TDLean.Zeta.refl z) ^ 2 := by
  have h : z - TDLean.Zeta.refl z = ((2 * z.re - 1 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [TDLean.Zeta.refl]; ring
  rw [dist_eq_norm, h, Complex.norm_real, Real.norm_eq_abs, sq_abs, line_defect]

/-! ## B. An off-line zero comes with its Klein four-group -/

/-- ORACLE: spectral-theory/WeilPositivityReduction.v : offline_zero_quadruple.
A zero `z` of `XiC` off the line gives zeros at `z, 1 − z, z̄, 1 − z̄` and
`line_defect z > 0`. Conditional: no off-line zero is exhibited. -/
theorem offline_zero_quadruple (z : ℂ) (Hz : XiC z = 0) (Hne : z.re ≠ 2⁻¹) :
    XiC z = 0 ∧ XiC (1 - z) = 0 ∧ XiC (cj z) = 0 ∧ XiC (1 - cj z) = 0 ∧
      0 < line_defect z := by
  obtain ⟨H1, H2, H3, H4⟩ := ZetaZeroQuadruple.XiC_zero_quadruple z Hz
  refine ⟨H1, H2, H3, H4, lt_of_le_of_ne (line_defect_nonneg z) fun h => ?_⟩
  exact Hne ((line_defect_zero_iff z).1 h.symm)

/-! ## C. The Section: a hypothesis-gated (circular) "criterion" -/

/-- ORACLE (definition): spectral-theory/WeilPositivityReduction.v : WeilPositive.
`∀ f, 0 ≤ Wform f` for an ARBITRARY functional `Wform` on sequences. Not Weil's form; a
statement only, proved for no `Wform` related to `ζ`. -/
def WeilPositive (Wform : (ℕ → ℝ) → ℝ) : Prop := ∀ f, 0 ≤ Wform f

section Weil

variable (rho : ℕ → ℂ) (rho_zero : ∀ n, XiC (rho n) = 0)
  (rho_onto : ∀ z, XiC z = 0 → ∃ n, z = rho n) (Wform : (ℕ → ℝ) → ℝ)
  (W_sos_of_RH : (∀ n, (rho n).re = 2⁻¹) → ∀ f, 0 ≤ Wform f)
  (W_neg_of_offline : (∃ n, (rho n).re ≠ 2⁻¹) → ∃ f, Wform f < 0)

include rho_zero rho_onto W_sos_of_RH W_neg_of_offline in
/-- ORACLE: spectral-theory/WeilPositivityReduction.v : RH_iff_WeilPositive.
Under the four Section hypotheses, `(∀ z, XiC z = 0 → Re z = ½) ↔ WeilPositive Wform`.
CIRCULAR: the hypotheses are equivalent to this conclusion (`W_hyps_iff_conclusion`). -/
theorem RH_iff_WeilPositive : (∀ z, XiC z = 0 → z.re = 2⁻¹) ↔ WeilPositive Wform := by
  constructor
  · intro HRH
    exact W_sos_of_RH fun n => HRH (rho n) (rho_zero n)
  · intro HW z Hz
    by_contra Hne
    obtain ⟨n, rfl⟩ := rho_onto z Hz
    obtain ⟨f, Hf⟩ := W_neg_of_offline ⟨n, Hne⟩
    exact absurd (HW f) (not_le.2 Hf)

include rho_zero rho_onto W_sos_of_RH W_neg_of_offline in
/-- ORACLE: spectral-theory/WeilPositivityReduction.v : weil_positive_iff_no_left.
Under the Section hypotheses, `WeilPositive Wform ↔ ∀ z, XiC z = 0 → ½ ≤ Re z`. -/
theorem weil_positive_iff_no_left :
    WeilPositive Wform ↔ ∀ z, XiC z = 0 → 2⁻¹ ≤ z.re :=
  (RH_iff_WeilPositive rho rho_zero rho_onto Wform W_sos_of_RH W_neg_of_offline).symm.trans
    SpectralReflectionBridge.RH_iff_no_left

include rho_zero rho_onto W_sos_of_RH W_neg_of_offline in
/-- ORACLE: spectral-theory/WeilPositivityReduction.v : weil_positivity_reduction.
The bundle of A, B and the two (hypothesis-gated, circular) equivalences of C. -/
theorem weil_positivity_reduction :
    (∀ z, 0 ≤ line_defect z)
    ∧ (∀ z, line_defect z = 0 ↔ z.re = 2⁻¹)
    ∧ (∀ z, XiC z = 0 → z.re ≠ 2⁻¹ →
        XiC (1 - z) = 0 ∧ XiC (cj z) = 0 ∧ 0 < line_defect z)
    ∧ ((∀ z, XiC z = 0 → z.re = 2⁻¹) ↔ WeilPositive Wform)
    ∧ (WeilPositive Wform ↔ ∀ z, XiC z = 0 → 2⁻¹ ≤ z.re) := by
  refine ⟨line_defect_nonneg, line_defect_zero_iff, fun z Hz Hne => ?_,
    RH_iff_WeilPositive rho rho_zero rho_onto Wform W_sos_of_RH W_neg_of_offline,
    weil_positive_iff_no_left rho rho_zero rho_onto Wform W_sos_of_RH W_neg_of_offline⟩
  obtain ⟨-, H2, H3, -, H5⟩ := offline_zero_quadruple z Hz Hne
  exact ⟨H2, H3, H5⟩

end Weil

/-! ## Findings: the reduction is circular and the hypotheses are content-free -/

/-- The conclusion is the RH Prop of the repository (`RiemannHypothesisXi`, unproved). -/
theorem RH_iff_WeilPositive' (rho : ℕ → ℂ) (rho_zero : ∀ n, XiC (rho n) = 0)
    (rho_onto : ∀ z, XiC z = 0 → ∃ n, z = rho n) (Wform : (ℕ → ℝ) → ℝ)
    (W_sos_of_RH : (∀ n, (rho n).re = 2⁻¹) → ∀ f, 0 ≤ Wform f)
    (W_neg_of_offline : (∃ n, (rho n).re ≠ 2⁻¹) → ∃ f, Wform f < 0) :
    RiemannHypothesisXi.RiemannHypothesis ↔ WeilPositive Wform :=
  RH_iff_WeilPositive rho rho_zero rho_onto Wform W_sos_of_RH W_neg_of_offline

/-- **Circularity.** Given `rho_zero`, `rho_onto`, the two `W` hypotheses hold IFF the
conclusion `RH ↔ WeilPositive Wform` does. The theorem adds nothing to its assumptions. -/
theorem W_hyps_iff_conclusion (rho : ℕ → ℂ) (rho_zero : ∀ n, XiC (rho n) = 0)
    (rho_onto : ∀ z, XiC z = 0 → ∃ n, z = rho n) (Wform : (ℕ → ℝ) → ℝ) :
    (((∀ n, (rho n).re = 2⁻¹) → ∀ f, 0 ≤ Wform f) ∧
      ((∃ n, (rho n).re ≠ 2⁻¹) → ∃ f, Wform f < 0)) ↔
    ((∀ z, XiC z = 0 → z.re = 2⁻¹) ↔ WeilPositive Wform) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact RH_iff_WeilPositive rho rho_zero rho_onto Wform h1 h2
  · intro h
    refine ⟨fun hn => h.1 fun z hz => ?_, fun ⟨n, hn⟩ => ?_⟩
    · obtain ⟨n, rfl⟩ := rho_onto z hz
      exact hn n
    · by_contra hc
      push_neg at hc
      exact hn (h.2 hc (rho n) (rho_zero n))

/-- The trivial functional `0` if RH, `−1` otherwise (classical; it decides nothing). -/
noncomputable def Wtriv : (ℕ → ℝ) → ℝ :=
  fun _ => by classical exact if RiemannHypothesisXi.RiemannHypothesis then 0 else -1

/-- `Wtriv` satisfies `W_sos_of_RH` for every `rho` enumerating the zeros. -/
theorem Wtriv_sos_of_RH (rho : ℕ → ℂ) (rho_onto : ∀ z, XiC z = 0 → ∃ n, z = rho n) :
    (∀ n, (rho n).re = 2⁻¹) → ∀ f, 0 ≤ Wtriv f := by
  intro h f
  have hRH : RiemannHypothesisXi.RiemannHypothesis := fun z hz => by
    obtain ⟨n, rfl⟩ := rho_onto z hz
    exact h n
  simp [Wtriv, hRH]

/-- `Wtriv` satisfies `W_neg_of_offline` for every `rho` listing zeros. -/
theorem Wtriv_neg_of_offline (rho : ℕ → ℂ) (rho_zero : ∀ n, XiC (rho n) = 0) :
    (∃ n, (rho n).re ≠ 2⁻¹) → ∃ f, Wtriv f < 0 := by
  rintro ⟨n, hn⟩
  have hRH : ¬ RiemannHypothesisXi.RiemannHypothesis := fun h => hn (h _ (rho_zero n))
  exact ⟨fun _ => 0, by simp [Wtriv, hRH]⟩

/-- `rho_zero` alone asserts that `XiC` has a zero — not proved in the repository. -/
theorem exists_zero_of_rho_zero (rho : ℕ → ℂ) (rho_zero : ∀ n, XiC (rho n) = 0) :
    ∃ z, XiC z = 0 := ⟨rho 0, rho_zero 0⟩

end TDLean.Spectral.WeilPositivityReduction
