/-
  TDLean.Spectral.HilbertPolyaCapstone

  ORACLE: spectral-theory/HilbertPolyaCapstone.v

  WHAT THE ROCQ FILE PROVES. A packaging file; no new mathematics.
  * `berry_keating_summary`: the conjunction of eight results proved elsewhere —
    `Bxi(−t) = Bxi t` (`DilationBoundary.Bxi_even`); `crit t` lies on `Re z = ½`
    (`Bxi_no_offaxis_zero`); `icayley u` is real for `|u| = 1`, `u ≠ 1`
    (`SelfAdjointExtension.extension_spectrum_real`); `Bxi t = 0 ↔ Wxi t = −1`
    (`WeylFunction.zeros_are_Dirichlet_phase`); `Bxi t ≠ 0 → Smat t = 1`
    (`scattering_trivial`); `Im z > 0 → |cayley z|² < 1` (`WeylHerglotz.cayley_herglotz`);
    `cayley : ℝ → U(1) \ {1}` is a bijection (`phase_ordinate_bijection`); a sign change
    `Ξ(a) < 0 < Ξ(b)` gives `Wxi t = −1` in `(a, b)` (`WeylWinding.weyl_halfwinding_up`).
  * `extension_target_refines_dilation_target`: `hp_target_via_extension →
    hilbert_polya_target`.
  * `hilbert_polya_open := hp_target_via_extension` (a definition).
  * `rh_conditional_realization`: IF `RH_XiC`, every zero `z` of `XiC` is `crit (Im z)` with
    `spec Bxi (Im z)` (`BerryKeatingDilation.RH_zeros_are_Bxi_spectrum`).
  All 3 Rocq results and the definition are ported with their names.

  WHAT IS NOT PROVED. Neither the Riemann hypothesis nor the Hilbert–Pólya conjecture. No
  operator whose spectrum is the zeros of `ξ` is constructed. `RH_XiC` (`= RiemannHypothesisXi.
  RiemannHypothesis`) is a `def … : Prop`, unproved; `rh_conditional_realization` is
  conditional on it, and that hypothesis is the only unproved one in this file.

  FINDINGS.
  * The eight conjuncts of `berry_keating_summary` are true and unconditional, but none says
    anything about zeros off the critical line. The second ("no zero off the reflection axis")
    is misnamed: its hypothesis is unused and the conclusion holds for every `t` because
    `crit t = ½ + it` by definition (`DilationBoundary.crit_on_axis`). The third is Möbius
    algebra, the fifth is the functional equation, the last is conditional on sign hypotheses.
  * `extension_target_refines_dilation_target` is in fact an equivalence
    (`SelfAdjointExtension.hp_target_via_extension_iff_hilbert_polya_target`).
  * **The "single remaining open step" is not open.** `hilbert_polya_open` is equivalent to
    "`Ξ` has a real zero" (`hilbert_polya_open_iff`), which is kernel-checked
    (`XirSignChange.xir_zero_14_15`), so `hilbert_polya_open_holds` is a theorem. It is a
    statement about one zero of `ζ` on the critical line, not a spectral realisation and not RH.
  * Non-vacuity beyond Rocq: the sign-change hypotheses of the last conjunct are met on
    `(15, 22)` (`halfwinding_15_22`, from kernel-checked `Ξ(15) < 0 < Ξ(22)`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.SelfDualCenter
import TDLean.Spectral.BerryKeatingDilation
import TDLean.Spectral.DilationBoundary
import TDLean.Spectral.SelfAdjointExtension
import TDLean.Spectral.WeylFunction
import TDLean.Spectral.WeylHerglotz
import TDLean.Spectral.ZeroCounting
import TDLean.Spectral.WeylWinding
import TDLean.Spectral.XirSignChange
import TDLean.Spectral.SecondZeroChk22

namespace TDLean.Spectral.HilbertPolyaCapstone

open Complex
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CoherenceSingularity (crit xir Sbar RH_XiC)
open TDLean.Spectral.BerryKeatingDilation (spec Bxi hilbert_polya_target)
open TDLean.Spectral.SelfAdjointExtension (cayley icayley U1 ext_point hp_target_via_extension)
open TDLean.Spectral.WeylFunction (Wxi uDir Smat)

/-! ## A. The proved results, packaged -/

/-- ORACLE: spectral-theory/HilbertPolyaCapstone.v : berry_keating_summary.
Eight unconditional results proved elsewhere, as one conjunction. None concerns zeros off the
critical line; the second holds for every `t` (its hypothesis is unused). -/
theorem berry_keating_summary :
    (∀ t, Bxi (-t) = Bxi t)
    ∧ (∀ t, spec Bxi t → Sbar (crit t) = crit t ∧ 1 - crit t = starRingEnd ℂ (crit t))
    ∧ (∀ u, U1 u → u ≠ 1 → ∃ r : ℝ, icayley u = (r : ℂ))
    ∧ (∀ t, spec Bxi t ↔ Wxi t = uDir)
    ∧ (∀ t, Bxi t ≠ 0 → Smat t = 1)
    ∧ (∀ z : ℂ, 0 < z.im → normSq (cayley z) < 1)
    ∧ (∀ u, U1 u → u ≠ 1 →
        cayley (ext_point u) = u ∧ ∀ t : ℝ, cayley t = u → t = ext_point u)
    ∧ (∀ a b : ℝ, a < b → xir a < 0 → 0 < xir b →
        ∃ t, (a < t ∧ t < b) ∧ Wxi t = uDir ∧ 0 < (Wxi a).im ∧ (Wxi b).im < 0) :=
  ⟨DilationBoundary.Bxi_even, DilationBoundary.Bxi_no_offaxis_zero,
    SelfAdjointExtension.extension_spectrum_real, WeylFunction.zeros_are_Dirichlet_phase,
    WeylFunction.scattering_trivial, WeylHerglotz.cayley_herglotz,
    WeylHerglotz.phase_ordinate_bijection, WeylWinding.weyl_halfwinding_up⟩

/-- Beyond Rocq: the last conjunct is not vacuous. `Ξ(15) < 0 < Ξ(22)` (kernel-checked), so
`Wxi t = −1` for some `t ∈ (15, 22)`. -/
theorem halfwinding_15_22 :
    ∃ t, (15 < t ∧ t < 22) ∧ Wxi t = uDir ∧ 0 < (Wxi 15).im ∧ (Wxi 22).im < 0 :=
  berry_keating_summary.2.2.2.2.2.2.2 15 22 (by norm_num) XirSignChange.xir_15_neg
    SecondZeroChk22.xir_22_pos

/-! ## B. The extension target and the dilation target -/

/-- ORACLE: spectral-theory/HilbertPolyaCapstone.v : extension_target_refines_dilation_target.
`hp_target_via_extension → hilbert_polya_target` (an equivalence, see the next theorem). -/
theorem extension_target_refines_dilation_target :
    hp_target_via_extension → hilbert_polya_target := by
  rintro ⟨u, -, -, Hspec, Hsurj⟩
  exact ⟨SelfAdjointExtension.zord_of_phase u, Hspec, Hsurj⟩

/-- Beyond Rocq: the two targets are equivalent. -/
theorem extension_target_iff_dilation_target :
    hp_target_via_extension ↔ hilbert_polya_target :=
  SelfAdjointExtension.hp_target_via_extension_iff_hilbert_polya_target

/-! ## C. The "open step" -/

/-- ORACLE (definition): spectral-theory/HilbertPolyaCapstone.v : hilbert_polya_open.
Rocq calls this the single remaining open step. It is equivalent to "`Ξ` has a real zero"
(`hilbert_polya_open_iff`) and is proved (`hilbert_polya_open_holds`). It is neither RH nor
the Hilbert–Pólya conjecture. -/
def hilbert_polya_open : Prop := hp_target_via_extension

/-- Beyond Rocq: `hilbert_polya_open ↔ ∃ t, Ξ(t) = 0`. -/
theorem hilbert_polya_open_iff : hilbert_polya_open ↔ ∃ t : ℝ, xir t = 0 :=
  SelfAdjointExtension.hp_target_via_extension_iff

/-- Beyond Rocq, **the Rocq "open step" holds**: from the kernel-checked zero of `Ξ` in
`(14, 15)` (`XirSignChange.xir_zero_14_15`). One zero of `ζ` on the critical line; not RH. -/
theorem hilbert_polya_open_holds : hilbert_polya_open :=
  XirSignChange.hp_target_via_extension_holds

/-- ORACLE: spectral-theory/HilbertPolyaCapstone.v : rh_conditional_realization.
CONDITIONAL on `RH_XiC` (the Riemann hypothesis for `XiC`, unproved): every zero `z` of `XiC`
is `crit (Im z)` and `Im z` is in the zero set of `Bxi`. -/
theorem rh_conditional_realization (HRH : RH_XiC) (z : ℂ) (hz : XiC z = 0) :
    z = crit z.im ∧ spec Bxi z.im :=
  BerryKeatingDilation.RH_zeros_are_Bxi_spectrum HRH z hz

end TDLean.Spectral.HilbertPolyaCapstone
