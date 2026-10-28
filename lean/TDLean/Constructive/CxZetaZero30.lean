/-
  TDLean.Constructive.CxZetaZero30 -- **the sixth zero of `ζ` on the critical line, from the certificates**
  (W573 instance): `Ξ(30) ≤ 0` and `Ξ(31) ≥ 0` from the boxes of `ζ(½ + 30i)`, `ζ(½ + 31i)` (W571) and the phase
  brackets `B(30)`, `B(31)` (W572) through `Cx.xi_nonpos_of_boxes`/`Cx.xi_nonneg_of_boxes`, hence a zero of
  `ζ(½ + iγ)` with `γ ∈ [30, 31]` (`Cx.zero_between`; the zero is `γ₆ ≈ 30.4249`). The first zero obtained by the
  `Z(t)` route rather than the theta model.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZSign
import TDLean.Constructive.CxZetaHalf30
import TDLean.Constructive.CxZetaHalf31
import TDLean.Constructive.CxPhaseHalf30
import TDLean.Constructive.CxPhaseHalf31

namespace TDLean.Constructive

open Q

namespace Cx

/-- The box of `ζ(½ + 30i)`. -/
abbrev zb30 : ZBox := ((⟨-122507, 1000000, by decide⟩, ⟨-118753, 1000000, by decide⟩),
  (⟨-585581, 1000000, by decide⟩, ⟨-145457, 250000, by decide⟩))
/-- The box of `ζ(½ + 31i)`. -/
abbrev zb31 : ZBox := ((⟨522419, 1000000, by decide⟩, ⟨526233, 1000000, by decide⟩),
  (⟨4243, 12500, by decide⟩, ⟨343253, 1000000, by decide⟩))

theorem zline30_box : InZB (zLine (R.ofQ t30)) zb30 :=
  ⟨zeta_half30.1, zeta_half30.2.1, zeta_half30.2.2.1, zeta_half30.2.2.2⟩
theorem zline31_box : InZB (zLine (R.ofQ t31)) zb31 :=
  ⟨zeta_half31.1, zeta_half31.2.1, zeta_half31.2.2.1, zeta_half31.2.2.2⟩

/-- **`Ξ(30) ≤ 0`**: `phX(30) ∈ [0.58, 0.62]`. -/
theorem xi30_nonpos : R.Le (RXi (R.ofQ t30)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 1) phase_half30 zline30_box (by decide +kernel) (by decide +kernel)

/-- **`Ξ(31) ≥ 0`**: `phX(31) ∈ [−0.64, −0.60]`. -/
theorem xi31_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t31)) :=
  xi_nonneg_of_boxes (m := 0) (k := 1) phase_half31 zline31_box (by decide +kernel) (by decide +kernel)

/-- **The sixth zero**: `ζ(½ + iγ) = 0` for some `γ ∈ [30, 31]`. -/
theorem zeta_zero_30_31 : ∃ γ : R, R.Le (R.ofQ t30) γ ∧ R.Le γ (R.ofQ t31) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 31) (by decide) (by decide) (Or.inl ⟨xi30_nonpos, xi31_nonneg⟩)

end Cx

end TDLean.Constructive
