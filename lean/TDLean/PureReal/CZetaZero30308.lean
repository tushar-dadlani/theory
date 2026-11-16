/-
  TDLean.PureReal.CZetaZero30308 -- **H270: the sixth zero of `ζ` on the critical line, from the certificates, with no axioms
  at all** (the parts of `TDLean.Constructive.CxZetaZero30` the height-308 chain uses): `Ξ(30) ≤ 0` and `Ξ(31) ≥ 0` from the
  pure boxes of `ζ(½ + 30i)`, `ζ(½ + 31i)` (`PZH30`, `PZH31`) and the pure phase brackets `B(30)`, `B(31)` (`PPH30`,
  `PPH31`), hence a zero of `ζ(½ + iγ)` with `γ ∈ [30, 31]`.

  Guards: `TDLean/Audit/PureRealWave317.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZSign308
import TDLean.PureReal.CHardyFin308
import TDLean.PureReal.PZH30
import TDLean.PureReal.PZH31
import TDLean.PureReal.PPH30
import TDLean.PureReal.PPH31

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

abbrev t30 : Q := PPZH30.tau
abbrev t31 : Q := PPZH31.tau

/-- The box of `ζ(½ + 30i)`. -/
abbrev zb30 : ZBox := ((-(Q.frac (Z.ofNat 122507) 999999), -(Q.frac (Z.ofNat 118753) 999999)), (-(Q.frac (Z.ofNat 585581) 999999), -(Q.frac (Z.ofNat 145457) 249999)))
/-- The box of `ζ(½ + 31i)`. -/
abbrev zb31 : ZBox := ((Q.frac (Z.ofNat 522419) 999999, Q.frac (Z.ofNat 526233) 999999), (Q.frac (Z.ofNat 4243) 12499, Q.frac (Z.ofNat 343253) 999999))

theorem zline30_box : InZB (zLine (R.ofQ t30)) zb30 :=
  ⟨PPZH30.zeta_half.1, PPZH30.zeta_half.2.1, PPZH30.zeta_half.2.2.1, PPZH30.zeta_half.2.2.2⟩
theorem zline31_box : InZB (zLine (R.ofQ t31)) zb31 :=
  ⟨PPZH31.zeta_half.1, PPZH31.zeta_half.2.1, PPZH31.zeta_half.2.2.1, PPZH31.zeta_half.2.2.2⟩

/-- **`Ξ(30) ≤ 0`**. -/
theorem xi30_nonpos : R.Le (RXi (R.ofQ t30)) (R.ofQ 0) :=
  xi_nonpos_of_boxes (m := 0) (k := 1) PPPH30.phase_half zline30_box (by decide +kernel) (by decide +kernel)

/-- **`Ξ(31) ≥ 0`**. -/
theorem xi31_nonneg : R.Le (R.ofQ 0) (RXi (R.ofQ t31)) :=
  xi_nonneg_of_boxes (m := 0) (k := 1) PPPH31.phase_half zline31_box (by decide +kernel) (by decide +kernel)

/-- **The sixth zero**: `ζ(½ + iγ) = 0` for some `γ ∈ [30, 31]`. -/
theorem zeta_zero_30_31 : ∃ γ : R, R.Le (R.ofQ t30) γ ∧ R.Le γ (R.ofQ t31) ∧ Eqv (zLine γ) (ofR (R.ofQ 0)) :=
  zero_between (by decide) (Tb := 31) (by decide) (by decide) (Or.inl ⟨xi30_nonpos, xi31_nonneg⟩)

end C

end TDLean.PureReal
