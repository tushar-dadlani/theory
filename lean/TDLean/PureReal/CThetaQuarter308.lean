/-
  TDLean.PureReal.CThetaQuarter308 -- **H349: the lower cut of `Θ/2` is inhabited below `1/4`, with no axioms at all**
  (`C.zcut_quarter`, from `TDLean.Constructive.CxThetaCut`, W809): `1/4 − 1/(k+1)` is in `C.ZCut` for every `k`, by
  the zero `ρ₁` on the critical line (`C.rho15_zero`, height `14.13`). A leaf module: it is the only part of the cut
  that needs the RH-to-15 certificates.

  Guards: `TDLean/Audit/PureRealWave449.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaCut308
import TDLean.PureReal.CRH15

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- **The cut is inhabited below `1/4`**: `1/4 − 1/(k+1)` is a member, by the zero `ρ₁` on the line. -/
theorem zcut_quarter (k : Nat) : ZCut (invSucc 3 + -invSucc k) :=
  ⟨rho15, rho15_zero, k, R.ofQ_le (Q.le_of_eqv (by pring))⟩

end C

end TDLean.PureReal
