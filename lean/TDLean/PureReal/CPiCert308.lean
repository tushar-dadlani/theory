/-
  TDLean.PureReal.CPiCert308 -- **H340: `π/2 ≤ 1.5707963268`, with no axioms at all** (the parts of
  `TDLean.Constructive.CxPiCert` the height-308 chain uses): the bound `C.qpiU` and `C.piHalf_le_cert`, from the
  certified bracket `π/2 ≤ qpiU2` of `PiDef` (in place of the Taylor certificates `cos_qpiU_neg`, ... of the constructive
  tower).

  Guards: `TDLean/Audit/PureRealWave440.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTuringFarN308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `1.5707963268`. -/
abbrev qpiU : Q := Q.frac (Z.ofNat 15707963268) 9999999999

/-- **`π/2 ≤ 1.5707963268`.** -/
theorem piHalf_le_cert : R.Le R.piHalf (R.ofQ qpiU) :=
  R.le_trans PiT.z_hi (R.ofQ_le (by decide))

end C

end TDLean.PureReal
