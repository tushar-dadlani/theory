/-
  TDLean.PureReal.CThetaMom -- **H134: the certified moments at the two centres of height 15, with no axioms at all**
  (the parts of `TDLean.Constructive.CxThetaMom` the RH chain uses): `C.mom_cert` of `TDLean.PureReal.CThetaCoef`
  applied to the checked runs `C.datP0` (`b = 15/8`) and `C.datP1` (`b = 45/8`) of `TDLean.PureReal.PThP0All` and
  `TDLean.PureReal.PThP1All` (**`C.mom_cert0`**, **`C.mom_cert1`**). The centres `75/8` and `101/8` of heights 22 and
  29 are not on the height-15 chain and are not ported.

  Guards: `TDLean/Audit/PureRealWave174.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaCoef
import TDLean.PureReal.PThP0All
import TDLean.PureReal.PThP1All

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- The certified moments at the centre `1/4 + 15i/8`. -/
theorem mom_cert0 (k : Nat) :
    InB (momC k G0 bC0 datP0) (momQ k (momS k (fun p => p.2.1.1) datP0)) (momQ k (momS k (fun p => p.2.1.2) datP0))
        (sE0 * qpw (qn 3) k * qn 2000) ∧
      InB (momC k G1 bC0 datP0) (momQ k (momS k (fun p => p.2.2.1.1) datP0)) (momQ k (momS k (fun p => p.2.2.1.2) datP0))
        (sE1 * qpw (qn 3) k * qn 2000) ∧
      InB (momC k G2 bC0 datP0) (momQ k (momS k (fun p => p.2.2.2.1) datP0)) (momQ k (momS k (fun p => p.2.2.2.2) datP0))
        (sE2 * qpw (qn 3) k * qn 2000) :=
  mom_cert datP0_ok datP0_len k

/-- The certified moments at the centre `1/4 + 45i/8`. -/
theorem mom_cert1 (k : Nat) :
    InB (momC k G0 bC1 datP1) (momQ k (momS k (fun p => p.2.1.1) datP1)) (momQ k (momS k (fun p => p.2.1.2) datP1))
        (sE0 * qpw (qn 3) k * qn 2000) ∧
      InB (momC k G1 bC1 datP1) (momQ k (momS k (fun p => p.2.2.1.1) datP1)) (momQ k (momS k (fun p => p.2.2.1.2) datP1))
        (sE1 * qpw (qn 3) k * qn 2000) ∧
      InB (momC k G2 bC1 datP1) (momQ k (momS k (fun p => p.2.2.2.1) datP1)) (momQ k (momS k (fun p => p.2.2.2.2) datP1))
        (sE2 * qpw (qn 3) k * qn 2000) :=
  mom_cert datP1_ok datP1_len k

end C

end TDLean.PureReal
