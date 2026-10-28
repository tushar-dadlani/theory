/-
  TDLean.Constructive.CxThetaMom -- **the certified moments at the four centres** (`Cx.mom_cert0` …
  `Cx.mom_cert3`), `Cx.mom_cert` of W280 applied to the checked runs `datP0` … `datP3` of `CxThPAll`.
  Split off from `CxThetaCoef` in W566 so that the model modules do not import the certificate files.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaCoef
import TDLean.Constructive.CxThPAll

namespace TDLean.Constructive

open Q

namespace Cx

/-- The certified moments at the centre `1/4 + 15i/8`. -/
theorem mom_cert0 (k : Nat) :
    InB (momC k G0 bC0 datP0) (momQ k (momS k (fun p => p.2.1.1) datP0)) (momQ k (momS k (fun p => p.2.1.2) datP0))
        (sE0 * qpw 3 k * mq 2000) ∧
      InB (momC k G1 bC0 datP0) (momQ k (momS k (fun p => p.2.2.1.1) datP0)) (momQ k (momS k (fun p => p.2.2.1.2) datP0))
        (sE1 * qpw 3 k * mq 2000) ∧
      InB (momC k G2 bC0 datP0) (momQ k (momS k (fun p => p.2.2.2.1) datP0)) (momQ k (momS k (fun p => p.2.2.2.2) datP0))
        (sE2 * qpw 3 k * mq 2000) :=
  mom_cert datP0_ok datP0_len k
/-- The certified moments at the centre `1/4 + 45i/8`. -/
theorem mom_cert1 (k : Nat) :
    InB (momC k G0 bC1 datP1) (momQ k (momS k (fun p => p.2.1.1) datP1)) (momQ k (momS k (fun p => p.2.1.2) datP1))
        (sE0 * qpw 3 k * mq 2000) ∧
      InB (momC k G1 bC1 datP1) (momQ k (momS k (fun p => p.2.2.1.1) datP1)) (momQ k (momS k (fun p => p.2.2.1.2) datP1))
        (sE1 * qpw 3 k * mq 2000) ∧
      InB (momC k G2 bC1 datP1) (momQ k (momS k (fun p => p.2.2.2.1) datP1)) (momQ k (momS k (fun p => p.2.2.2.2) datP1))
        (sE2 * qpw 3 k * mq 2000) :=
  mom_cert datP1_ok datP1_len k

/-- The certified moments at the centre `1/4 + 101i/8` (W566). -/
theorem mom_cert3 (k : Nat) :
    InB (momC k G0 bC3 datP3) (momQ k (momS k (fun p => p.2.1.1) datP3)) (momQ k (momS k (fun p => p.2.1.2) datP3))
        (sE0 * qpw 3 k * mq 2000) ∧
      InB (momC k G1 bC3 datP3) (momQ k (momS k (fun p => p.2.2.1.1) datP3)) (momQ k (momS k (fun p => p.2.2.1.2) datP3))
        (sE1 * qpw 3 k * mq 2000) ∧
      InB (momC k G2 bC3 datP3) (momQ k (momS k (fun p => p.2.2.2.1) datP3)) (momQ k (momS k (fun p => p.2.2.2.2) datP3))
        (sE2 * qpw 3 k * mq 2000) :=
  mom_cert datP3_ok datP3_len k

/-- The certified moments at the centre `1/4 + 75i/8` (W564). -/
theorem mom_cert2 (k : Nat) :
    InB (momC k G0 bC2 datP2) (momQ k (momS k (fun p => p.2.1.1) datP2)) (momQ k (momS k (fun p => p.2.1.2) datP2))
        (sE0 * qpw 3 k * mq 2000) ∧
      InB (momC k G1 bC2 datP2) (momQ k (momS k (fun p => p.2.2.1.1) datP2)) (momQ k (momS k (fun p => p.2.2.1.2) datP2))
        (sE1 * qpw 3 k * mq 2000) ∧
      InB (momC k G2 bC2 datP2) (momQ k (momS k (fun p => p.2.2.2.1) datP2)) (momQ k (momS k (fun p => p.2.2.2.2) datP2))
        (sE2 * qpw 3 k * mq 2000) :=
  mom_cert datP2_ok datP2_len k

end Cx

end TDLean.Constructive
