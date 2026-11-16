/-
  TDLean.PureReal.CRH308K6308 -- **H288: rows `132`–`153` of the pairwise separation `keyW3` of the RH-to-308 assembly,
  with no axioms at all** (the pure version of `TDLean.Constructive.CxRH308K6`; one kernel call).

  Guards: `TDLean/Audit/PureRealWave335.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRH308T308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

namespace C

theorem keyW3_b6 : ∀ r, r < 22 → keyRowW (6 * 22 + r) = true := by decide +kernel

end C

end TDLean.PureReal
