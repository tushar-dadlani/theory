/-
  TDLean.PureReal.CRH308K9308 -- **H291: rows `198`–`219` of the pairwise separation `keyW3` of the RH-to-308 assembly,
  with no axioms at all** (the pure version of `TDLean.Constructive.CxRH308K9`; one kernel call).

  Guards: `TDLean/Audit/PureRealWave338.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRH308T308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

namespace C

theorem keyW3_b9 : ∀ r, r < 22 → keyRowW (9 * 22 + r) = true := by decide +kernel

end C

end TDLean.PureReal
