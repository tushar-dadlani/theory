/-
  TDLean.PureReal.CRH308K12308 -- **H294: rows `264`–`285` of the pairwise separation `keyW3` of the RH-to-308 assembly,
  with no axioms at all** (the pure version of `TDLean.Constructive.CxRH308K12`; one kernel call).

  Guards: `TDLean/Audit/PureRealWave341.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRH308T308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

namespace C

theorem keyW3_b12 : ∀ r, r < 22 → keyRowW (12 * 22 + r) = true := by decide +kernel

end C

end TDLean.PureReal
