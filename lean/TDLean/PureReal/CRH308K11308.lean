/-
  TDLean.PureReal.CRH308K11308 -- **H293: rows `242`–`263` of the pairwise separation `keyW3` of the RH-to-308 assembly,
  with no axioms at all** (the pure version of `TDLean.Constructive.CxRH308K11`; one kernel call).

  Guards: `TDLean/Audit/PureRealWave340.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRH308T308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

namespace C

theorem keyW3_b11 : ∀ r, r < 22 → keyRowW (11 * 22 + r) = true := by decide +kernel

end C

end TDLean.PureReal
