/-
  TDLean.PureReal.CRH308K1308 -- **H283: rows `22`–`43` of the pairwise separation `keyW3` of the RH-to-308 assembly,
  with no axioms at all** (the pure version of `TDLean.Constructive.CxRH308K1`; one kernel call).

  Guards: `TDLean/Audit/PureRealWave330.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRH308T308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

namespace C

theorem keyW3_b1 : ∀ r, r < 22 → keyRowW (1 * 22 + r) = true := by decide +kernel

end C

end TDLean.PureReal
