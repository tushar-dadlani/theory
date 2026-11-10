/-
  TDLean.Constructive.CxRH308K9 -- rows `198`–`219` of the pairwise separation `keyW3` (W739, one kernel call).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRH308A

namespace TDLean.Constructive

namespace Cx

theorem keyW3_b9 : ∀ r, r < 22 → keyRowW (9 * 22 + r) = true := by decide +kernel

end Cx

end TDLean.Constructive
