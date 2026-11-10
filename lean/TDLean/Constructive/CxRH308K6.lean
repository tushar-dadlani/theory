/-
  TDLean.Constructive.CxRH308K6 -- rows `132`–`153` of the pairwise separation `keyW3` (W739, one kernel call).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRH308A

namespace TDLean.Constructive

namespace Cx

theorem keyW3_b6 : ∀ r, r < 22 → keyRowW (6 * 22 + r) = true := by decide +kernel

end Cx

end TDLean.Constructive
