/-
  TDLean.Constructive.CxRH308K5 -- rows `110`–`131` of the pairwise separation `keyW3` (W739, one kernel call).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRH308A

namespace TDLean.Constructive

namespace Cx

theorem keyW3_b5 : ∀ r, r < 22 → keyRowW (5 * 22 + r) = true := by decide +kernel

end Cx

end TDLean.Constructive
