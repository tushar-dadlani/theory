/-
  TDLean.Constructive.CxRH308K11 -- rows `242`–`263` of the pairwise separation `keyW3` (W739, one kernel call).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRH308A

namespace TDLean.Constructive

namespace Cx

theorem keyW3_b11 : ∀ r, r < 22 → keyRowW (11 * 22 + r) = true := by decide +kernel

end Cx

end TDLean.Constructive
