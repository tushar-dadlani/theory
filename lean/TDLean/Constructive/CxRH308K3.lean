/-
  TDLean.Constructive.CxRH308K3 -- rows `66`–`87` of the pairwise separation `keyW3` (W739, one kernel call).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRH308A

namespace TDLean.Constructive

namespace Cx

theorem keyW3_b3 : ∀ r, r < 22 → keyRowW (3 * 22 + r) = true := by decide +kernel

end Cx

end TDLean.Constructive
