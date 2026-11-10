/-
  TDLean.Constructive.CxRH308K12 -- rows `264`–`285` of the pairwise separation `keyW3` (W739, one kernel call).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRH308A

namespace TDLean.Constructive

namespace Cx

theorem keyW3_b12 : ∀ r, r < 22 → keyRowW (12 * 22 + r) = true := by decide +kernel

end Cx

end TDLean.Constructive
