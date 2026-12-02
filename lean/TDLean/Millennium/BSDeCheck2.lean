import TDLean.Millennium.BSDeCheck

/-! # Kernel checks of Birch's sums of the even family, part 2: `S2P p`, `250 < p < 500` (see `BSDeCheck`; split for memory). -/

namespace TDLean.Millennium.BSD.MCx

set_option maxRecDepth 100000

theorem ok2P_269 : (S2P 269).1 % 32 = 16 := by decide +kernel
theorem ok2P_277 : (S2P 277).1 % 32 = 16 := by decide +kernel
theorem ok2P_293 : (S2P 293).1 % 32 = 16 := by decide +kernel
theorem ok2P_317 : (S2P 317).1 % 32 = 16 := by decide +kernel
theorem ok2P_349 : (S2P 349).1 % 32 = 16 := by decide +kernel
theorem ok2P_373 : (S2P 373).1 % 32 = 16 := by decide +kernel
theorem ok2P_389 : (S2P 389).1 % 32 = 16 := by decide +kernel
theorem ok2P_397 : (S2P 397).1 % 32 = 16 := by decide +kernel
theorem ok2P_421 : (S2P 421).1 % 32 = 16 := by decide +kernel
theorem ok2P_461 : (S2P 461).1 % 32 = 16 := by decide +kernel

end TDLean.Millennium.BSD.MCx
