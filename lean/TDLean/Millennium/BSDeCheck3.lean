import TDLean.Millennium.BSDeCheck

/-! # Kernel checks of Birch's sums of the even family, part 3: `S2PQ p q`, `pq < 500` (see `BSDeCheck`; split for memory). -/

namespace TDLean.Millennium.BSD.MCx

set_option maxRecDepth 100000

theorem ok2PQ_5_13 : (S2PQ 5 13).1 % 128 = 64 := by decide +kernel
theorem ok2PQ_5_29 : (S2PQ 5 29).1 % 128 = 64 := by decide +kernel
theorem ok2PQ_5_37 : (S2PQ 5 37).1 % 128 = 64 := by decide +kernel
theorem ok2PQ_5_53 : (S2PQ 5 53).1 % 128 = 64 := by decide +kernel
theorem ok2PQ_5_61 : (S2PQ 5 61).1 % 128 = 64 := by decide +kernel
theorem ok2PQ_13_29 : (S2PQ 13 29).1 % 128 = 64 := by decide +kernel
theorem ok2PQ_13_37 : (S2PQ 13 37).1 % 128 = 64 := by decide +kernel

end TDLean.Millennium.BSD.MCx
