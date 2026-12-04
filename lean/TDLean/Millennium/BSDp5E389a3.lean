/-
  TDLean.Millennium.BSDp5E389a3 -- **BSD rank 1 for `E₃₈₉ : y² = x³ − 151321x`: the `sgnL` blocks 21–27**
  (of 34; table `tb389` in `BSDp5E389a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E389a2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL21_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 336) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL22_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 352) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL23_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 368) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL24_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 384) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL25_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 400) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL26_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 416) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL27_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 432) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL27_389' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL27_389
