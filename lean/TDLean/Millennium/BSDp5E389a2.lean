/-
  TDLean.Millennium.BSDp5E389a2 -- **BSD rank 1 for `E₃₈₉ : y² = x³ − 151321x`: the `sgnL` blocks 14–20**
  (of 34; table `tb389` in `BSDp5E389a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E389a1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL14_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 224) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL15_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 240) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL16_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL17_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 272) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL18_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 288) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL19_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 304) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL20_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 320) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL20_389' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL20_389
