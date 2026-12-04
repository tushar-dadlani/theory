/-
  TDLean.Millennium.BSDp5E397a2 -- **BSD rank 1 for `E₃₉₇ : y² = x³ − 157609x`: the `sgnL` blocks 14–20**
  (of 41; table `tb397` in `BSDp5E397a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E397a1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL14_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 224) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL15_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 240) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL16_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL17_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 272) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL18_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 288) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL19_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 304) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL20_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 320) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL20_397' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL20_397
