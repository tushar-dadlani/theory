/-
  TDLean.Millennium.BSDp5E397a4 -- **BSD rank 1 for `E₃₉₇ : y² = x³ − 157609x`: the `sgnL` blocks 28–34**
  (of 41; table `tb397` in `BSDp5E397a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E397a3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL28_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 448) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL29_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 464) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL30_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 480) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL31_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 496) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL32_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 512) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL33_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 528) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL34_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 544) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL34_397' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL34_397
