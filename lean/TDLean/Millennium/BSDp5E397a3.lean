/-
  TDLean.Millennium.BSDp5E397a3 -- **BSD rank 1 for `E₃₉₇ : y² = x³ − 157609x`: the `sgnL` blocks 21–27**
  (of 41; table `tb397` in `BSDp5E397a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E397a2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL21_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 336) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL22_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 352) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL23_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 368) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL24_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 384) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL25_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 400) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL26_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 416) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL27_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 432) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL27_397' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL27_397
