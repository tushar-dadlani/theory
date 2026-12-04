/-
  TDLean.Millennium.BSDp5E349a3 -- **BSD rank 1 for `E₃₄₉ : y² = x³ − 121801x`: the `sgnL` blocks 24–31**
  (of 36; table `tb349` in `BSDp5E349a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E349a2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL24_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 384) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL25_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 400) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL26_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 416) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL27_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 432) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL28_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 448) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL29_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 464) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL30_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 480) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL31_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 496) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL31_349' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL31_349
