/-
  TDLean.Millennium.BSDp5E349a2 -- **BSD rank 1 for `E₃₄₉ : y² = x³ − 121801x`: the `sgnL` blocks 16–23**
  (of 36; table `tb349` in `BSDp5E349a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E349a1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL16_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL17_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 272) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL18_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 288) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL19_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 304) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL20_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 320) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL21_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 336) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL22_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 352) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL23_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 368) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL23_349' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL23_349
