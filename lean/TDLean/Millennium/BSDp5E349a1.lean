/-
  TDLean.Millennium.BSDp5E349a1 -- **BSD rank 1 for `E₃₄₉ : y² = x³ − 121801x`: the `sgnL` blocks 8–15**
  (of 36; table `tb349` in `BSDp5E349a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E349a0

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL8_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 128) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL9_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 144) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL10_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 160) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL11_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 176) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL12_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 192) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL13_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 208) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL14_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 224) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL15_349 : ∀ i, i < 16 → sgnL 349 (tbD tb349) 48 (i + 240) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL15_349' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL15_349
