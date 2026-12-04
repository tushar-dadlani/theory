/-
  TDLean.Millennium.BSDp5E373a1 -- **BSD rank 1 for `E₃₇₃ : y² = x³ − 139129x`: the `sgnL` blocks 8–15**
  (of 30; table `tb373` in `BSDp5E373a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E373a0

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL8_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 128) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL9_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 144) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL10_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 160) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL11_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 176) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL12_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 192) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL13_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 208) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL14_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 224) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL15_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 240) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL15_373' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL15_373
