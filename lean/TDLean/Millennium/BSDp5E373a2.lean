/-
  TDLean.Millennium.BSDp5E373a2 -- **BSD rank 1 for `E₃₇₃ : y² = x³ − 139129x`: the `sgnL` blocks 16–22**
  (of 30; table `tb373` in `BSDp5E373a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E373a1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL16_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL17_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 272) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL18_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 288) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL19_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 304) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL20_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 320) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL21_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 336) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL22_373 : ∀ i, i < 16 → sgnL 373 (tbD tb373) 43 (i + 352) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL22_373' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL22_373
