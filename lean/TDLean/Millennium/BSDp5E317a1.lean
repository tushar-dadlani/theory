/-
  TDLean.Millennium.BSDp5E317a1 -- **BSD rank 1 for `E₃₁₇ : y² = x³ − 100489x`: the `sgnL` blocks 12–19**
  (of 28; table `tb317` in `BSDp5E317a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E317a0

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL12_317 : ∀ i, i < 16 → sgnL 317 (tbD tb317) 41 (i + 192) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL13_317 : ∀ i, i < 16 → sgnL 317 (tbD tb317) 41 (i + 208) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL14_317 : ∀ i, i < 16 → sgnL 317 (tbD tb317) 41 (i + 224) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL15_317 : ∀ i, i < 16 → sgnL 317 (tbD tb317) 41 (i + 240) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL16_317 : ∀ i, i < 16 → sgnL 317 (tbD tb317) 41 (i + 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL17_317 : ∀ i, i < 16 → sgnL 317 (tbD tb317) 41 (i + 272) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL18_317 : ∀ i, i < 16 → sgnL 317 (tbD tb317) 41 (i + 288) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL19_317 : ∀ i, i < 16 → sgnL 317 (tbD tb317) 41 (i + 304) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL19_317' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL19_317
