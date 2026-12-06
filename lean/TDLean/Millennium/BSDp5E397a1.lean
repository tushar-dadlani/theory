/-
  TDLean.Millennium.BSDp5E397a1 -- **BSD rank 1 for `E₃₉₇ : y² = x³ − 157609x`: the `sgnL` blocks 7–13**
  (of 41; table `tb397` in `BSDp5E397a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E397a0

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL7_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 112) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL8_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 128) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL9_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 144) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL10_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 160) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL11_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 176) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL12_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 192) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL13_397 : ∀ i, i < 16 → sgnL 397 (tbD tb397) 50 (i + 208) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL13_397' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL13_397
