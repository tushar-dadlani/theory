/-
  TDLean.Millennium.BSDp5E421a2 -- **BSD rank 1 for `E₄₂₁ : y² = x³ − 177241x`: the `sgnL` blocks 14–20**
  (of 41; table `tb421` in `BSDp5E421a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E421a1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL14_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 224) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL15_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 240) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL16_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL17_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 272) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL18_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 288) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL19_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 304) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL20_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 320) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL20_421' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL20_421
