/-
  TDLean.Millennium.BSDp5E421a4 -- **BSD rank 1 for `E₄₂₁ : y² = x³ − 177241x`: the `sgnL` blocks 28–34**
  (of 41; table `tb421` in `BSDp5E421a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E421a3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL28_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 448) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL29_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 464) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL30_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 480) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL31_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 496) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL32_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 512) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL33_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 528) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL34_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 544) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL34_421' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL34_421
