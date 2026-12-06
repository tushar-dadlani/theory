/-
  TDLean.Millennium.BSDp5E461a4 -- **BSD rank 1 for `E₄₆₁ : y² = x³ − 212521x`: the `sgnL` blocks 28–34**
  (of 42; table `tb461` in `BSDp5E461a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E461a3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL28_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 448) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL29_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 464) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL30_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 480) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL31_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 496) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL32_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 512) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL33_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 528) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL34_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 544) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL34_461' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL34_461
