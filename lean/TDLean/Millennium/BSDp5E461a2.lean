/-
  TDLean.Millennium.BSDp5E461a2 -- **BSD rank 1 for `E₄₆₁ : y² = x³ − 212521x`: the `sgnL` blocks 14–20**
  (of 42; table `tb461` in `BSDp5E461a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E461a1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL14_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 224) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL15_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 240) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL16_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 256) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL17_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 272) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL18_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 288) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL19_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 304) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL20_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 320) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL20_461' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL20_461
