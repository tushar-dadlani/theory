/-
  TDLean.Millennium.BSDp5E461a1 -- **BSD rank 1 for `E₄₆₁ : y² = x³ − 212521x`: the `sgnL` blocks 7–13**
  (of 42; table `tb461` in `BSDp5E461a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E461a0

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL7_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 112) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL8_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 128) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL9_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 144) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL10_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 160) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL11_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 176) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL12_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 192) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL13_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 208) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL13_461' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL13_461
