/-
  TDLean.Millennium.BSDp5E421a1 -- **BSD rank 1 for `E₄₂₁ : y² = x³ − 177241x`: the `sgnL` blocks 7–13**
  (of 41; table `tb421` in `BSDp5E421a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E421a0

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL7_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 112) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL8_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 128) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL9_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 144) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL10_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 160) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL11_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 176) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL12_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 192) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL13_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 208) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL13_421' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL13_421
