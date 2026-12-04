/-
  TDLean.Millennium.BSDp5E389a1 -- **BSD rank 1 for `E₃₈₉ : y² = x³ − 151321x`: the `sgnL` blocks 7–13**
  (of 34; table `tb389` in `BSDp5E389a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E389a0

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL7_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 112) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL8_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 128) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL9_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 144) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL10_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 160) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL11_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 176) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL12_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 192) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL13_389 : ∀ i, i < 16 → sgnL 389 (tbD tb389) 46 (i + 208) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL13_389' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL13_389
