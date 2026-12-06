/-
  TDLean.Millennium.BSDp5E421a3 -- **BSD rank 1 for `E₄₂₁ : y² = x³ − 177241x`: the `sgnL` blocks 21–27**
  (of 41; table `tb421` in `BSDp5E421a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E421a2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL21_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 336) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL22_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 352) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL23_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 368) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL24_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 384) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL25_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 400) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL26_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 416) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL27_421 : ∀ i, i < 16 → sgnL 421 (tbD tb421) 50 (i + 432) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL27_421' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL27_421
