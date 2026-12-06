/-
  TDLean.Millennium.BSDp5E461a3 -- **BSD rank 1 for `E₄₆₁ : y² = x³ − 212521x`: the `sgnL` blocks 21–27**
  (of 42; table `tb461` in `BSDp5E461a0`, split for build time). Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5E461a2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option maxRecDepth 100000 in
theorem sgnL21_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 336) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL22_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 352) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL23_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 368) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL24_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 384) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL25_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 400) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL26_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 416) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnL27_461 : ∀ i, i < 16 → sgnL 461 (tbD tb461) 51 (i + 432) := by decide +kernel

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.sgnL27_461' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sgnL27_461
