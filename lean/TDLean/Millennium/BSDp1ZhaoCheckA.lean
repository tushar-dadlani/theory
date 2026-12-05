import TDLean.Millennium.BSDp1ZhaoCheck

/-!
# `Zhao p ⟺ p ≠ x² + 32y²` check, block `[0, 10000)` (kernel computation)

`zRange lo 2500 = true` for `lo = 0, 2500, 5000, 7500` by `decide +kernel`
(one declaration per block, to bound the kernel's memory; tier `[propext]`). Assembled in `BSDp1ZhaoIff`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem zRange_0 : zRange 0 2500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem zRange_2500 : zRange 2500 2500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem zRange_5000 : zRange 5000 2500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem zRange_7500 : zRange 7500 2500 = true := by decide +kernel

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.zRange_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zRange_0

/-- info: 'TDLean.Millennium.BSD.ZC.zRange_2500' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zRange_2500

/-- info: 'TDLean.Millennium.BSD.ZC.zRange_5000' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zRange_5000

/-- info: 'TDLean.Millennium.BSD.ZC.zRange_7500' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zRange_7500
