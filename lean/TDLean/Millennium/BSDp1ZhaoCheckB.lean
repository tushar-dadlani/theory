import TDLean.Millennium.BSDp1ZhaoCheck

/-!
# `Zhao p ⟺ p ≠ x² + 32y²` check, block `[10000, 20000)` (kernel computation)

`zRange lo 2500 = true` for `lo = 10000, 12500, 15000, 17500` by `decide +kernel`
(one declaration per block, to bound the kernel's memory; tier `[propext]`). Assembled in `BSDp1ZhaoIff`.
-/

namespace TDLean.Millennium.BSD.ZC

set_option maxRecDepth 100000 in
theorem zRange_10000 : zRange 10000 2500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem zRange_12500 : zRange 12500 2500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem zRange_15000 : zRange 15000 2500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem zRange_17500 : zRange 17500 2500 = true := by decide +kernel

end TDLean.Millennium.BSD.ZC

/-- info: 'TDLean.Millennium.BSD.ZC.zRange_10000' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zRange_10000

/-- info: 'TDLean.Millennium.BSD.ZC.zRange_12500' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zRange_12500

/-- info: 'TDLean.Millennium.BSD.ZC.zRange_15000' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zRange_15000

/-- info: 'TDLean.Millennium.BSD.ZC.zRange_17500' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ZC.zRange_17500
