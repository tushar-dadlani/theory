import TDLean.Millennium.ClassNoBC2

/-!
# Barrucand–Cohn check, block `[12000, 15000)` (kernel computation)

`rangeOk (1000 j) 1000 = true` for `j = 12, …, 14` by `decide +kernel`: every `p`
in the range is `≢ 1 (mod 8)`, has a small divisor, or satisfies `4 ∣ h(−4p)` and
(`p = x² + 32y²` found, or `h(−4p) ≡ 4 (mod 8)`). Assembled in `ClassNoBC4`.
-/

namespace TDLean.Millennium.ClassNo

set_option maxRecDepth 100000 in
theorem rangeOk_blk12 : rangeOk 12000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk13 : rangeOk 13000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk14 : rangeOk 14000 1000 = true := by decide +kernel

end TDLean.Millennium.ClassNo

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk12' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk12

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk13' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk13

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk14' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk14
