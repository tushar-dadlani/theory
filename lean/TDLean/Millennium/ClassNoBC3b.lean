import TDLean.Millennium.ClassNoBC2

/-!
# Barrucand–Cohn check, block `[9000, 12000)` (kernel computation)

`rangeOk (1000 j) 1000 = true` for `j = 9, …, 11` by `decide +kernel`: every `p`
in the range is `≢ 1 (mod 8)`, has a small divisor, or satisfies `4 ∣ h(−4p)` and
(`p = x² + 32y²` found, or `h(−4p) ≡ 4 (mod 8)`). Assembled in `ClassNoBC4`.
-/

namespace TDLean.Millennium.ClassNo

set_option maxRecDepth 100000 in
theorem rangeOk_blk9 : rangeOk 9000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk10 : rangeOk 10000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk11 : rangeOk 11000 1000 = true := by decide +kernel

end TDLean.Millennium.ClassNo

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk9' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk9

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk10' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk10

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk11' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk11
