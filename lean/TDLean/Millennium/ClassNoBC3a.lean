import TDLean.Millennium.ClassNoBC2

/-!
# Barrucand–Cohn check, block `[0, 9000)` (kernel computation)

`rangeOk (1000 j) 1000 = true` for `j = 0, …, 8` by `decide +kernel`: every `p`
in the range is `≢ 1 (mod 8)`, has a small divisor, or satisfies `4 ∣ h(−4p)` and
(`p = x² + 32y²` found, or `h(−4p) ≡ 4 (mod 8)`). Assembled in `ClassNoBC4`.
-/

namespace TDLean.Millennium.ClassNo

set_option maxRecDepth 100000 in
theorem rangeOk_blk0 : rangeOk 0 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk1 : rangeOk 1000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk2 : rangeOk 2000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk3 : rangeOk 3000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk4 : rangeOk 4000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk5 : rangeOk 5000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk6 : rangeOk 6000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk7 : rangeOk 7000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk8 : rangeOk 8000 1000 = true := by decide +kernel

end TDLean.Millennium.ClassNo

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk0

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk1

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk2

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk3

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk4

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk5

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk6' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk6

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk7

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk8' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk8
