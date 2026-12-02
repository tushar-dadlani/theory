import TDLean.Millennium.ClassNoBC2

/-!
# Barrucand–Cohn check, block `[17000, 19000)` (kernel computation)

`rangeOk (1000 j) 1000 = true` for `j = 17, …, 18` by `decide +kernel`: every `p`
in the range is `≢ 1 (mod 8)`, has a small divisor, or satisfies `4 ∣ h(−4p)` and
(`p = x² + 32y²` found, or `h(−4p) ≡ 4 (mod 8)`). Assembled in `ClassNoBC4`.
-/

namespace TDLean.Millennium.ClassNo

set_option maxRecDepth 100000 in
theorem rangeOk_blk17 : rangeOk 17000 1000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rangeOk_blk18 : rangeOk 18000 1000 = true := by decide +kernel

end TDLean.Millennium.ClassNo

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk17' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk17

/-- info: 'TDLean.Millennium.ClassNo.rangeOk_blk18' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.ClassNo.rangeOk_blk18
