/-
  TDLean.Audit.MillenniumGRH4 -- axiom guards for **GRH for `L(E_3, s)` without the box restriction**
  (`Millennium/GRHp3EulerMellin`, `GRHp3EulerNZ`, `GRHp3EulerStrip`): the Mellin identity for `Λ(E_p, w)` on
  `Re w > 3/2` under the divisor bound, `L(E, s) ≠ 0` there from the Euler product, `Λ(E_p, w) ≠ 0` for
  `Re w > 3/2` and (functional equation) `Re w < 1/2` for every odd prime `p`, and for `E_3`: every zero with
  `|Im w| ≤ 7.3` has `Re w = 1`, no zero with `|Im w| ≤ 1`, any `Re w`.
-/
import TDLean.Millennium.GRHp3EulerStrip

/-- info: 'TDLean.Millennium.BSD.MCx.gexpK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gexpK

/-- info: 'TDLean.Millennium.BSD.MCx.thBc_tpbL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.thBc_tpbL

/-- info: 'TDLean.Millennium.BSD.MCx.coefL_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.coefL_of

/-- info: 'TDLean.Millennium.BSD.MCx.mellinL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.mellinL

/-- info: 'TDLean.Millennium.BSD.MCx.foldPL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.foldPL

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_eqL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_eqL

/-- info: 'TDLean.Millennium.BSD.MCx.Lsharp_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lsharp_ne

/-- info: 'TDLean.Millennium.BSD.MCx.hbdP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hbdP

/-- info: 'TDLean.Millennium.BSD.MCx.LL_cP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LL_cP

/-- info: 'TDLean.Millennium.BSD.MCx.LamWp_ne_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamWp_ne_right

/-- info: 'TDLean.Millennium.BSD.MCx.LamWp_ne_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamWp_ne_left

/-- info: 'TDLean.Millennium.BSD.MCx.LamE3_ne_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamE3_ne_right

/-- info: 'TDLean.Millennium.BSD.MCx.LamE3_ne_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamE3_ne_left

/-- info: 'TDLean.Millennium.BSD.MCx.E3_box_reduce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.E3_box_reduce

/-- info: 'TDLean.Millennium.BSD.MCx.E3_grh_strip_uptoG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.E3_grh_strip_uptoG

/-- info: 'TDLean.Millennium.BSD.MCx.E3_nozero_low_stripG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.E3_nozero_low_stripG

/-- info: 'TDLean.Millennium.BSD.MCx.LamWp_ne_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamWp_ne_gt

/-- info: 'TDLean.Millennium.BSD.MCx.LamWp_ne_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamWp_ne_lt
