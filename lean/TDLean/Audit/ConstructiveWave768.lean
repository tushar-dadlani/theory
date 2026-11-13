/-
  TDLean.Audit.ConstructiveWave768 -- axiom guards for: entire functions as data (`Cx.Ent`) and the derivative tower: derivatives are unique across two
  domains (`Cx.deriv_unique2`); a total second derivative read off the Taylor series (`Cx.Ent.dd`, independent of
  centre and level: `Cx.Ent.dd_eq`); the derivative of an entire function is entire with explicit data
  (`Cx.Ent.next`); `HoloR` on every rectangle (`Cx.Ent.holo`); the second derivative of ξ (`Cx.Xidd`),
  `Cx.xidHolo`, the winding count of ξ′ (`Cx.xidCount`, an integer: `Cx.xid_count_int`); ξ′ is purely imaginary
  on the critical line (`Cx.Xid_line_re`), `|Ξ′(t)| ≤ ‖ξ′‖ ≤ 2|Ξ′(t)|` there. Infrastructure for counting zeros
  of ξ′; no zero of ξ′ is located or counted

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEntire
import TDLean.Constructive.CxXidLine

/-! ### W768

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.deriv_unique2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_unique2

/-- info: 'TDLean.Constructive.Cx.self64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.self64

/-- info: 'TDLean.Constructive.Cx.d8_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.d8_shift

/-- info: 'TDLean.Constructive.Cx.Ent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent

/-- info: 'TDLean.Constructive.Cx.Ent.ωu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.ωu

/-- info: 'TDLean.Constructive.Cx.Ent.uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.uc

/-- info: 'TDLean.Constructive.Cx.Ent.uc_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.uc_at

/-- info: 'TDLean.Constructive.Cx.Ent.bd_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.bd_at

/-- info: 'TDLean.Constructive.Cx.Ent.sdd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.sdd

/-- info: 'TDLean.Constructive.Cx.Ent.ω2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.ω2

/-- info: 'TDLean.Constructive.Cx.Ent.sdd_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.sdd_der

/-- info: 'TDLean.Constructive.Cx.Ent.sdd_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.sdd_bd

/-- info: 'TDLean.Constructive.Cx.Ent.dd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.dd

/-- info: 'TDLean.Constructive.Cx.Ent.dd_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.dd_eq

/-- info: 'TDLean.Constructive.Cx.Ent.dd_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.dd_respects

/-- info: 'TDLean.Constructive.Cx.Ent.next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.next

/-- info: 'TDLean.Constructive.Cx.Ent.holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.holo

/-- info: 'TDLean.Constructive.Cx.xiEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiEnt

/-- info: 'TDLean.Constructive.Cx.Xidd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xidd

/-- info: 'TDLean.Constructive.Cx.xidEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xidEnt

/-- info: 'TDLean.Constructive.Cx.Xidd_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xidd_respects

/-- info: 'TDLean.Constructive.Cx.xidHolo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xidHolo

/-- info: 'TDLean.Constructive.Cx.xidCount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xidCount

/-- info: 'TDLean.Constructive.Cx.xid_count_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_count_int

/-- info: 'TDLean.Constructive.Cx.im_mul_dir' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_mul_dir

/-- info: 'TDLean.Constructive.Cx.norm_dir_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_dir_step

/-- info: 'TDLean.Constructive.Cx.norm_dir_step_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_dir_step_le

/-- info: 'TDLean.Constructive.Cx.re_zero_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_zero_step

/-- info: 'TDLean.Constructive.Cx.xlM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xlM

/-- info: 'TDLean.Constructive.Cx.Xid_line_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xid_line_re

/-- info: 'TDLean.Constructive.Cx.RXd_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXd_abs

/-- info: 'TDLean.Constructive.Cx.RXd_le_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXd_le_norm

/-- info: 'TDLean.Constructive.Cx.norm_le_RXd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_le_RXd

/-- info: 'TDLean.Constructive.Cx.Xid_line_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xid_line_zero
