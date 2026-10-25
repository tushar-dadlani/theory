/-
  TDLean.Audit.ConstructiveWave426 -- axiom guards for: W426: RH => Lindeloef.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHLindelof

/-! ### W426: RH => Lindeloef

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Hz_zetaC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hz_zetaC

/-- info: 'TDLean.Constructive.Cx.Hz_cross' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hz_cross

/-- info: 'TDLean.Constructive.Cx.q_lo9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_lo9

/-- info: 'TDLean.Constructive.Cx.exp_eps_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_eps_succ

/-- info: 'TDLean.Constructive.Cx.q_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_up

/-- info: 'TDLean.Constructive.Cx.q_lo_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_lo_shift

/-- info: 'TDLean.Constructive.Cx.q_hi_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_hi_shift

/-- info: 'TDLean.Constructive.Cx.q_y1lo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_y1lo

/-- info: 'TDLean.Constructive.Cx.q_y1hi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_y1hi

/-- info: 'TDLean.Constructive.Cx.sub_add_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sub_add_back

/-- info: 'TDLean.Constructive.Cx.lind_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lind_upper

/-- info: 'TDLean.Constructive.Cx.lind_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lind_lower

/-- info: 'TDLean.Constructive.Cx.lind_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lind_small

/-- info: 'TDLean.Constructive.Cx.rh_lindelof' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_lindelof

