/-
  TDLean.Audit.ConstructiveWave269 -- axiom guards for: Constructive ladder --
  Xi is locally non-vanishing; exact zeros of zeta on the critical line from a sign change of Z

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiLocNZ

/-- info: 'TDLean.Constructive.Cx.wline_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wline_step

/-- info: 'TDLean.Constructive.Cx.w0_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w0_ball

/-- info: 'TDLean.Constructive.Cx.zc10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc10

/-- info: 'TDLean.Constructive.Cx.xiPt0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiPt0

/-- info: 'TDLean.Constructive.Cx.xiLev0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiLev0

/-- info: 'TDLean.Constructive.Cx.xi_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_final

/-- info: 'TDLean.Constructive.Cx.pos_den_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pos_den_le

/-- info: 'TDLean.Constructive.Cx.quarter_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quarter_split

/-- info: 'TDLean.Constructive.Cx.tc_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tc_bounds

/-- info: 'TDLean.Constructive.Cx.half_le_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_le_of

/-- info: 'TDLean.Constructive.Cx.hi_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hi_split

/-- info: 'TDLean.Constructive.Cx.xiLocNZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiLocNZ

/-- info: 'TDLean.Constructive.Cx.xiLocNZ'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiLocNZ'

/-- info: 'TDLean.Constructive.Cx.zeta_line_zero_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_line_zero_uc

/-- info: 'TDLean.Constructive.Cx.zeta_line_zero_uc'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_line_zero_uc'
