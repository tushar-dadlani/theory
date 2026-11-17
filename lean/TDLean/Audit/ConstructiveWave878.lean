/-
  TDLean.Audit.ConstructiveWave878 -- axiom guards for: lower bounds for ξ on the Weil rectangles and the RH sign of the readings (windW_low, rh_read_pos); Move 7 stage 4

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilRHPos

/-! ### W878

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.clampW_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clampW_abs

/-- info: 'TDLean.Constructive.Cx.topW_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.topW_eqv

/-- info: 'TDLean.Constructive.Cx.leftW_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.leftW_eqv

/-- info: 'TDLean.Constructive.Cx.windW_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windW_low

/-- info: 'TDLean.Constructive.Cx.windW_eqk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windW_eqk

/-- info: 'TDLean.Constructive.Cx.fsum_q0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fsum_q0

/-- info: 'TDLean.Constructive.Cx.fsum_qs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fsum_qs

/-- info: 'TDLean.Constructive.Cx.fSum_re_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fSum_re_lb

/-- info: 'TDLean.Constructive.Cx.far_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_line

/-- info: 'TDLean.Constructive.Cx.near_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_line

/-- info: 'TDLean.Constructive.Cx.rh_read_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_read_pos

/-- info: 'TDLean.Constructive.Cx.im_c2pi_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_c2pi_eqv

/-- info: 'TDLean.Constructive.Cx.im_c2pi_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_c2pi_lb
