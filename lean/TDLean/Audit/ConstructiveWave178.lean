/-
  TDLean.Audit.ConstructiveWave178 -- axiom guards for: Constructive ladder --
  root separation from a boundary lower bound and the winding number of a polynomial

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRootSep

/-- info: 'TDLean.Constructive.Cx.abs_le_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_le_sq

/-- info: 'TDLean.Constructive.Cx.in_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.in_abs

/-- info: 'TDLean.Constructive.Cx.parts_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.parts_le

/-- info: 'TDLean.Constructive.Cx.le_bound_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_bound_succ

/-- info: 'TDLean.Constructive.Cx.root_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_box

/-- info: 'TDLean.Constructive.Cx.norm_le_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_le_parts

/-- info: 'TDLean.Constructive.Cx.Q.add_assoc'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Q.add_assoc'

/-- info: 'TDLean.Constructive.Cx.q_478' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_478

/-- info: 'TDLean.Constructive.Cx.far_of_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_of_norm

/-- info: 'TDLean.Constructive.Cx.invSucc_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invSucc_mul

/-- info: 'TDLean.Constructive.Cx.root_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_sep

/-- info: 'TDLean.Constructive.Cx.lb_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_box

/-- info: 'TDLean.Constructive.Cx.lb_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_far

/-- info: 'TDLean.Constructive.Cx.poly_wind_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_wind_lb
