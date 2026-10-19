/-
  TDLean.Audit.ConstructiveWave148 -- axiom guards for: Constructive ladder --
  the completed zeta function on the strip.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxStripId

/-- info: 'TDLean.Constructive.Cx.abs_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_up

/-- info: 'TDLean.Constructive.Cx.le_sub_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_sub_of

/-- info: 'TDLean.Constructive.Cx.abs_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_down

/-- info: 'TDLean.Constructive.Cx.ofQ_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofQ_sub

/-- info: 'TDLean.Constructive.Cx.ofQ_add'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofQ_add'

/-- info: 'TDLean.Constructive.Cx.box_FD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_FD

/-- info: 'TDLean.Constructive.Cx.Hd_param' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hd_param

/-- info: 'TDLean.Constructive.Cx.FD_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FD_mono

/-- info: 'TDLean.Constructive.Cx.rr_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rr_nonneg

/-- info: 'TDLean.Constructive.Cx.rr_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rr_ge

/-- info: 'TDLean.Constructive.Cx.rr_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rr_zero

/-- info: 'TDLean.Constructive.Cx.rr_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rr_le

/-- info: 'TDLean.Constructive.Cx.rr_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rr_step

/-- info: 'TDLean.Constructive.Cx.q_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_mul

/-- info: 'TDLean.Constructive.Cx.q_L64' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_L64

/-- info: 'TDLean.Constructive.Cx.q_L16' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_L16

/-- info: 'TDLean.Constructive.Cx.cJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cJ

/-- info: 'TDLean.Constructive.Cx.cK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cK

/-- info: 'TDLean.Constructive.Cx.cS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cS

/-- info: 'TDLean.Constructive.Cx.cM' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cM

/-- info: 'TDLean.Constructive.Cx.c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c0

/-- info: 'TDLean.Constructive.Cx.sgn_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgn_abs

/-- info: 'TDLean.Constructive.Cx.sgn_mul_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgn_mul_abs

/-- info: 'TDLean.Constructive.Cx.rr_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rr_le1

/-- info: 'TDLean.Constructive.Cx.rr_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rr_end

/-- info: 'TDLean.Constructive.Cx.rr_one0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rr_one0

/-- info: 'TDLean.Constructive.Cx.one_minus_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_minus_le

/-- info: 'TDLean.Constructive.Cx.path_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.path_good

/-- info: 'TDLean.Constructive.Cx.absdiff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.absdiff

/-- info: 'TDLean.Constructive.Cx.rr_step_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rr_step_R

/-- info: 'TDLean.Constructive.Cx.path_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.path_step

/-- info: 'TDLean.Constructive.Cx.two_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_inv

/-- info: 'TDLean.Constructive.Cx.lo_of_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lo_of_abs

/-- info: 'TDLean.Constructive.Cx.approx_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.approx_facts

/-- info: 'TDLean.Constructive.Cx.hi_of_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hi_of_abs

/-- info: 'TDLean.Constructive.Cx.start_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.start_one

/-- info: 'TDLean.Constructive.Cx.start_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.start_zero

/-- info: 'TDLean.Constructive.Cx.end_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.end_close

/-- info: 'TDLean.Constructive.Cx.cδ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cδ

/-- info: 'TDLean.Constructive.Cx.cδq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cδq

/-- info: 'TDLean.Constructive.Cx.cId' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cId

/-- info: 'TDLean.Constructive.Cx.strip_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.strip_identity

/-- info: 'TDLean.Constructive.Cx.eqv_of_sub_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eqv_of_sub_zero

/-- info: 'TDLean.Constructive.Cx.zeta_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_strip
