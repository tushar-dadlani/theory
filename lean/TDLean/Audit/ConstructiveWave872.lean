/-
  TDLean.Audit.ConstructiveWave872 -- axiom guards for: bit-length budgets and the growth of the Landau-line bound (qLL_quad); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilBudget

/-! ### W872

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.blen_addW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blen_addW

/-- info: 'TDLean.Constructive.Cx.blen_mulW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blen_mulW

/-- info: 'TDLean.Constructive.Cx.blen_powW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blen_powW

/-- info: 'TDLean.Constructive.Cx.LBw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LBw

/-- info: 'TDLean.Constructive.Cx.QBw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QBw

/-- info: 'TDLean.Constructive.Cx.s2_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.s2_pos

/-- info: 'TDLean.Constructive.Cx.LBw.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LBw.mono

/-- info: 'TDLean.Constructive.Cx.LBw.const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LBw.const

/-- info: 'TDLean.Constructive.Cx.LBw.add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LBw.add

/-- info: 'TDLean.Constructive.Cx.LBw.cmul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LBw.cmul

/-- info: 'TDLean.Constructive.Cx.LBw.blenP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LBw.blenP

/-- info: 'TDLean.Constructive.Cx.LBw.lin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LBw.lin

/-- info: 'TDLean.Constructive.Cx.QBw.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QBw.mono

/-- info: 'TDLean.Constructive.Cx.QBw.ofL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QBw.ofL

/-- info: 'TDLean.Constructive.Cx.QBw.add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QBw.add

/-- info: 'TDLean.Constructive.Cx.QBw.cmul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QBw.cmul

/-- info: 'TDLean.Constructive.Cx.QBw.mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QBw.mul

/-- info: 'TDLean.Constructive.Cx.QBw.const' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QBw.const

/-- info: 'TDLean.Constructive.Cx.lb_bpB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_bpB

/-- info: 'TDLean.Constructive.Cx.fF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fF

/-- info: 'TDLean.Constructive.Cx.lb_F' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_F

/-- info: 'TDLean.Constructive.Cx.lb_L1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_L1

/-- info: 'TDLean.Constructive.Cx.lb_F1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_F1

/-- info: 'TDLean.Constructive.Cx.qb_A0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qb_A0

/-- info: 'TDLean.Constructive.Cx.lb_EL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_EL

/-- info: 'TDLean.Constructive.Cx.qb_C' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qb_C

/-- info: 'TDLean.Constructive.Cx.bqm_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bqm_eq

/-- info: 'TDLean.Constructive.Cx.qb_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qb_m

/-- info: 'TDLean.Constructive.Cx.qb_L0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qb_L0

/-- info: 'TDLean.Constructive.Cx.bqr_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bqr_eq

/-- info: 'TDLean.Constructive.Cx.qb_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qb_r

/-- info: 'TDLean.Constructive.Cx.qb_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qb_D

/-- info: 'TDLean.Constructive.Cx.qb_qLL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qb_qLL

/-- info: 'TDLean.Constructive.Cx.fF_FL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fF_FL

/-- info: 'TDLean.Constructive.Cx.qLL_quad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qLL_quad
