/-
  TDLean.Audit.ConstructiveWave566 -- axiom guards for: W566: RH up to height 29.25 -- 2000-piece grid, split theta-tail bound, fourth theta centre, third zero.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRH29
import TDLean.Constructive.CxThEAll
import TDLean.Constructive.CxThPAll
import TDLean.Constructive.CxThetaEval
import TDLean.Constructive.CxThetaMom
import TDLean.Constructive.CxThetaPiece
import TDLean.Constructive.CxThetaTrunc
import TDLean.Constructive.CxXi25Zero
import TDLean.Constructive.CxXiBox3
import TDLean.Constructive.CxXiCert3
import TDLean.Constructive.CxXiLine3

/-! ### W566: RH up to height 29.25 -- 2000-piece grid, split theta-tail bound, fourth theta centre, third zero

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tail_exp_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_exp_q

/-- info: 'TDLean.Constructive.Cx.Iw_truncQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Iw_truncQ

/-- info: 'TDLean.Constructive.Cx.thOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thOK

/-- info: 'TDLean.Constructive.Cx.trig_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.trig_bounds

/-- info: 'TDLean.Constructive.Cx.piece_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_w

/-- info: 'TDLean.Constructive.Cx.runE_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runE_int

/-- info: 'TDLean.Constructive.Cx.mom_cert3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_cert3

/-- info: 'TDLean.Constructive.Cx.datP3_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datP3_ok

/-- info: 'TDLean.Constructive.Cx.datP3_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datP3_len

/-- info: 'TDLean.Constructive.Cx.datE_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datE_ok

/-- info: 'TDLean.Constructive.Cx.datE_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datE_sum

/-- info: 'TDLean.Constructive.Cx.cover3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cover3

/-- info: 'TDLean.Constructive.Cx.tabC3_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tabC3_ok

/-- info: 'TDLean.Constructive.Cx.EbC3_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EbC3_ok

/-- info: 'TDLean.Constructive.Cx.xi_box29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_box29

/-- info: 'TDLean.Constructive.Cx.zero_in_hole29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_in_hole29

/-- info: 'TDLean.Constructive.Cx.H3c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.H3c

/-- info: 'TDLean.Constructive.Cx.hole3_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hole3_inj

/-- info: 'TDLean.Constructive.Cx.hole3_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hole3_line

/-- info: 'TDLean.Constructive.Cx.hole3_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hole3_unique

/-- info: 'TDLean.Constructive.Cx.zeta25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta25

/-- info: 'TDLean.Constructive.Cx.zeta_zero_25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_25

/-- info: 'TDLean.Constructive.Cx.rho25_hole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho25_hole

/-- info: 'TDLean.Constructive.Cx.rho25_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho25_loc

/-- info: 'TDLean.Constructive.Cx.rho25_simple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho25_simple

/-- info: 'TDLean.Constructive.Cx.rh_upto_29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_upto_29

