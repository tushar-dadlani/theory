/-
  TDLean.Audit.ConstructiveWave565 -- axiom guards for: W565: RH up to height 22.5 -- quartic error certificate, third theta centre, second zero.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPiCert
import TDLean.Constructive.CxRH22
import TDLean.Constructive.CxThEAll
import TDLean.Constructive.CxThPAll
import TDLean.Constructive.CxThetaPiece
import TDLean.Constructive.CxXi22Zero
import TDLean.Constructive.CxXiBox2
import TDLean.Constructive.CxXiCert1
import TDLean.Constructive.CxXiCert2
import TDLean.Constructive.CxXiLine2

/-! ### W565: RH up to height 22.5 -- quartic error certificate, third theta centre, second zero

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.piece_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_w

/-- info: 'TDLean.Constructive.Cx.runE_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runE_int

/-- info: 'TDLean.Constructive.Cx.errOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.errOK

/-- info: 'TDLean.Constructive.Cx.pKw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pKw

/-- info: 'TDLean.Constructive.Cx.datP2_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datP2_ok

/-- info: 'TDLean.Constructive.Cx.datP2_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datP2_len

/-- info: 'TDLean.Constructive.Cx.datE_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datE_ok

/-- info: 'TDLean.Constructive.Cx.datE_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datE_sum

/-- info: 'TDLean.Constructive.Cx.pi_ge_cert2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_ge_cert2

/-- info: 'TDLean.Constructive.Cx.pi_le_cert2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_le_cert2

/-- info: 'TDLean.Constructive.Cx.cover1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cover1

/-- info: 'TDLean.Constructive.Cx.EbC1_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EbC1_ok

/-- info: 'TDLean.Constructive.Cx.cover2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cover2

/-- info: 'TDLean.Constructive.Cx.tabC2_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tabC2_ok

/-- info: 'TDLean.Constructive.Cx.EbC2_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EbC2_ok

/-- info: 'TDLean.Constructive.Cx.xi_box22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_box22

/-- info: 'TDLean.Constructive.Cx.zero_in_hole22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_in_hole22

/-- info: 'TDLean.Constructive.Cx.H2c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.H2c

/-- info: 'TDLean.Constructive.Cx.hole2_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hole2_inj

/-- info: 'TDLean.Constructive.Cx.hole2_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hole2_line

/-- info: 'TDLean.Constructive.Cx.hole2_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hole2_unique

/-- info: 'TDLean.Constructive.Cx.re_xi_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_xi_le

/-- info: 'TDLean.Constructive.Cx.re_xi_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_xi_ge

/-- info: 'TDLean.Constructive.Cx.zeta22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta22

/-- info: 'TDLean.Constructive.Cx.zeta_zero_22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_22

/-- info: 'TDLean.Constructive.Cx.rho22_hole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho22_hole

/-- info: 'TDLean.Constructive.Cx.rho22_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho22_loc

/-- info: 'TDLean.Constructive.Cx.rho22_simple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho22_simple

/-- info: 'TDLean.Constructive.Cx.rh_upto_22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_upto_22

