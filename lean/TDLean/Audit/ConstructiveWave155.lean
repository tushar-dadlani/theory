/-
  TDLean.Audit.ConstructiveWave155 -- axiom guards for: Constructive ladder --
  the beta integral B_N(w) = N!/(w(w+1)...(w+N))

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBeta

/-- info: 'TDLean.Constructive.Cx.locuc_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.locuc_const

/-- info: 'TDLean.Constructive.Cx.aT_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aT_bd

/-- info: 'TDLean.Constructive.Cx.eL1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eL1

/-- info: 'TDLean.Constructive.Cx.aT_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aT_eqv

/-- info: 'TDLean.Constructive.Cx.aT_locuc0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aT_locuc0

/-- info: 'TDLean.Constructive.Cx.aT_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aT_locuc

/-- info: 'TDLean.Constructive.Cx.pwω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwω

/-- info: 'TDLean.Constructive.Cx.pw_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_bd

/-- info: 'TDLean.Constructive.Cx.pw_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_locuc

/-- info: 'TDLean.Constructive.Cx.eTp_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eTp_bd

/-- info: 'TDLean.Constructive.Cx.bI_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bI_locuc

/-- info: 'TDLean.Constructive.Cx.bI_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bI_rdecay

/-- info: 'TDLean.Constructive.Cx.bt_rec_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_rec_alg

/-- info: 'TDLean.Constructive.Cx.bt_ex_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_ex_alg

/-- info: 'TDLean.Constructive.Cx.re_nonneg_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_nonneg_of

/-- info: 'TDLean.Constructive.Cx.re_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_shift

/-- info: 'TDLean.Constructive.Cx.Bt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Bt

/-- info: 'TDLean.Constructive.Cx.eTp_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eTp_mul

/-- info: 'TDLean.Constructive.Cx.bI_rec_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bI_rec_pt

/-- info: 'TDLean.Constructive.Cx.re_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_one

/-- info: 'TDLean.Constructive.Cx.Bt_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Bt_rec

/-- info: 'TDLean.Constructive.Cx.Bt_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Bt_zero

/-- info: 'TDLean.Constructive.Cx.IP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IP

/-- info: 'TDLean.Constructive.Cx.ip_ps_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ip_ps_alg

/-- info: 'TDLean.Constructive.Cx.ip_id_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ip_id_alg

/-- info: 'TDLean.Constructive.Cx.IP_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IP_step

/-- info: 'TDLean.Constructive.Cx.shift1_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift1_eqv

/-- info: 'TDLean.Constructive.Cx.one_eqv_mq1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_eqv_mq1

/-- info: 'TDLean.Constructive.Cx.IP_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IP_shift

/-- info: 'TDLean.Constructive.Cx.Pc_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pc_rec

/-- info: 'TDLean.Constructive.Cx.Bt_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Bt_closed
