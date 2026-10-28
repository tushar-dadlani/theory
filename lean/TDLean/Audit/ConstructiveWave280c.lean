/-
  TDLean.Audit.ConstructiveWave280c -- axiom guards for: Constructive ladder --
  W280 part 3: certified midpoint data as complex balls, runs of pieces, the 2000-piece certificate
  for the centres 1/4 + 15i/8 and 1/4 + 45i/8, and the certified moments

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaCoef
import TDLean.Constructive.CxThetaMom

/-- info: 'TDLean.Constructive.Cx.cq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cq

/-- info: 'TDLean.Constructive.Cx.InB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.InB

/-- info: 'TDLean.Constructive.Cx.norm_cq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_cq

/-- info: 'TDLean.Constructive.Cx.abs_mid_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_mid_le

/-- info: 'TDLean.Constructive.Cx.ball_of_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_of_box

/-- info: 'TDLean.Constructive.Cx.ball_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_real

/-- info: 'TDLean.Constructive.Cx.ball_cq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_cq

/-- info: 'TDLean.Constructive.Cx.ball_add_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_add_alg

/-- info: 'TDLean.Constructive.Cx.ball_neg_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_neg_alg

/-- info: 'TDLean.Constructive.Cx.ball_mul_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_mul_alg

/-- info: 'TDLean.Constructive.Cx.ball_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_add

/-- info: 'TDLean.Constructive.Cx.ball_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_neg

/-- info: 'TDLean.Constructive.Cx.ball_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_mul

/-- info: 'TDLean.Constructive.Cx.Bl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Bl

/-- info: 'TDLean.Constructive.Cx.bAdd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bAdd

/-- info: 'TDLean.Constructive.Cx.bNeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bNeg

/-- info: 'TDLean.Constructive.Cx.bMul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bMul

/-- info: 'TDLean.Constructive.Cx.InBl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.InBl

/-- info: 'TDLean.Constructive.Cx.bPhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bPhi

/-- info: 'TDLean.Constructive.Cx.bY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bY

/-- info: 'TDLean.Constructive.Cx.bA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bA

/-- info: 'TDLean.Constructive.Cx.bG0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bG0

/-- info: 'TDLean.Constructive.Cx.bG1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bG1

/-- info: 'TDLean.Constructive.Cx.bG2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bG2

/-- info: 'TDLean.Constructive.Cx.tPhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tPhi

/-- info: 'TDLean.Constructive.Cx.tY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tY

/-- info: 'TDLean.Constructive.Cx.tA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tA

/-- info: 'TDLean.Constructive.Cx.G0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G0

/-- info: 'TDLean.Constructive.Cx.G1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G1

/-- info: 'TDLean.Constructive.Cx.G2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G2

/-- info: 'TDLean.Constructive.Cx.ball_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_phi

/-- info: 'TDLean.Constructive.Cx.ball_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_y

/-- info: 'TDLean.Constructive.Cx.ball_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_a

/-- info: 'TDLean.Constructive.Cx.balls_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.balls_spec

/-- info: 'TDLean.Constructive.Cx.sSC' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sSC

/-- info: 'TDLean.Constructive.Cx.qS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qS

/-- info: 'TDLean.Constructive.Cx.sE0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sE0

/-- info: 'TDLean.Constructive.Cx.sE1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sE1

/-- info: 'TDLean.Constructive.Cx.sE2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sE2

/-- info: 'TDLean.Constructive.Cx.near' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near

/-- info: 'TDLean.Constructive.Cx.near_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_spec

/-- info: 'TDLean.Constructive.Cx.pMid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pMid

/-- info: 'TDLean.Constructive.Cx.PD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PD

/-- info: 'TDLean.Constructive.Cx.chkP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chkP

/-- info: 'TDLean.Constructive.Cx.chkP_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chkP_spec

/-- info: 'TDLean.Constructive.Cx.bC0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bC0

/-- info: 'TDLean.Constructive.Cx.bC1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bC1

/-- info: 'TDLean.Constructive.Cx.runP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runP

/-- info: 'TDLean.Constructive.Cx.runP_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runP_nil

/-- info: 'TDLean.Constructive.Cx.runP_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runP_cons

/-- info: 'TDLean.Constructive.Cx.runP_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runP_append

/-- info: 'TDLean.Constructive.Cx.pd0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pd0

/-- info: 'TDLean.Constructive.Cx.runP_get' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runP_get

/-- info: 'TDLean.Constructive.Cx.qpw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw

/-- info: 'TDLean.Constructive.Cx.pos4000' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pos4000

/-- info: 'TDLean.Constructive.Cx.mpw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mpw

/-- info: 'TDLean.Constructive.Cx.qpw_pMid' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_pMid

/-- info: 'TDLean.Constructive.Cx.qpw_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_nonneg

/-- info: 'TDLean.Constructive.Cx.qpw_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_le

/-- info: 'TDLean.Constructive.Cx.pMid_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pMid_nonneg

/-- info: 'TDLean.Constructive.Cx.pMid_le3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pMid_le3

/-- info: 'TDLean.Constructive.Cx.momS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.momS

/-- info: 'TDLean.Constructive.Cx.momC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.momC

/-- info: 'TDLean.Constructive.Cx.momQ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.momQ

/-- info: 'TDLean.Constructive.Cx.InB_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.InB_congr

/-- info: 'TDLean.Constructive.Cx.qK_term' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qK_term

/-- info: 'TDLean.Constructive.Cx.qK_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qK_zero

/-- info: 'TDLean.Constructive.Cx.mom_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_ball

/-- info: 'TDLean.Constructive.Cx.mom_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_cert

/-- info: 'TDLean.Constructive.Cx.mom_cert0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_cert0

/-- info: 'TDLean.Constructive.Cx.mom_cert1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_cert1

/-- info: 'TDLean.Constructive.Cx.datP0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datP0

/-- info: 'TDLean.Constructive.Cx.datP1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datP1

/-- info: 'TDLean.Constructive.Cx.datP0_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datP0_ok

/-- info: 'TDLean.Constructive.Cx.datP1_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datP1_ok

/-- info: 'TDLean.Constructive.Cx.datP0_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datP0_len

/-- info: 'TDLean.Constructive.Cx.datP1_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datP1_len
