/-
  TDLean.Audit.ConstructiveWave280 -- axiom guards for: Constructive ladder --
  W280 part 1: certified values of the theta terms at any centre 1/4 + ib (single-pass sin,
  product enclosures, both parts of Phi_c(m) from below and above)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaEval

/-- info: 'TDLean.Constructive.R.sin_ofQ_geM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_ofQ_geM

/-- info: 'TDLean.Constructive.R.sin_ofQ_leM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_ofQ_leM

/-- info: 'TDLean.Constructive.Cx.spStepF' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spStepF

/-- info: 'TDLean.Constructive.Cx.spStep' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spStep

/-- info: 'TDLean.Constructive.Cx.spStep_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spStep_spec

/-- info: 'TDLean.Constructive.Cx.sin_lo_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sin_lo_step

/-- info: 'TDLean.Constructive.Cx.sin_hi_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sin_hi_step

/-- info: 'TDLean.Constructive.Cx.encLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.encLo

/-- info: 'TDLean.Constructive.Cx.encHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.encHi

/-- info: 'TDLean.Constructive.Cx.lo_enc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lo_enc

/-- info: 'TDLean.Constructive.Cx.hi_enc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hi_enc

/-- info: 'TDLean.Constructive.Cx.vB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vB

/-- info: 'TDLean.Constructive.Cx.re_thB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_thB

/-- info: 'TDLean.Constructive.Cx.im_thB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_thB

/-- info: 'TDLean.Constructive.Cx.PB_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PB_bounds

/-- info: 'TDLean.Constructive.Cx.zbA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zbA

/-- info: 'TDLean.Constructive.Cx.zbcL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zbcL

/-- info: 'TDLean.Constructive.Cx.zbcH' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zbcH

/-- info: 'TDLean.Constructive.Cx.zbsL' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zbsL

/-- info: 'TDLean.Constructive.Cx.zbsH' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zbsH

/-- info: 'TDLean.Constructive.Cx.thOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thOK

/-- info: 'TDLean.Constructive.Cx.thOK_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thOK_parts

/-- info: 'TDLean.Constructive.Cx.trig_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.trig_bounds

/-- info: 'TDLean.Constructive.Cx.thB_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thB_parts

/-- info: 'TDLean.Constructive.Cx.im_angle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_angle

/-- info: 'TDLean.Constructive.Cx.thReL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thReL

/-- info: 'TDLean.Constructive.Cx.thReH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thReH

/-- info: 'TDLean.Constructive.Cx.thImL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thImL

/-- info: 'TDLean.Constructive.Cx.thImH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thImH

/-- info: 'TDLean.Constructive.Cx.th_enc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.th_enc

/-- info: 'TDLean.Constructive.Cx.side0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side0

/-- info: 'TDLean.Constructive.Cx.side1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side1
