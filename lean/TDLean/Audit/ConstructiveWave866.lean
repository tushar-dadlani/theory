/-
  TDLean.Audit.ConstructiveWave866 -- axiom guards for: the log π term and the pole integral as named terms (wInt0_val, wLogPi, wPole); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilTerms

/-! ### W866

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mneg_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mneg_resp

/-- info: 'TDLean.Constructive.Cx.spCub_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spCub_resp

/-- info: 'TDLean.Constructive.Cx.gSpl_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gSpl_resp

/-- info: 'TDLean.Constructive.Cx.gSpl_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gSpl_zero

/-- info: 'TDLean.Constructive.Cx.npow_zeroW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_zeroW

/-- info: 'TDLean.Constructive.Cx.w0_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w0_loc

/-- info: 'TDLean.Constructive.Cx.w0_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w0_dec

/-- info: 'TDLean.Constructive.Cx.wInt0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wInt0

/-- info: 'TDLean.Constructive.Cx.w1_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w1_pt

/-- info: 'TDLean.Constructive.Cx.w0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w0_alg

/-- info: 'TDLean.Constructive.Cx.wInt0_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wInt0_val

/-- info: 'TDLean.Constructive.Cx.wLogPi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wLogPi

/-- info: 'TDLean.Constructive.Cx.wLogPi_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wLogPi_val

/-- info: 'TDLean.Constructive.Cx.pol_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pol_loc

/-- info: 'TDLean.Constructive.Cx.pol_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pol_dec

/-- info: 'TDLean.Constructive.Cx.wPole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPole
