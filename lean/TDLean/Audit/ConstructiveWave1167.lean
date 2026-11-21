/-
  TDLean.Audit.ConstructiveWave1167 -- axiom guards for: the identity on a disc (twnG_disk); Move 18 Θ link

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinThetaP

/-! ### W1167

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.twmF_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twmF_resp

/-- info: 'TDLean.Constructive.Cx.twoF_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twoF_resp

/-- info: 'TDLean.Constructive.Cx.twE_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twE_resp

/-- info: 'TDLean.Constructive.Cx.twnL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twnL

/-- info: 'TDLean.Constructive.Cx.twnD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twnD

/-- info: 'TDLean.Constructive.Cx.twnD_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twnD_resp

/-- info: 'TDLean.Constructive.Cx.twn_dom1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twn_dom1

/-- info: 'TDLean.Constructive.Cx.twn_dom2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twn_dom2

/-- info: 'TDLean.Constructive.Cx.twsd_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twsd_ap

/-- info: 'TDLean.Constructive.Cx.twsdA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twsdA

/-- info: 'TDLean.Constructive.Cx.twnG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twnG

/-- info: 'TDLean.Constructive.Cx.twsd_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twsd_resp

/-- info: 'TDLean.Constructive.Cx.twnG_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twnG_resp

/-- info: 'TDLean.Constructive.Cx.twnD_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twnD_ball

/-- info: 'TDLean.Constructive.Cx.twnG_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twnG_holo

/-- info: 'TDLean.Constructive.Cx.twn_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twn_conv

/-- info: 'TDLean.Constructive.Cx.twnG_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twnG_rat

/-- info: 'TDLean.Constructive.Cx.twn_L_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twn_L_le

/-- info: 'TDLean.Constructive.Cx.twn_near_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twn_near_D

/-- info: 'TDLean.Constructive.Cx.twnG_disk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twnG_disk
