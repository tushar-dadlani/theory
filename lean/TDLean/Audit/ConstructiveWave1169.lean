/-
  TDLean.Audit.ConstructiveWave1169 -- axiom guards for: no zeros of ξ in the shifted region, by Grönwall (twgr_main); Move 18 Θ link

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinThetaV

/-! ### W1169

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.twgr_q0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twgr_q0

/-- info: 'TDLean.Constructive.Cx.twgrY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twgrY

/-- info: 'TDLean.Constructive.Cx.twgrB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twgrB

/-- info: 'TDLean.Constructive.Cx.twgr_dbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twgr_dbd

/-- info: 'TDLean.Constructive.Cx.twgrα' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twgrα

/-- info: 'TDLean.Constructive.Cx.twgrD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twgrD

/-- info: 'TDLean.Constructive.Cx.twgrD_nD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twgrD_nD

/-- info: 'TDLean.Constructive.Cx.twgr_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.twgr_main
