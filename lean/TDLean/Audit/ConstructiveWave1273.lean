/-
  TDLean.Audit.ConstructiveWave1273 -- axiom guards for: majorant chain: no zeros in the shifted region (wlgr_nozero); Move 20

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinL2D

/-! ### W1273

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wlch_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlch_zero

/-- info: 'TDLean.Constructive.Cx.wlgrY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlgrY

/-- info: 'TDLean.Constructive.Cx.wlgrB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlgrB

/-- info: 'TDLean.Constructive.Cx.wlgr_dbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlgr_dbd

/-- info: 'TDLean.Constructive.Cx.wlgr_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlgr_main

/-- info: 'TDLean.Constructive.Cx.wlgr_noXi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlgr_noXi

/-- info: 'TDLean.Constructive.Cx.wlgr_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlgr_nozero
