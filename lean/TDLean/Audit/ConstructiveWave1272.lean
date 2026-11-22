/-
  TDLean.Audit.ConstructiveWave1272 -- axiom guards for: majorant chain: the local identity (wl*); Move 20

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinL2C

/-! ### W1272

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wly_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wly_term

/-- info: 'TDLean.Constructive.Cx.wly_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wly_sum

/-- info: 'TDLean.Constructive.Cx.wlg_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlg_main

/-- info: 'TDLean.Constructive.Cx.wlq_ident' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlq_ident

/-- info: 'TDLean.Constructive.Cx.wlE_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlE_resp

/-- info: 'TDLean.Constructive.Cx.wlnG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlnG

/-- info: 'TDLean.Constructive.Cx.wlnG_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlnG_resp

/-- info: 'TDLean.Constructive.Cx.wlnG_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlnG_holo

/-- info: 'TDLean.Constructive.Cx.wlnG_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlnG_rat

/-- info: 'TDLean.Constructive.Cx.wlnG_disk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlnG_disk
