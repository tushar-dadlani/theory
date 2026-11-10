/-
  TDLean.Audit.ConstructiveWave753 -- axiom guards for: RH as an inductive step and as windows (W753).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHStepBase

/-! ### W753

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.loc_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc_mono

/-- info: 'TDLean.Constructive.Cx.rh_iff_step_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_step_base

/-- info: 'TDLean.Constructive.Cx.Win' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Win

/-- info: 'TDLean.Constructive.Cx.loc_succ_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc_succ_iff

/-- info: 'TDLean.Constructive.Cx.rh_iff_windows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_windows

/-- info: 'TDLean.Constructive.Cx.st_caseA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.st_caseA

/-- info: 'TDLean.Constructive.Cx.loc7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc7

/-- info: 'TDLean.Constructive.Cx.loc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc_le

/-- info: 'TDLean.Constructive.Cx.loc0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc0

/-- info: 'TDLean.Constructive.Cx.rh_iff_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_step
