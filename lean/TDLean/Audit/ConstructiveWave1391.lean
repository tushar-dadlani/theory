/-
  TDLean.Audit.ConstructiveWave1391 -- axiom guards for: W1391: the explicit formula for an abstract system.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl23

/-! ### W1391: the explicit formula for an abstract system

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Ent.congrF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.congrF

/-- info: 'TDLean.Constructive.Cx.ExplSys.sE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ExplSys.sE

/-- info: 'TDLean.Constructive.Cx.ExplSys.bdlow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ExplSys.bdlow

/-- info: 'TDLean.Constructive.Cx.ExplSys.wFh_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ExplSys.wFh_odd

/-- info: 'TDLean.Constructive.Cx.ExplSys.windh_symA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ExplSys.windh_symA

/-- info: 'TDLean.Constructive.Cx.ExplSys.rt_ptA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ExplSys.rt_ptA

/-- info: 'TDLean.Constructive.Cx.ExplSys.dRA_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ExplSys.dRA_uci

/-- info: 'TDLean.Constructive.Cx.ExplSys.gRA_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ExplSys.gRA_uci

/-- info: 'TDLean.Constructive.Cx.ExplSys.rt_interA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ExplSys.rt_interA

/-- info: 'TDLean.Constructive.Cx.ExplSys.expl_contA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ExplSys.expl_contA

/-- info: 'TDLean.Constructive.Cx.lamSys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamSys

/-- info: 'TDLean.Constructive.Cx.lamSysO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamSysO

