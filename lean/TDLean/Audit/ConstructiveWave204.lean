/-
  TDLean.Audit.ConstructiveWave204 -- axiom guards for: Constructive ladder --
  N(T) with log Y

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNTLog

/-- info: 'TDLean.Constructive.Cx.R.log_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.log_mono

/-- info: 'TDLean.Constructive.Cx.log_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_gap

/-- info: 'TDLean.Constructive.Cx.Mn_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Mn_log

/-- info: 'TDLean.Constructive.Cx.N_T_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.N_T_log
