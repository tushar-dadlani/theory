/-
  TDLean.Audit.ConstructiveWave1222 -- axiom guards for: peeling: the inner factor of a real polynomial is real (dbp_peel, dbp_real); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNPeel

/-! ### W1222

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbpM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbpM

/-- info: 'TDLean.Constructive.Cx.dbpM_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbpM_eval

/-- info: 'TDLean.Constructive.Cx.dbp_nsq0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbp_nsq0

/-- info: 'TDLean.Constructive.Cx.dbp_zero_of_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbp_zero_of_mul

/-- info: 'TDLean.Constructive.Cx.dbp_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbp_par

/-- info: 'TDLean.Constructive.Cx.dbp_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbp_near

/-- info: 'TDLean.Constructive.Cx.dbp_nshift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbp_nshift

/-- info: 'TDLean.Constructive.Cx.dbp_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbp_cancel

/-- info: 'TDLean.Constructive.Cx.dbp_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbp_sub

/-- info: 'TDLean.Constructive.Cx.dbp_peel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbp_peel

/-- info: 'TDLean.Constructive.Cx.dbp_prodLin_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbp_prodLin_arg

/-- info: 'TDLean.Constructive.Cx.dbp_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbp_real
