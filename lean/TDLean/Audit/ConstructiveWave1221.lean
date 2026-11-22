/-
  TDLean.Audit.ConstructiveWave1221 -- axiom guards for: square roots of root lists: from models in z² back to z (dbrL_prod, dbr_strip, dbrL_real, dbrL_strip); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNRoots

/-! ### W1221

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbrQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrQ

/-- info: 'TDLean.Constructive.Cx.dbrS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrS

/-- info: 'TDLean.Constructive.Cx.dbrQ_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrQ_eval

/-- info: 'TDLean.Constructive.Cx.dbrS_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrS_spec

/-- info: 'TDLean.Constructive.Cx.dbrS_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrS_root

/-- info: 'TDLean.Constructive.Cx.dbrL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrL

/-- info: 'TDLean.Constructive.Cx.dbrL_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrL_prod

/-- info: 'TDLean.Constructive.Cx.dbrL_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrL_mem

/-- info: 'TDLean.Constructive.Cx.dbr_plin_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_plin_len

/-- info: 'TDLean.Constructive.Cx.dbr_plin_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_plin_lead

/-- info: 'TDLean.Constructive.Cx.dbr_xy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_xy

/-- info: 'TDLean.Constructive.Cx.dbr_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_strip

/-- info: 'TDLean.Constructive.Cx.dbrL_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrL_real

/-- info: 'TDLean.Constructive.Cx.dbrL_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrL_strip
