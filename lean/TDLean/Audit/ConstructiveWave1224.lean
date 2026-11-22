/-
  TDLean.Audit.ConstructiveWave1224 -- axiom guards for: inner/outer split of the model roots; inner roots lie in the strip (dbs_strip, dbs_inner); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNSplit

/-! ### W1224

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbs_u_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_u_nonneg

/-- info: 'TDLean.Constructive.Cx.dbsV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbsV

/-- info: 'TDLean.Constructive.Cx.dbsIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbsIn

/-- info: 'TDLean.Constructive.Cx.dbs_norm_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_norm_hi

/-- info: 'TDLean.Constructive.Cx.dbs_q_lo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_q_lo

/-- info: 'TDLean.Constructive.Cx.dbs_norm_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_norm_lo

/-- info: 'TDLean.Constructive.Cx.dbs_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_in

/-- info: 'TDLean.Constructive.Cx.dbs_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_out

/-- info: 'TDLean.Constructive.Cx.dbs_pig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_pig

/-- info: 'TDLean.Constructive.Cx.dbs_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_gap

/-- info: 'TDLean.Constructive.Cx.dbs_sqrt_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_sqrt_norm

/-- info: 'TDLean.Constructive.Cx.dbsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbsL

/-- info: 'TDLean.Constructive.Cx.dbsL_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbsL_len

/-- info: 'TDLean.Constructive.Cx.dbsL_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbsL_spec

/-- info: 'TDLean.Constructive.Cx.dbmW_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbmW_respects

/-- info: 'TDLean.Constructive.Cx.dbs_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_root

/-- info: 'TDLean.Constructive.Cx.dbs_qcontra' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_qcontra

/-- info: 'TDLean.Constructive.Cx.dbs_sign_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_sign_sq

/-- info: 'TDLean.Constructive.Cx.dbs_small_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_small_aux

/-- info: 'TDLean.Constructive.Cx.dbs_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_strip

/-- info: 'TDLean.Constructive.Cx.dbs_not' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_not

/-- info: 'TDLean.Constructive.Cx.dbsLi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbsLi

/-- info: 'TDLean.Constructive.Cx.dbs_inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbs_inner
