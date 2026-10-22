/-
  TDLean.Audit.ConstructiveWave271 -- axiom guards for: Constructive ladder --
  certified bounds for pi

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPiCert

/-- info: 'TDLean.Constructive.Cx.cos_qpiL_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_qpiL_pos

/-- info: 'TDLean.Constructive.Cx.cos_qpiU_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_qpiU_neg

/-- info: 'TDLean.Constructive.Cx.piHalf_ge_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piHalf_ge_cert

/-- info: 'TDLean.Constructive.Cx.piHalf_le_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piHalf_le_cert

/-- info: 'TDLean.Constructive.Cx.pi_ge_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_ge_cert

/-- info: 'TDLean.Constructive.Cx.pi_le_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_le_cert
