/-
  TDLean.Audit.ConstructiveWave215 -- axiom guards for: Constructive ladder --
  (s-1) zeta_E approximated by one explicit polynomial

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMPoly

/-- info: 'TDLean.Constructive.Cx.gp1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gp1_alg

/-- info: 'TDLean.Constructive.Cx.gp2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gp2_alg

/-- info: 'TDLean.Constructive.Cx.gp3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gp3_alg

/-- info: 'TDLean.Constructive.Cx.gp4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gp4_alg

/-- info: 'TDLean.Constructive.Cx.tterm_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tterm_err

/-- info: 'TDLean.Constructive.Cx.lin_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_err

/-- info: 'TDLean.Constructive.Cx.sc_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sc_err

/-- info: 'TDLean.Constructive.Cx.norm_invSucc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_invSucc_le

/-- info: 'TDLean.Constructive.Cx.norm5_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm5_le

/-- info: 'TDLean.Constructive.Cx.gpoly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpoly

/-- info: 'TDLean.Constructive.Cx.peval_gpoly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_gpoly

/-- info: 'TDLean.Constructive.Cx.gpoly_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpoly_err

/-- info: 'TDLean.Constructive.Cx.rpow_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow_split

/-- info: 'TDLean.Constructive.Cx.emtail_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emtail_small
