/-
  TDLean.Audit.ConstructiveWave146 -- axiom guards for: Constructive ladder --
  zeros spread along chains of disks.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIdentity2

/-- info: 'TDLean.Constructive.Cx.deriv_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_resp

/-- info: 'TDLean.Constructive.Cx.quarter_le_DB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quarter_le_DB

/-- info: 'TDLean.Constructive.Cx.zero_spread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_spread

/-- info: 'TDLean.Constructive.Cx.tri_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tri_alg

/-- info: 'TDLean.Constructive.Cx.chain_spread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chain_spread
