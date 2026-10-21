/-
  TDLean.Audit.ConstructiveWave228 -- axiom guards for: Constructive ladder --
  one explicit Taylor error for (s-1) zeta_E

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaTaylor

/-- info: 'TDLean.Constructive.Cx.tErr_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tErr_nonneg

/-- info: 'TDLean.Constructive.Cx.norm_sm1_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_sm1_le

/-- info: 'TDLean.Constructive.Cx.zeta_taylor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_taylor
