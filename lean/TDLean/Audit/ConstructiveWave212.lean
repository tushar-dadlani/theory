/-
  TDLean.Audit.ConstructiveWave212 -- axiom guards for: Constructive ladder --
  zeta_E polynomially bounded

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMBd

/-- info: 'TDLean.Constructive.Cx.npow_poly4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_poly4

/-- info: 'TDLean.Constructive.Cx.npow_poly4'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_poly4'

/-- info: 'TDLean.Constructive.Cx.zetaE_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaE_bd
