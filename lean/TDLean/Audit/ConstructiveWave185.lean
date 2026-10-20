/-
  TDLean.Audit.ConstructiveWave185 -- axiom guards for: Constructive ladder --
  polynomial growth of zeta on Re s >= 1/(j+1)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaPoly

/-- info: 'TDLean.Constructive.Cx.zeta_poly_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_poly_bound

/-- info: 'TDLean.Constructive.Cx.zetaC_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_apart

/-- info: 'TDLean.Constructive.Cx.zT_poly_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zT_poly_bd
