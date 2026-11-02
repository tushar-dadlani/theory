/-
  TDLean.Audit.ConstructiveWave101 -- axiom guards for: Constructive ladder --
  zeta apart from 0 on Re s > 1; the wide zero-free rectangle.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaApart

/-! ### Constructive ladder -- explicit lower bounds from the Euler product

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.eulerP_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulerP_bd

/-- info: 'TDLean.Constructive.Cx.zeta_lower_euler' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_lower_euler

/-- info: 'TDLean.Constructive.Cx.den_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.den_right

/-- info: 'TDLean.Constructive.Cx.wden_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wden_apart
