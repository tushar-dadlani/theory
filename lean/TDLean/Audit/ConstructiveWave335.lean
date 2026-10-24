/-
  TDLean.Audit.ConstructiveWave335 -- axiom guards for: Constructive ladder -- W335: EF10d, Landau's bound on the chosen line.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPolyLine2

/-! ### Constructive ladder -- W335: EF10d, Landau's bound on the chosen line

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.far_dsq_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_dsq_bd

/-- info: 'TDLean.Constructive.Cx.poly_line2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_line2
