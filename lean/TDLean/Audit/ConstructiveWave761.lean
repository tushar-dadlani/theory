/-
  TDLean.Audit.ConstructiveWave761 -- axiom guards for: the Redheffer determinant in the Constructive tower: det R_N = M(N) over the integers, its unconditional bound, and RH as a growth bound on the determinant (a reformulation).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRedheffer

/-! ### the Redheffer determinant in the Constructive tower: det R_N = M(N) over the integers, its unconditional bound, and RH as a growth bound on the determinant (a reformulation)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.redh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.redh

/-- info: 'TDLean.Constructive.Cx.redh_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.redh_eq

/-- info: 'TDLean.Constructive.Cx.redheffer_sqrt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.redheffer_sqrt

/-- info: 'TDLean.Constructive.Cx.RedhefferBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RedhefferBound

/-- info: 'TDLean.Constructive.Cx.redhefferBound_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.redhefferBound_iff

/-- info: 'TDLean.Constructive.Cx.RedhefferHalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RedhefferHalf

/-- info: 'TDLean.Constructive.Cx.redhefferHalf_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.redhefferHalf_iff

/-- info: 'TDLean.Constructive.Cx.rh_iff_redheffer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_redheffer

/-- info: 'TDLean.Constructive.Cx.redheffer_exponent_ge_half' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.redheffer_exponent_ge_half

