/-
  TDLean.Audit.ConstructiveWave107 -- axiom guards for: Constructive ladder --
  the tail of the integral of (theta(u) - u) u^(-s-1).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTailSum

/-! ### Constructive ladder -- telescoping the step integrals, and the tail bound

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fstep_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fstep_alg

/-- info: 'TDLean.Constructive.Cx.Fk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fk

/-- info: 'TDLean.Constructive.Cx.tcl_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tcl_step

/-- info: 'TDLean.Constructive.Cx.rpow_cmp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow_cmp

/-- info: 'TDLean.Constructive.Cx.Fk_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fk_tail

/-- info: 'TDLean.Constructive.Cx.x_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.x_ge

/-- info: 'TDLean.Constructive.Cx.rpow_le_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow_le_small

/-- info: 'TDLean.Constructive.Cx.Fk_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fk_lim

/-- info: 'TDLean.Constructive.Cx.tail_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_bound
