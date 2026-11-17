/-
  TDLean.Audit.ConstructiveWave825 -- axiom guards for: uniform continuity of e^{imz}/z⁴ and its line integral J_m(y) (phi_ucs, JK4); Move 7 stage 2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLineK4UC

/-! ### W825

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lkD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lkD

/-- info: 'TDLean.Constructive.Cx.k4_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_ucs

/-- info: 'TDLean.Constructive.Cx.k4_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_bd

/-- info: 'TDLean.Constructive.Cx.phi_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_ucs

/-- info: 'TDLean.Constructive.Cx.phi_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_bd

/-- info: 'TDLean.Constructive.Cx.line_in_phiD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_in_phiD

/-- info: 'TDLean.Constructive.Cx.lineK4_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lineK4_loc

/-- info: 'TDLean.Constructive.Cx.JK4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JK4
