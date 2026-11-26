/-
  TDLean.Audit.ConstructiveWave1394 -- axiom guards for: W1394: Euler factor, finite Euler product, a non-integer evenly spaced system.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBeurlingLink

/-! ### W1394: Euler factor, finite Euler product, a non-integer evenly spaced system

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.seg_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_step

/-- info: 'TDLean.Constructive.Cx.seg_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_const

/-- info: 'TDLean.Constructive.Cx.psumT_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumT_le

/-- info: 'TDLean.Constructive.Cx.Lgs_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lgs_hasDeriv

/-- info: 'TDLean.Constructive.Cx.Lgs'_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lgs'_geo

/-- info: 'TDLean.Constructive.Cx.Lgs_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lgs_zero

/-- info: 'TDLean.Constructive.Cx.beur_euler_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.beur_euler_factor

/-- info: 'TDLean.Constructive.Cx.finite_euler' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.finite_euler

/-- info: 'TDLean.Constructive.Cx.halfSys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.halfSys

/-- info: 'TDLean.Constructive.Cx.halfSys_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.halfSys_D

