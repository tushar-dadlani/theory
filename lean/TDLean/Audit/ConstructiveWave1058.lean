/-
  TDLean.Audit.ConstructiveWave1058 -- axiom guards for: the half-turn of a symmetric rectangle (rint_rot); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiRot

/-! ### W1058

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wF_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wF_odd

/-- info: 'TDLean.Constructive.Cx.rot_qeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot_qeq

/-- info: 'TDLean.Constructive.Cx.rot_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot_h

/-- info: 'TDLean.Constructive.Cx.rot_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot_v

/-- info: 'TDLean.Constructive.Cx.lirot_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lirot_alg

/-- info: 'TDLean.Constructive.Cx.rint_rot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_rot
