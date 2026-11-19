/-
  TDLean.Audit.ConstructiveWave1063 -- axiom guards for: gluing the contour from six pieces (lg_split5); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiGlue

/-! ### W1063

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lg_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_sub

/-- info: 'TDLean.Constructive.Cx.lgR1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lgR1

/-- info: 'TDLean.Constructive.Cx.lgR2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lgR2

/-- info: 'TDLean.Constructive.Cx.lgCol' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lgCol

/-- info: 'TDLean.Constructive.Cx.lgC2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lgC2

/-- info: 'TDLean.Constructive.Cx.lg_split5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_split5

/-- info: 'TDLean.Constructive.Cx.lg_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_half

/-- info: 'TDLean.Constructive.Cx.lg_odd_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_odd_alg

/-- info: 'TDLean.Constructive.Cx.lg_hh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_hh

/-- info: 'TDLean.Constructive.Cx.lg_rotodd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_rotodd

/-- info: 'TDLean.Constructive.Cx.ucs_rot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucs_rot

/-- info: 'TDLean.Constructive.Cx.lbW_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lbW_resp

/-- info: 'TDLean.Constructive.Cx.lg_phi_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_phi_resp

/-- info: 'TDLean.Constructive.Cx.lg_phi_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_phi_ucs
