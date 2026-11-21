/-
  TDLean.Audit.ConstructiveWave1127 -- axiom guards for: the mesh entry q(2) enclosed (qM2_in); Move 16 H1

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMeshQ2

/-! ### W1127

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mesh2W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh2W

/-- info: 'TDLean.Constructive.Cx.spP_zero_fr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spP_zero_fr

/-- info: 'TDLean.Constructive.Cx.spH_mesh2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spH_mesh2

/-- info: 'TDLean.Constructive.Cx.qM_mesh2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qM_mesh2

/-- info: 'TDLean.Constructive.Cx.mQ2E' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2E

/-- info: 'TDLean.Constructive.Cx.mQ2_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2_ok

/-- info: 'TDLean.Constructive.Cx.mQ2_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2_pos

/-- info: 'TDLean.Constructive.Cx.mQ2_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2_B

/-- info: 'TDLean.Constructive.Cx.mQ2_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2_ge

/-- info: 'TDLean.Constructive.Cx.mQ2_ch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2_ch

/-- info: 'TDLean.Constructive.Cx.mQ2_kn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2_kn

/-- info: 'TDLean.Constructive.Cx.mQ2_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2_exp

/-- info: 'TDLean.Constructive.Cx.mQ2I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2I

/-- info: 'TDLean.Constructive.Cx.mQ2_arith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2_arith

/-- info: 'TDLean.Constructive.Cx.mQ2L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2L

/-- info: 'TDLean.Constructive.Cx.mQ2U' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2U

/-- info: 'TDLean.Constructive.Cx.mQ2_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2_lo

/-- info: 'TDLean.Constructive.Cx.mQ2_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mQ2_hi

/-- info: 'TDLean.Constructive.Cx.qM2_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qM2_in
