/-
  TDLean.Audit.ConstructiveWave1061 -- axiom guards for: the residue box around s = 1 with the damping factor (li_box1); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiBox1

/-! ### W1061

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lb_ucsW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb_ucsW

/-- info: 'TDLean.Constructive.Cx.lb1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb1_alg

/-- info: 'TDLean.Constructive.Cx.lb1_U4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb1_U4

/-- info: 'TDLean.Constructive.Cx.lb1_kg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb1_kg

/-- info: 'TDLean.Constructive.Cx.lb1_kg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb1_kg2

/-- info: 'TDLean.Constructive.Cx.lb1_Eb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb1_Eb

/-- info: 'TDLean.Constructive.Cx.lb1_Eb1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb1_Eb1

/-- info: 'TDLean.Constructive.Cx.lb1BF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lb1BF

/-- info: 'TDLean.Constructive.Cx.li_box1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_box1
