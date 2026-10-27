/-
  TDLean.Audit.ConstructiveWave560 -- axiom guards for: Selberg F12: second moments of F_K from small-box mean squares.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWire6

/-! ### Selberg F12: second moments of F_K from small-box mean squares

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.kK_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kK_box

/-- info: 'TDLean.Constructive.Cx.Q2_FK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Q2_FK

/-- info: 'TDLean.Constructive.Cx.ωkm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ωkm

/-- info: 'TDLean.Constructive.Cx.Bkm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Bkm

/-- info: 'TDLean.Constructive.Cx.kmol_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kmol_box

/-- info: 'TDLean.Constructive.Cx.tgc_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tgc_shift

/-- info: 'TDLean.Constructive.Cx.P_FK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.P_FK

