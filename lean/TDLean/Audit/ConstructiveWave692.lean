/-
  TDLean.Audit.ConstructiveWave692 -- axiom guards for: the numeric boundary inputs of Turing's criterion at
  heights 100 and 200 (W692).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringZRe

/-! ### `Cx.zre50`, `Cx.zre100`, `Cx.zseg_low_of` (W692)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.re_zeta_seg_100x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_zeta_seg_100x

/-- info: 'TDLean.Constructive.Cx.re_zeta_seg_200x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_zeta_seg_200x

/-- info: 'TDLean.Constructive.Cx.box100x_0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box100x_0

/-- info: 'TDLean.Constructive.Cx.box200x_0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box200x_0

/-- info: 'TDLean.Constructive.Cx.zre_num_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zre_num_of

/-- info: 'TDLean.Constructive.Cx.zseg_low_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zseg_low_of

/-- info: 'TDLean.Constructive.Cx.zseg100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zseg100

/-- info: 'TDLean.Constructive.Cx.zseg200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zseg200

/-- info: 'TDLean.Constructive.Cx.zre50' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zre50

/-- info: 'TDLean.Constructive.Cx.zre100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zre100
