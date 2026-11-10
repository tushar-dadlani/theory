/-
  TDLean.Audit.ConstructiveWave752 -- axiom guards for: the on-line hypothesis discharged, the simplicity obstruction, and the reduction to band bounds (W752).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHGood

/-! ### W752

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gd_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_gap

/-- info: 'TDLean.Constructive.Cx.gd_false_of_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_false_of_zero

/-- info: 'TDLean.Constructive.Cx.gd_xi_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_xi_far

/-- info: 'TDLean.Constructive.Cx.gd_gap2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_gap2

/-- info: 'TDLean.Constructive.Cx.gd_w_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_w_alg

/-- info: 'TDLean.Constructive.Cx.gd_qhalf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_qhalf

/-- info: 'TDLean.Constructive.Cx.gd_no_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_no_right

/-- info: 'TDLean.Constructive.Cx.gd_re_of_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_re_of_zero

/-- info: 'TDLean.Constructive.Cx.gd_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_online

/-- info: 'TDLean.Constructive.Cx.good_pi01'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.good_pi01'

/-- info: 'TDLean.Constructive.Cx.gd_simple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_simple

/-- info: 'TDLean.Constructive.Cx.pi01_of_bands' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi01_of_bands
