/-
  TDLean.Audit.ConstructiveWave231 -- axiom guards for: Constructive ladder --
  zeta_E does not depend on the cut-off

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMShift

/-- info: 'TDLean.Constructive.Cx.sh1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh1

/-- info: 'TDLean.Constructive.Cx.sh2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh2

/-- info: 'TDLean.Constructive.Cx.sh3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sh3

/-- info: 'TDLean.Constructive.Cx.emterm_idx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emterm_idx

/-- info: 'TDLean.Constructive.Cx.emH_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emH_shift

/-- info: 'TDLean.Constructive.Cx.zetaE_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaE_shift

/-- info: 'TDLean.Constructive.Cx.zetaE_indep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaE_indep
