/-
  TDLean.Audit.ConstructiveWave579 -- axiom guards for: Constructive W579: the winding number of a linear factor, and dividing out a zero.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWindLin

/-! ### Constructive W579: the winding number of a linear factor, and dividing out a zero

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.linHolo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.linHolo

/-- info: 'TDLean.Constructive.Cx.bd_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bd_far

/-- info: 'TDLean.Constructive.Cx.wind_lin_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind_lin_q

/-- info: 'TDLean.Constructive.Cx.lin_rou' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_rou

/-- info: 'TDLean.Constructive.Cx.lin_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_low

/-- info: 'TDLean.Constructive.Cx.wind_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind_lin

/-- info: 'TDLean.Constructive.Cx.windI_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windI_mod

/-- info: 'TDLean.Constructive.Cx.wind_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind_div

