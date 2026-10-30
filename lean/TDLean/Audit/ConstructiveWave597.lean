/-
  TDLean.Audit.ConstructiveWave597 -- axiom guards for: The Riemann-Siegel certificate at height 10^4: Xi(10000.5) <= 0 (W597).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRS10000

/-! ### The Riemann-Siegel certificate at height 10^4: Xi(10000.5) <= 0 (W597)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rsOKCxRS10000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsOKCxRS10000

/-- info: 'TDLean.Constructive.Cx.rsTermsCxRS10000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsTermsCxRS10000

/-- info: 'TDLean.Constructive.Cx.rsSegsCxRS10000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsSegsCxRS10000

/-- info: 'TDLean.Constructive.Cx.rsSignCxRS10000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsSignCxRS10000

