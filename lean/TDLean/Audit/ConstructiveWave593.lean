/-
  TDLean.Audit.ConstructiveWave593 -- axiom guards for: Riemann-Siegel RS8: the certificate at t = 999.5 and the first zero of zeta certified at sqrt(t) cost (W593).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRS9995
import TDLean.Constructive.CxRSZero1000

/-! ### Riemann-Siegel RS8: the certificate at t = 999.5 and the first zero of zeta certified at sqrt(t) cost (W593)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rsOKCxRS9995' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsOKCxRS9995

/-- info: 'TDLean.Constructive.Cx.rsTermsCxRS9995' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsTermsCxRS9995

/-- info: 'TDLean.Constructive.Cx.rsSegsCxRS9995' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsSegsCxRS9995

/-- info: 'TDLean.Constructive.Cx.rsSignCxRS9995' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsSignCxRS9995

/-- info: 'TDLean.Constructive.Cx.zeta_zero_9995_10005' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_9995_10005

