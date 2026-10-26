/-
  TDLean.Audit.ConstructiveWave475 -- axiom guards for: W475 (Hardy G7n): the concrete parameters.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyPar

/-! ### W475 (Hardy G7n): the concrete parameters

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jh_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jh_bound

/-- info: 'TDLean.Constructive.Cx.p_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p_bounds

/-- info: 'TDLean.Constructive.Cx.hfam_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hfam_par

/-- info: 'TDLean.Constructive.Cx.strip_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.strip_par

/-- info: 'TDLean.Constructive.Cx.xi_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_par

/-- info: 'TDLean.Constructive.Cx.cXi_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cXi_par

