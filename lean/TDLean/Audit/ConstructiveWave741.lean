/-
  TDLean.Audit.ConstructiveWave741 -- axiom guards for: L2, explicit bounds for 1/zeta and 1/xi off the line from the rate data (W741).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaEpsD

/-! ### W741

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta_coverP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_coverP

/-- info: 'TDLean.Constructive.Cx.zeta_three_upperP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_three_upperP

/-- info: 'TDLean.Constructive.Cx.epsZ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.epsZ_spec

/-- info: 'TDLean.Constructive.Cx.zeta_eps_upperP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_eps_upperP

/-- info: 'TDLean.Constructive.Cx.zeta_epsP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_epsP

/-- info: 'TDLean.Constructive.Cx.epsCD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.epsCD

/-- info: 'TDLean.Constructive.Cx.zeta_epsD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_epsD

/-- info: 'TDLean.Constructive.Cx.epsCRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.epsCRH

/-- info: 'TDLean.Constructive.Cx.zeta_epsRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_epsRH

/-- info: 'TDLean.Constructive.Cx.xi_epsD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_epsD

/-- info: 'TDLean.Constructive.Cx.xi_epsRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_epsRH
