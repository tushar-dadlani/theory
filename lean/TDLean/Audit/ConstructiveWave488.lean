/-
  TDLean.Audit.ConstructiveWave488 -- axiom guards for: A6f (Selberg): the multiplicative weight h(rho), |J| Y^2 <= K^2 h.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHloc

/-! ### A6f (Selberg): the multiplicative weight h(rho), |J| Y^2 <= K^2 h

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.loc_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc_h

/-- info: 'TDLean.Constructive.Cx.h_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h_pt

/-- info: 'TDLean.Constructive.Cx.Jf_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Jf_abs_le

/-- info: 'TDLean.Constructive.Cx.h_ident' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h_ident

/-- info: 'TDLean.Constructive.Cx.hq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hq_le

/-- info: 'TDLean.Constructive.Cx.JY_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JY_le

