/-
  TDLean.Audit.ConstructiveWave469 -- axiom guards for: W469 (Hardy G7h): clamped families.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyFam

/-! ### W469 (Hardy G7h): clamped families

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dltN_congr_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltN_congr_on

/-- info: 'TDLean.Constructive.Cx.bJc_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bJc_in

/-- info: 'TDLean.Constructive.Cx.dltL_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltL_c

/-- info: 'TDLean.Constructive.Cx.dltR_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltR_c

/-- info: 'TDLean.Constructive.Cx.dlt_lam_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dlt_lam_c

/-- info: 'TDLean.Constructive.Cx.WtF_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WtF_uci

/-- info: 'TDLean.Constructive.Cx.RtF_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RtF_uci

