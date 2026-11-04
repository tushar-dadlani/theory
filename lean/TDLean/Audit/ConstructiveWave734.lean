/-
  TDLean.Audit.ConstructiveWave734 -- axiom guards for: ∫ log|ζ| on a Turing side by Poisson–Jensen (W734).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZSideInst

/-! ### W734

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zXk_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zXk_le

/-- info: 'TDLean.Constructive.Cx.zlog_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zlog_resp

/-- info: 'TDLean.Constructive.Cx.zeta_int_loPJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_int_loPJ

/-- info: 'TDLean.Constructive.Cx.lo_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lo_form

/-- info: 'TDLean.Constructive.Cx.zKPJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKPJ_spec

/-- info: 'TDLean.Constructive.Cx.zeta_logint_atPJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_atPJ
