/-
  TDLean.Audit.ConstructiveWave418 -- axiom guards for: W418: M(x) from a zero-free half-plane and a bound for 1/zeta.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFHMuRate

/-! ### W418: M(x) from a zero-free half-plane and a bound for 1/zeta

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ZFC.Fm_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.Fm_ucs

/-- info: 'TDLean.Constructive.Cx.ZFC.mu_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.mu_bd

/-- info: 'TDLean.Constructive.Cx.ZFC.nsq_div_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.nsq_div_le

/-- info: 'TDLean.Constructive.Cx.ZFC.uHyp_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.uHyp_of

/-- info: 'TDLean.Constructive.Cx.eHm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eHm_le

/-- info: 'TDLean.Constructive.Cx.SBM_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SBM_eqv

/-- info: 'TDLean.Constructive.Cx.perr_leM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.perr_leM

/-- info: 'TDLean.Constructive.Cx.mu_rate_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu_rate_b

