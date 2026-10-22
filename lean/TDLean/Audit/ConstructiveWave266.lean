/-
  TDLean.Audit.ConstructiveWave266 -- axiom guards for: Constructive ladder --
  constant bookkeeping for one non-vanishing step

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiStepQ

/-- info: 'TDLean.Constructive.Cx.qpw_invp' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_invp

/-- info: 'TDLean.Constructive.Cx.qpw_frac' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_frac

/-- info: 'TDLean.Constructive.Cx.hT_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hT_of

/-- info: 'TDLean.Constructive.Cx.frac_leN' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.frac_leN

/-- info: 'TDLean.Constructive.Cx.hE_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hE_of

/-- info: 'TDLean.Constructive.Cx.hΛ_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hΛ_of
