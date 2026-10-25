/-
  TDLean.Audit.ConstructiveWave422 -- axiom guards for: W422: zeta << T^eps from the three-circles chain.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThreeUpperB

/-! ### W422: zeta << T^eps from the three-circles chain

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.nsq_sub1_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nsq_sub1_ge

/-- info: 'TDLean.Constructive.Cx.upper_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.upper_end

/-- info: 'TDLean.Constructive.Cx.zeta_three_upperB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_three_upperB

/-- info: 'TDLean.Constructive.Cx.zeta_eps_upperB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_eps_upperB

