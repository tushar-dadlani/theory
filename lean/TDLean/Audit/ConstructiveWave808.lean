/-
  TDLean.Audit.ConstructiveWave808 -- axiom guards for: the Riemann hypothesis in terms of the zeros of xi: RiemannHypothesis <-> every zero of xi has Re w = 1/4 (a reformulation; RH stays open).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHXi

/-! ### W808

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.XiOnLine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XiOnLine

/-- info: 'TDLean.Constructive.Cx.rh_xi_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_xi_nozero

/-- info: 'TDLean.Constructive.Cx.rh_xi_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_xi_online

/-- info: 'TDLean.Constructive.Cx.xi_online_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_online_rh

/-- info: 'TDLean.Constructive.Cx.rh_iff_xi_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_xi_online
