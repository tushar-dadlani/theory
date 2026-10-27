/-
  TDLean.Audit.ConstructiveWave537 -- axiom guards for: W537: the pair weights are |phi(1/2+it)|^2; the mollified top is |phi|^2 Top (Selberg L2a).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhiSq

/-! ### W537: the pair weights are |phi(1/2+it)|^2; the mollified top is |phi|^2 Top (Selberg L2a)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.phi_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_term

/-- info: 'TDLean.Constructive.Cx.phi_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_sq

/-- info: 'TDLean.Constructive.Cx.F_fac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.F_fac

