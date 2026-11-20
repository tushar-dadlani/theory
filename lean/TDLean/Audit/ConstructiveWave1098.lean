/-
  TDLean.Audit.ConstructiveWave1098 -- axiom guards for: the degree-2 Jensen polynomials of Ξ are hyperbolic at every shift (jhyp2); Move 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJgHyp2

/-! ### W1098

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jh2Re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jh2Re

/-- info: 'TDLean.Constructive.Cx.jh2Im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jh2Im

/-- info: 'TDLean.Constructive.Cx.jh2_ident' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jh2_ident

/-- info: 'TDLean.Constructive.Cx.jh2_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jh2_core

/-- info: 'TDLean.Constructive.Cx.jhyp2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jhyp2
