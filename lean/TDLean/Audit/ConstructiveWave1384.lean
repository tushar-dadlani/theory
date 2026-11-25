/-
  TDLean.Audit.ConstructiveWave1384 -- axiom guards for: Bottom edge of the explicit formula bounded.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl16

/-! ### Bottom edge of the explicit formula bounded

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.kap_inv_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kap_inv_r

/-- info: 'TDLean.Constructive.Cx.edgeBot_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edgeBot_bd

/-- info: 'TDLean.Constructive.Cx.good_bot_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.good_bot_ex

/-- info: 'TDLean.Constructive.Cx.good_botO_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.good_botO_ex

/-- info: 'TDLean.Constructive.Cx.expl_of_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expl_of_good

/-- info: 'TDLean.Constructive.Cx.expl_of_goodO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expl_of_goodO

