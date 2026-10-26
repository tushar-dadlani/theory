/-
  TDLean.Audit.ConstructiveWave495 -- axiom guards for: P2 (Selberg): Plancherel as an inequality.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPlanch6
import TDLean.Constructive.CxPlanch7
import TDLean.Constructive.CxPlanch8

/-! ### P2 (Selberg): Plancherel as an inequality

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_re_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_re_ext

/-- info: 'TDLean.Constructive.Cx.e_gEa_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e_gEa_ge

/-- info: 'TDLean.Constructive.Cx.FkP_uc2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FkP_uc2

/-- info: 'TDLean.Constructive.Cx.IkP_RS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IkP_RS

/-- info: 'TDLean.Constructive.Cx.RS_TSh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RS_TSh

/-- info: 'TDLean.Constructive.Cx.sq_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_dom

/-- info: 'TDLean.Constructive.Cx.planch_ineq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.planch_ineq

