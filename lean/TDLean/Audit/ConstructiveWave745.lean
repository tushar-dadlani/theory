/-
  TDLean.Audit.ConstructiveWave745 -- axiom guards for: finite-height A2 below height 50, unconditional (W745).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxA2Fin

/-! ### W745

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.a2f_dist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2f_dist

/-- info: 'TDLean.Constructive.Cx.a2f_prod_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2f_prod_le

/-- info: 'TDLean.Constructive.Cx.a2fK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2fK

/-- info: 'TDLean.Constructive.Cx.a2f_lowH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2f_lowH

/-- info: 'TDLean.Constructive.Cx.a2f_prod_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2f_prod_ge

/-- info: 'TDLean.Constructive.Cx.a2f_zpt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2f_zpt

/-- info: 'TDLean.Constructive.Cx.a2fC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2fC

/-- info: 'TDLean.Constructive.Cx.xi_A2fin_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_A2fin_gen

/-- info: 'TDLean.Constructive.Cx.xi_A2fin515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_A2fin515
