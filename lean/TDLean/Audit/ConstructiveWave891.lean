/-
  TDLean.Audit.ConstructiveWave891 -- axiom guards for: the terms of the Weierstrass series of ψ on the right edge and their bound (wsT, ws_db); Move 10, digamma identity stage B

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiTerm

/-! ### W891

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.inv_bd_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_bd_re

/-- info: 'TDLean.Constructive.Cx.rE_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_strip

/-- info: 'TDLean.Constructive.Cx.wsA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsA

/-- info: 'TDLean.Constructive.Cx.wsT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsT

/-- info: 'TDLean.Constructive.Cx.ws_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_eq

/-- info: 'TDLean.Constructive.Cx.rE_sub_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_sub_one

/-- info: 'TDLean.Constructive.Cx.rE_shift_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rE_shift_re

/-- info: 'TDLean.Constructive.Cx.norm_ofQ_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ofQ_inv

/-- info: 'TDLean.Constructive.Cx.ws_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ws_db
