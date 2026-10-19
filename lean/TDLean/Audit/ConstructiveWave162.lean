/-
  TDLean.Audit.ConstructiveWave162 -- axiom guards for: Constructive ladder --
  the Stirling series rho(w) = sum r(w+k)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxStirSer

/-- info: 'TDLean.Constructive.Cx.norm_wk_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_wk_re

/-- info: 'TDLean.Constructive.Cx.norm_wk_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_wk_ge

/-- info: 'TDLean.Constructive.Cx.norm_wk_ge_k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_wk_ge_k

/-- info: 'TDLean.Constructive.Cx.inv_wk_le2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_wk_le2

/-- info: 'TDLean.Constructive.Cx.inv_wk_regime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_wk_regime

/-- info: 'TDLean.Constructive.Cx.rk_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rk_bound

/-- info: 'TDLean.Constructive.Cx.inv_wk_k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_wk_k

/-- info: 'TDLean.Constructive.Cx.rk_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rk_dbound

/-- info: 'TDLean.Constructive.Cx.rhoS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoS

/-- info: 'TDLean.Constructive.Cx.rhoS_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoS_bd
