/-
  TDLean.Audit.ConstructiveWave1369 -- axiom guards for: W1369: the right-edge formula for Lambda'/Lambda without apartness hypotheses.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl6

/-! ### W1369: the right-edge formula for Lambda'/Lambda without apartness hypotheses

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.apart_of_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apart_of_inv

/-- info: 'TDLean.Constructive.Cx.lz_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz_apart

/-- info: 'TDLean.Constructive.Cx.gaJL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gaJL

/-- info: 'TDLean.Constructive.Cx.ex_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ex_apart

/-- info: 'TDLean.Constructive.Cx.lamWE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamWE

/-- info: 'TDLean.Constructive.Cx.lamWG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamWG

/-- info: 'TDLean.Constructive.Cx.lamWZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamWZ

/-- info: 'TDLean.Constructive.Cx.inv3_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv3_bd

/-- info: 'TDLean.Constructive.Cx.lamE_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamE_apart

/-- info: 'TDLean.Constructive.Cx.lam_logd_unc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_logd_unc

/-- info: 'TDLean.Constructive.Cx.chi5_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi5_one

/-- info: 'TDLean.Constructive.Cx.lam_logd_unc_chi5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_logd_unc_chi5

