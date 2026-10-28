/-
  TDLean.Audit.ConstructiveWave569 -- axiom guards for: W569: Stirling's series for every w.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxStirAll

/-! ### W569: Stirling's series for every w

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rkS_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rkS_dbound

/-- info: 'TDLean.Constructive.Cx.rhoA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoA

/-- info: 'TDLean.Constructive.Cx.rhoA_im_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoA_im_bd

/-- info: 'TDLean.Constructive.Cx.Pp_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pp_exp

/-- info: 'TDLean.Constructive.Cx.rhoA_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoA_split

/-- info: 'TDLean.Constructive.Cx.stirC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stirC

/-- info: 'TDLean.Constructive.Cx.stirling_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stirling_all

