/-
  TDLean.Audit.ConstructiveWave1405 -- axiom guards for: W1405: the bottom edge of the explicit formula for L(s, chi_5) bounded by 1e-80.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLamBot5

/-! ### W1405: the bottom edge of the explicit formula for L(s, chi_5) bounded by 1e-80

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.logd_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_bd

/-- info: 'TDLean.Constructive.Cx.kap63_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kap63_one

/-- info: 'TDLean.Constructive.Cx.edgeBot_ld' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edgeBot_ld

/-- info: 'TDLean.Constructive.Cx.ivB_DL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivB_DL

/-- info: 'TDLean.Constructive.Cx.lam5_dbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam5_dbd

/-- info: 'TDLean.Constructive.Cx.rL_bot_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rL_bot_n

/-- info: 'TDLean.Constructive.Cx.gau8_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gau8_bot

/-- info: 'TDLean.Constructive.Cx.botQ_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.botQ_le

/-- info: 'TDLean.Constructive.Cx.lam5_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam5_bot

/-- info: 'TDLean.Constructive.Cx.lam5_gaussC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam5_gaussC

/-- info: 'TDLean.Constructive.Cx.lam5_gauss' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam5_gauss

