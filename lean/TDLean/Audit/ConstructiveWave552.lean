/-
  TDLean.Audit.ConstructiveWave552 -- axiom guards for: W552: kernel box transfer and range truncation; Plancherel with an absolute constant 2e(408e^{1/4}+1) (Selberg F3-F4).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPlanchS
import TDLean.Constructive.CxWire1

/-! ### W552: kernel box transfer and range truncation; Plancherel with an absolute constant 2e(408e^{1/4}+1) (Selberg F3-F4)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Kmol_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Kmol_box

/-- info: 'TDLean.Constructive.Cx.Kmol_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Kmol_tail

/-- info: 'TDLean.Constructive.Cx.Fsum_trunc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fsum_trunc

/-- info: 'TDLean.Constructive.Cx.one_add_exp_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_add_exp_neg

/-- info: 'TDLean.Constructive.Cx.gw8_le4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gw8_le4

/-- info: 'TDLean.Constructive.Cx.R0_step_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R0_step_le

/-- info: 'TDLean.Constructive.Cx.planch_simple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.planch_simple

