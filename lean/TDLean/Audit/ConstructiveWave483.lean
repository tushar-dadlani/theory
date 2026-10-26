/-
  TDLean.Audit.ConstructiveWave483 -- axiom guards for: Selberg A5c: Lemma 13 (Perron bound for the zeta^(-1/2) sums).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLem13B
import TDLean.Constructive.CxLem13C
import TDLean.Constructive.CxLem13D

/-! ### Selberg A5c: Lemma 13 (Perron bound for the zeta^(-1/2) sums)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Phi_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Phi_near

/-- info: 'TDLean.Constructive.Cx.Phi_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Phi_far

/-- info: 'TDLean.Constructive.Cx.gAl_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gAl_far

/-- info: 'TDLean.Constructive.Cx.sym_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sym_step

/-- info: 'TDLean.Constructive.Cx.sym_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sym_sum

/-- info: 'TDLean.Constructive.Cx.lemma13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lemma13

/-- info: 'TDLean.Constructive.Cx.fI_int_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fI_int_le

