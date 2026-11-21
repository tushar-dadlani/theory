/-
  TDLean.Audit.ConstructiveWave1181 -- axiom guards for: the window bound at lengths 0–3 certified unconditionally (len_inst); Move 18

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLenCert

/-! ### W1181

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lenC0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lenC0

/-- info: 'TDLean.Constructive.Cx.len_qs0_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_qs0_lo

/-- info: 'TDLean.Constructive.Cx.len_q_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_q_le

/-- info: 'TDLean.Constructive.Cx.len_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_inst
