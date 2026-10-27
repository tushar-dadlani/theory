/-
  TDLean.Audit.ConstructiveWave562 -- axiom guards for: Selberg G1: Q2K instantiated.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQ2Inst

/-! ### Selberg G1: Q2K instantiated

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Q2K_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Q2K_inst

/-- info: 'TDLean.Constructive.Cx.ellc_eight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellc_eight

/-- info: 'TDLean.Constructive.Cx.cos_le_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_le_gap

/-- info: 'TDLean.Constructive.Cx.hqe_mul_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hqe_mul_le_of

/-- info: 'TDLean.Constructive.Cx.two_invSucc_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_invSucc_le

/-- info: 'TDLean.Constructive.Cx.BkE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BkE

/-- info: 'TDLean.Constructive.Cx.SbE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SbE

/-- info: 'TDLean.Constructive.Cx.q2K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2K

