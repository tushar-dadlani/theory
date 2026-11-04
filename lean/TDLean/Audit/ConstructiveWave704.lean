/-
  TDLean.Audit.ConstructiveWave704 -- axiom guards for: Selberg phase H2b, Q2K in closed form (W704).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelQ2

/-! ### W704

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.nest5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nest5

/-- info: 'TDLean.Constructive.Cx.selExpHalf_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selExpHalf_le

/-- info: 'TDLean.Constructive.Cx.thU_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thU_le

/-- info: 'TDLean.Constructive.Cx.selQuarter_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selQuarter_le

/-- info: 'TDLean.Constructive.Cx.BkE_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BkE_le

/-- info: 'TDLean.Constructive.Cx.RpP_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RpP_ge

/-- info: 'TDLean.Constructive.Cx.EPP_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EPP_le

/-- info: 'TDLean.Constructive.Cx.eppB_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eppB_nonneg

/-- info: 'TDLean.Constructive.Cx.thV_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thV_le

/-- info: 'TDLean.Constructive.Cx.q2K_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2K_le
