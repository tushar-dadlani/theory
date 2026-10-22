/-
  TDLean.Audit.ConstructiveWave258 -- axiom guards for: Constructive ladder --
  approximate intermediate value theorem with the point as data

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGridIVT

/-- info: 'TDLean.Constructive.Cx.dIvt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dIvt

/-- info: 'TDLean.Constructive.Cx.q3e' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q3e

/-- info: 'TDLean.Constructive.Cx.dIvt_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dIvt_spec

/-- info: 'TDLean.Constructive.Cx.qle_of_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qle_of_abs

/-- info: 'TDLean.Constructive.Cx.aux_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aux_le

/-- info: 'TDLean.Constructive.Cx.grid_ivt_e' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grid_ivt_e

/-- info: 'TDLean.Constructive.Cx.q3k' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q3k

/-- info: 'TDLean.Constructive.Cx.gIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gIdx

/-- info: 'TDLean.Constructive.Cx.grid_ivt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grid_ivt

/-- info: 'TDLean.Constructive.Cx.ivtPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ivtPt

/-- info: 'TDLean.Constructive.Cx.grid_step_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grid_step_eqv

/-- info: 'TDLean.Constructive.Cx.grid_end_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grid_end_eqv

/-- info: 'TDLean.Constructive.Cx.grid_zero_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grid_zero_eqv

/-- info: 'TDLean.Constructive.Cx.gM_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gM_eqv

/-- info: 'TDLean.Constructive.Cx.uc_ivt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_ivt
