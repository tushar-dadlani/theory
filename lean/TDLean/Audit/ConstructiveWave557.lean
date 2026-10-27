/-
  TDLean.Audit.ConstructiveWave557 -- axiom guards for: Selberg F9: from the counting inequality to a list of distinct zeros.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCountZ

/-! ### Selberg F9: from the counting inequality to a list of distinct zeros

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.window_zero'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.window_zero'

/-- info: 'TDLean.Constructive.Cx.decG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.decG

/-- info: 'TDLean.Constructive.Cx.decG_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.decG_true

/-- info: 'TDLean.Constructive.Cx.decG_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.decG_false

/-- info: 'TDLean.Constructive.Cx.cntN_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cntN_congr

/-- info: 'TDLean.Constructive.Cx.tgc_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tgc_eq

/-- info: 'TDLean.Constructive.Cx.grid_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grid_lt

/-- info: 'TDLean.Constructive.Cx.gap_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gap_eqv

/-- info: 'TDLean.Constructive.Cx.tauG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tauG

/-- info: 'TDLean.Constructive.Cx.tauG_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tauG_nonneg

/-- info: 'TDLean.Constructive.Cx.count_zeros' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.count_zeros

