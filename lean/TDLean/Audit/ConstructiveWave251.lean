/-
  TDLean.Audit.ConstructiveWave251 -- axiom guards for: Constructive ladder --
  the differences Delta_n to second order

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDeltaRem

/-- info: 'TDLean.Constructive.Cx.delD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.delD

/-- info: 'TDLean.Constructive.Cx.delT_ab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.delT_ab

/-- info: 'TDLean.Constructive.Cx.wgapU_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wgapU_le

/-- info: 'TDLean.Constructive.Cx.Eg_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Eg_le

/-- info: 'TDLean.Constructive.Cx.egshift_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.egshift_alg

/-- info: 'TDLean.Constructive.Cx.Eg_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Eg_shift

/-- info: 'TDLean.Constructive.Cx.brem_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.brem_alg

/-- info: 'TDLean.Constructive.Cx.bgdiff_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bgdiff_alg

/-- info: 'TDLean.Constructive.Cx.bg_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bg_le

/-- info: 'TDLean.Constructive.Cx.kgap_le'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kgap_le'

/-- info: 'TDLean.Constructive.Cx.bg_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bg_rem

/-- info: 'TDLean.Constructive.Cx.bg_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bg_diff

/-- info: 'TDLean.Constructive.Cx.prodrem_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodrem_alg

/-- info: 'TDLean.Constructive.Cx.le_mulX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_mulX

/-- info: 'TDLean.Constructive.Cx.delT_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.delT_rem

/-- info: 'TDLean.Constructive.Cx.delD_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.delD_bound
