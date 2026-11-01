/-
  TDLean.Audit.UncountableWave2 -- axiom guards for: countable/uncountable carried to the constructive reals through
  the R8 bridge -- exactly `[propext, Quot.sound]`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.UncountableBridge

/-! ### The constructive side

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.lt_congr_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lt_congr_left

/-- info: 'TDLean.Constructive.R.lt_congr_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lt_congr_right

/-- info: 'TDLean.Constructive.R.apart_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.apart_congr

/-- info: 'TDLean.Constructive.PureBridge.qlt_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.qlt_iff

/-- info: 'TDLean.Constructive.PureBridge.lt_toR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.lt_toR

/-- info: 'TDLean.Constructive.PureBridge.apart_toR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.apart_toR

/-- info: 'TDLean.Constructive.PureBridge.qOfC_qIdxC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.qOfC_qIdxC

/-- info: 'TDLean.Constructive.PureBridge.cantorC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.cantorC

/-- info: 'TDLean.Constructive.PureBridge.cantorC_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.cantorC_mem

/-- info: 'TDLean.Constructive.PureBridge.irrC_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.PureBridge.irrC_apart
