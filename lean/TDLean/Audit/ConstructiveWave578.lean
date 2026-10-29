/-
  TDLean.Audit.ConstructiveWave578 -- axiom guards for: Constructive W578: dividing by a linear factor at a zero.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDivZero

/-! ### Constructive W578: dividing by a linear factor at a zero

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qK_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qK_split

/-- info: 'TDLean.Constructive.Cx.qK_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qK_lip

/-- info: 'TDLean.Constructive.Cx.qK_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qK_der

/-- info: 'TDLean.Constructive.Cx.Gq_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gq_der

/-- info: 'TDLean.Constructive.Cx.Gq_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gq_holo

/-- info: 'TDLean.Constructive.Cx.Gq_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gq_eq

/-- info: 'TDLean.Constructive.Cx.derivD_linmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.derivD_linmul

/-- info: 'TDLean.Constructive.Cx.Rct.In_seg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Rct.In_seg

/-- info: 'TDLean.Constructive.Cx.deriv_unique_rect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_unique_rect

/-- info: 'TDLean.Constructive.Cx.Gq_eq'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gq_eq'

/-- info: 'TDLean.Constructive.Cx.Gq_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gq_low

