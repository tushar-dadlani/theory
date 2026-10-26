/-
  TDLean.Audit.ConstructiveWave481 -- axiom guards for: Selberg A5a: the series over S-smooth numbers.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQSer

/-! ### Selberg A5a: the series over S-smooth numbers

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.QSer_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QSer_le

/-- info: 'TDLean.Constructive.Cx.muSSer_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.muSSer_eq

/-- info: 'TDLean.Constructive.Cx.smooth_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.smooth_int

/-- info: 'TDLean.Constructive.Cx.sigma_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sigma_le

/-- info: 'TDLean.Constructive.Cx.dsum_qSmT_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_qSmT_le

