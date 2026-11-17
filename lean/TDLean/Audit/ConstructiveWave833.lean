/-
  TDLean.Audit.ConstructiveWave833 -- axiom guards for: no exact zeros right of σ ⇒ uniform zero-free half-plane (nzQ_zfhpU); Move 8

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQuasiNZ

/-! ### W833

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.nzQ_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nzQ_local

/-- info: 'TDLean.Constructive.Cx.row_nearQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.row_nearQ

/-- info: 'TDLean.Constructive.Cx.nzQ_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nzQ_row

/-- info: 'TDLean.Constructive.Cx.nzQ_zfhpU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nzQ_zfhpU
