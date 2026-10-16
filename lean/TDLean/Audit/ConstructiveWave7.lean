/-
  TDLean.Audit.ConstructiveWave7 -- axiom guards for: Constructive ladder -- `exp` strictly increasing.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.ExpMono

/-! ### Constructive ladder -- `exp` strictly increasing, with the witness computed

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.one_add_le_tay' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.one_add_le_tay

/-- info: 'TDLean.Constructive.tay_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_core

/-- info: 'TDLean.Constructive.R.Lt.gapIdx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Lt.gapIdx

/-- info: 'TDLean.Constructive.R.Lt.gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Lt.gap

/-- info: 'TDLean.Constructive.lin_combine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lin_combine

/-- info: 'TDLean.Constructive.five_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.five_lt

/-- info: 'TDLean.Constructive.R.Lt.expWit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Lt.expWit

/-- info: 'TDLean.Constructive.R.Lt.exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.Lt.exp
