/-
  TDLean.Audit.ConstructiveWave18 -- axiom guards for: Constructive ladder -- tagged partitions.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Tagged

/-! ### Constructive ladder -- Riemann sums on arbitrary tagged partitions

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.TagPart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.TagPart

/-- info: 'TDLean.Constructive.R.RSt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.RSt

/-- info: 'TDLean.Constructive.R.TagPart.lt0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.TagPart.lt0

/-- info: 'TDLean.Constructive.R.sumR_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sumR_ofQ

/-- info: 'TDLean.Constructive.sumTo_telescope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sumTo_telescope

/-- info: 'TDLean.Constructive.R.integral_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_split

/-- info: 'TDLean.Constructive.R.integral_tagged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_tagged
