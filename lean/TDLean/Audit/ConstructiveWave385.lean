/-
  TDLean.Audit.ConstructiveWave385 -- axiom guards for: Constructive ladder -- W385: the Borel-Caratheodory inequality for holomorphic functions.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBorelHolo

/-! ### Constructive ladder -- W385: the Borel-Caratheodory inequality for holomorphic functions

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.bcA_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bcA_esum

/-- info: 'TDLean.Constructive.Cx.tsum_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsum_zero

/-- info: 'TDLean.Constructive.Cx.poly_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_bd

/-- info: 'TDLean.Constructive.Cx.sample_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sample_re

/-- info: 'TDLean.Constructive.Cx.holo_bc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_bc

