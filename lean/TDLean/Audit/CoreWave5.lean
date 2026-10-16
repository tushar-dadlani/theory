/-
  TDLean.Audit.CoreWave5 -- axiom guards for: Constructive arithmetic core -- choice-free counting.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Core.CountingCore

/-! ### Constructive arithmetic core -- choice-free counting

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Core.CountingCore.pigeonhole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingCore.pigeonhole

/-- info: 'TDLean.Core.CountingCore.le_of_matching_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingCore.le_of_matching_fin

/-- info: 'TDLean.Core.CountingCore.sumFin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingCore.sumFin

/-- info: 'TDLean.Core.CountingCore.prodFin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingCore.prodFin

/-- info: 'TDLean.Core.CountingCore.enum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingCore.enum

/-- info: 'TDLean.Core.CountingCore.count_eq_of_matching' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingCore.count_eq_of_matching

/-- info: 'TDLean.Core.CountingCore.finCast' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingCore.finCast

/-- info: 'TDLean.Core.CountingCore.matchOfCount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingCore.matchOfCount

/-- info: 'TDLean.Core.CountingCore.matching_nonempty_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingCore.matching_nonempty_iff

/-- info: 'TDLean.Core.CountingCore.removal_count_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingCore.removal_count_eq

/-- info: 'TDLean.Core.CountingCore.remainderMatching' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingCore.remainderMatching

/-- info: 'TDLean.Core.CountingCore.removal_iff_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingCore.removal_iff_lt

