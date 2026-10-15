/-
  TDLean.Audit.CoreWave3 -- axiom guards for: Constructive arithmetic core -- unique factorisation.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Core.Factorisation

/-! ### Constructive arithmetic core -- unique factorisation

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Core.Factorisation.count_gridList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.count_gridList

/-- info: 'TDLean.Core.Factorisation.isPrimeCollection_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.isPrimeCollection_iff

/-- info: 'TDLean.Core.Factorisation.factorise' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.factorise

/-- info: 'TDLean.Core.Factorisation.FactorGrid.counts_perm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.FactorGrid.counts_perm

/-- info: 'TDLean.Core.Factorisation.FactorGrid.counts_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.FactorGrid.counts_unique

/-- info: 'TDLean.Core.Factorisation.exists_perm_forall₂_of_map' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.exists_perm_forall₂_of_map

/-- info: 'TDLean.Core.Factorisation.FactorGrid.unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.FactorGrid.unique

/-- info: 'TDLean.Core.Factorisation.twelveFwd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.twelveFwd

/-- info: 'TDLean.Core.Factorisation.twelveBwd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.twelveBwd

/-- info: 'TDLean.Core.Factorisation.twelveFactor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.twelveFactor

/-- info: 'TDLean.Core.Factorisation.twelveFactorisation' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.twelveFactorisation

/-- info: 'TDLean.Core.Factorisation.twelve_unique' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.twelve_unique

