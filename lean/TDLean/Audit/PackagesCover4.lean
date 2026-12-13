/-
  TDLean.Audit.PackagesCover4 -- axiom guards for `TDLean.Packages.CoqCover4`
  (phase 2: unnamed Coq results of `packages/Stratum/StratumCore.v`). Tier L1.
-/

import TDLean.Packages.CoqCover4

/-- info: 'TDLean.Packages.CoqCover4.kind_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover4.kind_facts

/-- info: 'TDLean.Packages.CoqCover4.typing_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover4.typing_facts

/-- info: 'TDLean.Packages.CoqCover4.lift_inversion' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover4.lift_inversion
