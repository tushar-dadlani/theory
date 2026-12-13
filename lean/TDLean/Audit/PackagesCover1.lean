/-
  TDLean.Audit.PackagesCover1 -- axiom guards for `TDLean.Packages.CoqCover1`
  (phase 2: unnamed Coq results of `packages/GHS/`). Tier L1.
-/

import TDLean.Packages.CoqCover1

/-- info: 'TDLean.Packages.CoqCover1.native_fixed_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover1.native_fixed_points

/-- info: 'TDLean.Packages.CoqCover1.rh_tables' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover1.rh_tables

/-- info: 'TDLean.Packages.CoqCover1.no_off_axis_zeros_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover1.no_off_axis_zeros_false

/-- info: 'TDLean.Packages.CoqCover1.triple_depths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover1.triple_depths
