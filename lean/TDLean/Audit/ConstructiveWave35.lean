/-
  TDLean.Audit.ConstructiveWave35 -- axiom guards for: Constructive ladder -- `√`, `arcsin`,
  `arccos`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.ArcSin

/-! ### Constructive ladder -- `√y = exp (½ log y)`; `arcsin`, `arccos` through `arctan`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.sqrtP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sqrtP

/-- info: 'TDLean.Constructive.R.sqrtP_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sqrtP_sq

/-- info: 'TDLean.Constructive.R.sqrtP_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sqrtP_respects

/-- info: 'TDLean.Constructive.R.sqrtP_of_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sqrtP_of_sq

/-- info: 'TDLean.Constructive.R.arcsin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arcsin

/-- info: 'TDLean.Constructive.R.cos_arcsin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_arcsin_alg

/-- info: 'TDLean.Constructive.R.cos_arcsin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_arcsin

/-- info: 'TDLean.Constructive.R.sin_arcsin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_arcsin

/-- info: 'TDLean.Constructive.R.arccos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arccos

/-- info: 'TDLean.Constructive.R.cos_arccos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_arccos

/-- info: 'TDLean.Constructive.R.sin_arccos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_arccos

/-- info: 'TDLean.Constructive.R.arcsin_sin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arcsin_sin
