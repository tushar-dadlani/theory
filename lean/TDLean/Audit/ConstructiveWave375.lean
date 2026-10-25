/-
  TDLean.Audit.ConstructiveWave375 -- axiom guards for: Constructive ladder -- W375: psi(X) = X + O(X exp(-c sqrt(log X))), explicit.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxUGrowth
import TDLean.Constructive.CxURate

/-! ### Constructive ladder -- W375: psi(X) = X + O(X exp(-c sqrt(log X))), explicit

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.xs_leU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xs_leU

/-- info: 'TDLean.Constructive.Cx.psi1_paramU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_paramU

/-- info: 'TDLean.Constructive.Cx.den_le_mU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.den_le_mU

/-- info: 'TDLean.Constructive.Cx.QBU_le_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QBU_le_m

/-- info: 'TDLean.Constructive.Cx.psi1_rateU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_rateU

/-- info: 'TDLean.Constructive.Cx.psi_rateU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_rateU

/-- info: 'TDLean.Constructive.Cx.psi_XU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_XU

/-- info: 'TDLean.Constructive.Cx.psi_sqrt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_sqrt

