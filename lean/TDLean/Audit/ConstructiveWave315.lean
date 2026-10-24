/-
  TDLean.Audit.ConstructiveWave315 -- axiom guards for: Constructive ladder -- W315: explicit formula EF7c, no residues in the strip below height 5.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiMin0
import TDLean.Constructive.CxEFLowG
import TDLean.Constructive.CxEFHoloJ
import TDLean.Constructive.CxEFLowBox

/-! ### Constructive ladder -- W315: explicit formula EF7c, no residues in the strip below height 5

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.xi_low0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_low0

/-- info: 'TDLean.Constructive.Cx.xi_low_sym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_low_sym

/-- info: 'TDLean.Constructive.Cx.xi_G_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_G_low

/-- info: 'TDLean.Constructive.Cx.G_low_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G_low_cert

/-- info: 'TDLean.Constructive.Cx.fam_rLD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_rLD

/-- info: 'TDLean.Constructive.Cx.low_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_apart

/-- info: 'TDLean.Constructive.Cx.low_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_deriv

/-- info: 'TDLean.Constructive.Cx.low_cauchy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_cauchy

/-- info: 'TDLean.Constructive.Cx.low_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_ucs
