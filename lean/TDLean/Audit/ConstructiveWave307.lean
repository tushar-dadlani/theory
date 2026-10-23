/-
  TDLean.Audit.ConstructiveWave307 -- axiom guards for: Constructive ladder -- W307: explicit formula EF5a-c, root bounds, root separation, G = (s-1)zeta on a box.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFEta
import TDLean.Constructive.CxEFRootBd
import TDLean.Constructive.CxEFSep

/-! ### Constructive ladder -- W307: explicit formula EF5a-c, root bounds, root separation, G = (s-1)zeta on a box

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.norm_mul_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_mul_low

/-- info: 'TDLean.Constructive.Cx.horner_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.horner_low

/-- info: 'TDLean.Constructive.Cx.root_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_le

/-- info: 'TDLean.Constructive.Cx.pcoef_le_pBd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcoef_le_pBd

/-- info: 'TDLean.Constructive.Cx.pfactor_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfactor_le

/-- info: 'TDLean.Constructive.Cx.root_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_far

/-- info: 'TDLean.Constructive.Cx.eT_der_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eT_der_r

/-- info: 'TDLean.Constructive.Cx.eTD_ucs_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eTD_ucs_r

/-- info: 'TDLean.Constructive.Cx.holoGT_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holoGT_r

