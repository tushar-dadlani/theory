/-
  TDLean.Audit.ConstructiveWave308 -- axiom guards for: Constructive ladder -- W308: explicit formula EF5d, the residue formula for zeta on a box with zeros as model roots.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFShift
import TDLean.Constructive.CxEFZetaA
import TDLean.Constructive.CxEFZetaB
import TDLean.Constructive.CxEFZetaC

/-! ### Constructive ladder -- W308: explicit formula EF5d, the residue formula for zeta on a box with zeros as model roots

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wsum_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsum_shift

/-- info: 'TDLean.Constructive.Cx.box_logd_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_logd_c

/-- info: 'TDLean.Constructive.Cx.deriv_err_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_err_pt

/-- info: 'TDLean.Constructive.Cx.model_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.model_D

/-- info: 'TDLean.Constructive.Cx.GT_der_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GT_der_D

/-- info: 'TDLean.Constructive.Cx.deriv_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_pt

/-- info: 'TDLean.Constructive.Cx.root_far_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_far_c

/-- info: 'TDLean.Constructive.Cx.wsum_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsum_pt

/-- info: 'TDLean.Constructive.Cx.zpT_lead3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpT_lead3

/-- info: 'TDLean.Constructive.Cx.box_zeta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_zeta

