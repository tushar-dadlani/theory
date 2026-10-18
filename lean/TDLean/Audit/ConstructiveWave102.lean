/-
  TDLean.Audit.ConstructiveWave102 -- axiom guards for: Constructive ladder --
  uniform holomorphy of Newman's function on a zero-free region.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHoloFam
import TDLean.Constructive.CxNewmanW

/-! ### Constructive ladder -- one modulus for all disks

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fam_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_mul

/-- info: 'TDLean.Constructive.Cx.fam_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_inv

/-- info: 'TDLean.Constructive.Cx.rgTheta_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgTheta_eq

/-- info: 'TDLean.Constructive.Cx.rgPsi_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgPsi_eq

/-- info: 'TDLean.Constructive.Cx.rgTheta_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgTheta_bd

/-- info: 'TDLean.Constructive.Cx.rgTheta_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgTheta_respects

/-- info: 'TDLean.Constructive.Cx.rgTheta_fam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgTheta_fam

/-- info: 'TDLean.Constructive.Cx.rgPsi_fam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgPsi_fam
