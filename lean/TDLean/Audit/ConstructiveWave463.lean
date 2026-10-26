/-
  TDLean.Audit.ConstructiveWave463 -- axiom guards for: W463 (Hardy G7a–b): geometric blocks and the transform-side bound.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyGeo
import TDLean.Constructive.CxHardyTB

/-! ### W463 (Hardy G7a–b): geometric blocks and the transform-side bound

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_geoR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_geoR

/-- info: 'TDLean.Constructive.Cx.intI_geoL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_geoL

/-- info: 'TDLean.Constructive.Cx.split5_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.split5_bd

/-- info: 'TDLean.Constructive.Cx.dltE_far_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltE_far_pos

/-- info: 'TDLean.Constructive.Cx.dltE_far_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltE_far_neg

/-- info: 'TDLean.Constructive.Cx.dltE_near' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltE_near

/-- info: 'TDLean.Constructive.Cx.trans_bd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.trans_bd

