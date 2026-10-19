/-
  TDLean.Audit.ConstructiveWave134 -- axiom guards for: Constructive ladder --
  Fejer's kernel and theorem.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFejer

/-! ### Constructive ladder -- Fejér

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.normSq_ee_sin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_ee_sin

/-- info: 'TDLean.Constructive.Cx.fejer_geom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fejer_geom

/-- info: 'TDLean.Constructive.Cx.FKr_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FKr_le

/-- info: 'TDLean.Constructive.Cx.int_eeS_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_eeS_pos

/-- info: 'TDLean.Constructive.Cx.ortho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ortho

/-- info: 'TDLean.Constructive.Cx.int_FK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_FK

/-- info: 'TDLean.Constructive.Cx.FS_FSc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FS_FSc

/-- info: 'TDLean.Constructive.Cx.fejer_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fejer_pt

/-- info: 'TDLean.Constructive.Cx.fejer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fejer
