/-
  TDLean.Audit.TypeSysWave2 -- axiom guards for: TypeSys W2: definitions are conservative, and a library grown by a sound kernel is sound.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.Defs
import TDLean.TypeSys.Library

/-! ### TypeSys W2: definitions are conservative, and a library grown by a sound kernel is sound

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.scoped_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.scoped_mono

/-- info: 'TDLean.TypeSys.lift_scoped' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lift_scoped

/-- info: 'TDLean.TypeSys.inst_scoped' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.inst_scoped

/-- info: 'TDLean.TypeSys.scoped_lift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.scoped_lift

/-- info: 'TDLean.TypeSys.scoped_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.scoped_inst

/-- info: 'TDLean.TypeSys.scoped_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.scoped_step

/-- info: 'TDLean.TypeSys.der_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.der_scoped

/-- info: 'TDLean.TypeSys.unf_emb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.unf_emb

/-- info: 'TDLean.TypeSys.unf_lift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.unf_lift

/-- info: 'TDLean.TypeSys.unf_inst' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.unf_inst

/-- info: 'TDLean.TypeSys.step_unf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.step_unf

/-- info: 'TDLean.TypeSys.conv_unf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.conv_unf

/-- info: 'TDLean.TypeSys.EnvOK.closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.EnvOK.closed

/-- info: 'TDLean.TypeSys.der_unf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.der_unf

/-- info: 'TDLean.TypeSys.conservative' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.conservative

/-- info: 'TDLean.TypeSys.lam2_defs_consistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lam2_defs_consistent

/-- info: 'TDLean.TypeSys.size_unf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.size_unf

/-- info: 'TDLean.TypeSys.extra_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.extra_one

/-- info: 'TDLean.TypeSys.promote_pays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.promote_pays

/-- info: 'TDLean.TypeSys.KSys.lib_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.KSys.lib_sound

/-- info: 'TDLean.TypeSys.KSys.end_to_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.KSys.end_to_end

/-- info: 'TDLean.TypeSys.pts_lib_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.pts_lib_sound

/-- info: 'TDLean.TypeSys.lamStar_lib' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lamStar_lib

