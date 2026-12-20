/-
  TDLean.Audit.ConstructiveWave756 -- axiom guards for: reflection (a verified rectangle is a prefix of the target) and certificate systems for the target (W756).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHReflect

/-! ### W756

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.CertSys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys

/-- info: 'TDLean.Constructive.Cx.CertSys.Passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.Passes

/-- info: 'TDLean.Constructive.Cx.CertSys.halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.halts

/-- info: 'TDLean.Constructive.Cx.CertSys.rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.rh

/-- info: 'TDLean.Constructive.Cx.CertSys.Complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.Complete

/-- info: 'TDLean.Constructive.Cx.CertSys.iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.iff

/-- info: 'TDLean.Constructive.Cx.CertSys.sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.sum

/-- info: 'TDLean.Constructive.Cx.CertSys.passes_inl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.passes_inl

/-- info: 'TDLean.Constructive.Cx.CertSys.passes_inr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.passes_inr

/-- info: 'TDLean.Constructive.Cx.CertSys.sum_complete_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.sum_complete_left

/-- info: 'TDLean.Constructive.Cx.CertSys.sum_complete_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.sum_complete_right

/-- info: 'TDLean.Constructive.Cx.lvlSys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lvlSys

/-- info: 'TDLean.Constructive.Cx.CertSys.mk_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.mk_chk

/-- info: 'TDLean.Constructive.Cx.lvlSys_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lvlSys_chk

/-- info: 'TDLean.Constructive.Cx.lvlSys_passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lvlSys_passes

/-- info: 'TDLean.Constructive.Cx.lvlSys_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lvlSys_complete

/-- info: 'TDLean.Constructive.Cx.CertSys.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.ext

/-- info: 'TDLean.Constructive.Cx.CertSys.ext_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.ext_complete

/-- info: 'TDLean.Constructive.Cx.CertSys.ext_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.ext_iff

/-- info: 'TDLean.Constructive.Cx.CertSys.PolyB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.PolyB

/-- info: 'TDLean.Constructive.Cx.CertSys.polyB_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.polyB_rh

/-- info: 'TDLean.Constructive.Cx.cs_any' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cs_any

/-- info: 'TDLean.Constructive.Cx.cs_any_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cs_any_spec

/-- info: 'TDLean.Constructive.Cx.cs_any_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cs_any_of

/-- info: 'TDLean.Constructive.Cx.CertSys.pi01' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.pi01

/-- info: 'TDLean.Constructive.Cx.CertSys.pi01_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CertSys.pi01_of

/-- info: 'TDLean.Constructive.Cx.Verified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Verified

/-- info: 'TDLean.Constructive.Cx.reflKB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.reflKB

/-- info: 'TDLean.Constructive.Cx.refl_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_band

/-- info: 'TDLean.Constructive.Cx.refl_test' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_test

/-- info: 'TDLean.Constructive.Cx.refl_halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_halts

/-- info: 'TDLean.Constructive.Cx.reflY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.reflY

/-- info: 'TDLean.Constructive.Cx.refl_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_iff

/-- info: 'TDLean.Constructive.Cx.refl_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_prefix

/-- info: 'TDLean.Constructive.Cx.verified_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.verified_mono

/-- info: 'TDLean.Constructive.Cx.verified308_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.verified308_gen

/-- info: 'TDLean.Constructive.Cx.verified308' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.verified308

/-- info: 'TDLean.Constructive.Cx.refl_prefix308' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_prefix308

/-- info: 'TDLean.Constructive.Cx.RectCert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RectCert

/-- info: 'TDLean.Constructive.Cx.rectChk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rectChk

/-- info: 'TDLean.Constructive.Cx.rectLvl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rectLvl

/-- info: 'TDLean.Constructive.Cx.rect_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rect_sound

/-- info: 'TDLean.Constructive.Cx.rectSys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rectSys

/-- info: 'TDLean.Constructive.Cx.rectSys_passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rectSys_passes

/-- info: 'TDLean.Constructive.Cx.rectSys_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rectSys_rh

/-- info: 'TDLean.Constructive.Cx.rectSys_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rectSys_prefix

