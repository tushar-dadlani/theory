/-
  TDLean.Audit.ConstructiveWave755 -- axiom guards for: the test at every larger level, and the verified prefix as the first 303 instances of the Pi01 sentence (W755).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHMono

/-! ### W755

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mono_ap_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_ap_ge

/-- info: 'TDLean.Constructive.Cx.mono_complete_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_complete_ge

/-- info: 'TDLean.Constructive.Cx.mono_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_band

/-- info: 'TDLean.Constructive.Cx.rhTest_of_band_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_of_band_ge

/-- info: 'TDLean.Constructive.Cx.mono_KB308' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_KB308

/-- info: 'TDLean.Constructive.Cx.kbY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kbY

/-- info: 'TDLean.Constructive.Cx.rh_iff_pi01Y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_pi01Y

/-- info: 'TDLean.Constructive.Cx.pi01_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi01_prefix

/-- info: 'TDLean.Constructive.Cx.pi01X_prefix_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi01X_prefix_of_le

/-- info: 'TDLean.Constructive.Cx.mono_band_of_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_band_of_rh

/-- info: 'TDLean.Constructive.Cx.mono_iff_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_iff_gen

/-- info: 'TDLean.Constructive.Cx.mono_prefix_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_prefix_gen

/-- info: 'TDLean.Constructive.Cx.mono_prefixX_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_prefixX_gen
