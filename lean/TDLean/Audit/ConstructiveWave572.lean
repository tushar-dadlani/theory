/-
  TDLean.Audit.ConstructiveWave572 -- axiom guards for: W572: a kernel certificate for the phase B(t).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhaseCert
import TDLean.Constructive.CxPhaseHalf30

/-! ### W572: a kernel certificate for the phase B(t)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.log_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_lo

/-- info: 'TDLean.Constructive.Cx.lpi_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpi_lo

/-- info: 'TDLean.Constructive.Cx.lpi_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpi_hi

/-- info: 'TDLean.Constructive.Cx.atan_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.atan_near

/-- info: 'TDLean.Constructive.Cx.wl_im_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_im_log

/-- info: 'TDLean.Constructive.Cx.wl_re_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_re_log

/-- info: 'TDLean.Constructive.Cx.phase_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_box

/-- info: 'TDLean.Constructive.Cx.ph30_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ph30_ok

/-- info: 'TDLean.Constructive.Cx.phase_half30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half30

