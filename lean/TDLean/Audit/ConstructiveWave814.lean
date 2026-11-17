/-
  TDLean.Audit.ConstructiveWave814 -- axiom guards for: completeness of the zero certificates and the Σ⁰₁ form of the lower cut of Θ (zcert_complete, zcut_sigma01, rh_iff_zcert); follow-up 6e (d)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZCertComp

/-! ### W814

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zc_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_start

/-- info: 'TDLean.Constructive.Cx.zc_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_init

/-- info: 'TDLean.Constructive.Cx.zc_ub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_ub

/-- info: 'TDLean.Constructive.Cx.zc_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_lb

/-- info: 'TDLean.Constructive.Cx.zc_inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_inner

/-- info: 'TDLean.Constructive.Cx.zc_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_back

/-- info: 'TDLean.Constructive.Cx.zcert_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcert_of

/-- info: 'TDLean.Constructive.Cx.zcert_ofE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcert_ofE

/-- info: 'TDLean.Constructive.Cx.zc_npos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_npos

/-- info: 'TDLean.Constructive.Cx.zcert_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcert_complete

/-- info: 'TDLean.Constructive.Cx.zcut_sigma01' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcut_sigma01

/-- info: 'TDLean.Constructive.Cx.rh_iff_zcert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_zcert
