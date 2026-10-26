/-
  TDLean.Audit.ConstructiveWave427 -- axiom guards for: W427: difference series with coefficients of polynomial size.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGenSer

/-! ### W427: difference series with coefficients of polynomial size

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dcT_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dcT_bound

/-- info: 'TDLean.Constructive.Cx.dcT_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dcT_dbound

/-- info: 'TDLean.Constructive.Cx.dcSer_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dcSer_resp

/-- info: 'TDLean.Constructive.Cx.dcD_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dcD_dbound

/-- info: 'TDLean.Constructive.Cx.dcT_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dcT_rem

/-- info: 'TDLean.Constructive.Cx.dcSer_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dcSer_hasDeriv

/-- info: 'TDLean.Constructive.Cx.dcSer_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dcSer_holo

