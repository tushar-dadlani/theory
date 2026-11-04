/-
  TDLean.Audit.ConstructiveWave721 -- axiom guards for: sharp Turing sides 4, log(1 - v) on the Euclidean disc (W721).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogPolyE

/-! ### W721

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pow_DB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_DB

/-- info: 'TDLean.Constructive.Cx.pow_hasDB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_hasDB

/-- info: 'TDLean.Constructive.Cx.lS_hasDB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lS_hasDB

/-- info: 'TDLean.Constructive.Cx.pw_dbl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_dbl

/-- info: 'TDLean.Constructive.Cx.lS_DB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lS_DB

/-- info: 'TDLean.Constructive.Cx.lSd_DB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lSd_DB

/-- info: 'TDLean.Constructive.Cx.lPhi_hasDB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lPhi_hasDB

/-- info: 'TDLean.Constructive.Cx.hasDerivOn_of_DB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hasDerivOn_of_DB

/-- info: 'TDLean.Constructive.Cx.re_le_of_ns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_le_of_ns

/-- info: 'TDLean.Constructive.Cx.re_pow_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_pow_le

/-- info: 'TDLean.Constructive.Cx.reS_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.reS_le

/-- info: 'TDLean.Constructive.Cx.lPhiE_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lPhiE_err
