/-
  TDLean.Audit.ConstructiveWave252 -- axiom guards for: Constructive ladder --
  the Mertens series is holomorphic

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMertensHolo

/-- info: 'TDLean.Constructive.Cx.mertens_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertens_conv

/-- info: 'TDLean.Constructive.Cx.cfac_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cfac_alg

/-- info: 'TDLean.Constructive.Cx.mdom_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mdom_re

/-- info: 'TDLean.Constructive.Cx.vD_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vD_dbound

/-- info: 'TDLean.Constructive.Cx.vT_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vT_rem

/-- info: 'TDLean.Constructive.Cx.mSer_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mSer_hasDeriv

/-- info: 'TDLean.Constructive.Cx.sF_mSer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sF_mSer
