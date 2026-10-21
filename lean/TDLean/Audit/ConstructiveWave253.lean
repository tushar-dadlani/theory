/-
  TDLean.Audit.ConstructiveWave253 -- axiom guards for: Constructive ladder --
  F = zeta_C V - 1 is holomorphic and vanishes on Re s > 1

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMertensId

/-- info: 'TDLean.Constructive.Cx.mE_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mE_respects

/-- info: 'TDLean.Constructive.Cx.mE_cdom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mE_cdom

/-- info: 'TDLean.Constructive.Cx.mSer_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mSer_resp

/-- info: 'TDLean.Constructive.Cx.mF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mF

/-- info: 'TDLean.Constructive.Cx.mF_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mF_resp

/-- info: 'TDLean.Constructive.Cx.zetaC_holoE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_holoE

/-- info: 'TDLean.Constructive.Cx.mSer_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mSer_holo

/-- info: 'TDLean.Constructive.Cx.mF_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mF_holo

/-- info: 'TDLean.Constructive.Cx.mF_zero_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mF_zero_right

/-- info: 'TDLean.Constructive.Cx.mF_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mF_one
