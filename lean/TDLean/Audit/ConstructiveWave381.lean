/-
  TDLean.Audit.ConstructiveWave381 -- axiom guards for: Constructive ladder -- W381: a Mertens bound gives the uniform zero-free half-plane, down to the real axis.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMertensG
import TDLean.Constructive.CxOpen

/-! ### Constructive ladder -- W381: a Mertens bound gives the uniform zero-free half-plane, down to the real axis

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mGF_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mGF_holo

/-- info: 'TDLean.Constructive.Cx.mGF_zero_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mGF_zero_right

/-- info: 'TDLean.Constructive.Cx.mertens_G_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertens_G_identity

/-- info: 'TDLean.Constructive.Cx.mertens_G_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertens_G_one

/-- info: 'TDLean.Constructive.Cx.qg_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qg_a

/-- info: 'TDLean.Constructive.Cx.mertens_G_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertens_G_low

/-- info: 'TDLean.Constructive.Cx.mertens_zfhp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertens_zfhp

/-- info: 'TDLean.Constructive.Cx.mertensHalf_zfhp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertensHalf_zfhp

/-- info: 'TDLean.Constructive.Cx.zfhpU_zfhp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfhpU_zfhp

/-- info: 'TDLean.Constructive.Cx.rhU_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhU_rh

