/-
  TDLean.Audit.ConstructiveWave420 -- axiom guards for: W420: RH => M(x) = O(x^(1/2+eps)), MertensHalf <=> RH.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHMertensHalf

/-! ### W420: RH => M(x) = O(x^(1/2+eps)), MertensHalf <=> RH

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zfhpU_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfhpU_mono

/-- info: 'TDLean.Constructive.Cx.mb_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mb_mono

/-- info: 'TDLean.Constructive.Cx.small3_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.small3_eqv

/-- info: 'TDLean.Constructive.Cx.q_d18' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_d18

/-- info: 'TDLean.Constructive.Cx.sLo3_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sLo3_ge

/-- info: 'TDLean.Constructive.Cx.zfh_mertens' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfh_mertens

/-- info: 'TDLean.Constructive.Cx.rhU_zfhpU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhU_zfhpU

/-- info: 'TDLean.Constructive.Cx.rh_mertensHalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_mertensHalf

/-- info: 'TDLean.Constructive.Cx.mertensHalf_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertensHalf_iff

