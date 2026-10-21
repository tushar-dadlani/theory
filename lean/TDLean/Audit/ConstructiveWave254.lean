/-
  TDLean.Audit.ConstructiveWave254 -- axiom guards for: Constructive ladder --
  a Mertens bound gives a zero-free half-plane

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMertensZero

/-- info: 'TDLean.Constructive.Cx.rr_end2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rr_end2

/-- info: 'TDLean.Constructive.Cx.rr_two0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rr_two0

/-- info: 'TDLean.Constructive.Cx.hPth_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hPth_step

/-- info: 'TDLean.Constructive.Cx.box_ME' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_ME

/-- info: 'TDLean.Constructive.Cx.path_goodM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.path_goodM

/-- info: 'TDLean.Constructive.Cx.q_L8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_L8

/-- info: 'TDLean.Constructive.Cx.cJM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cJM

/-- info: 'TDLean.Constructive.Cx.cKM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cKM

/-- info: 'TDLean.Constructive.Cx.c0M' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c0M

/-- info: 'TDLean.Constructive.Cx.cId2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cId2

/-- info: 'TDLean.Constructive.Cx.cδw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cδw

/-- info: 'TDLean.Constructive.Cx.start_zeroM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.start_zeroM

/-- info: 'TDLean.Constructive.Cx.mE_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mE_of

/-- info: 'TDLean.Constructive.Cx.mertens_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertens_identity

/-- info: 'TDLean.Constructive.Cx.mertens_zeta_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertens_zeta_one

/-- info: 'TDLean.Constructive.Cx.mertens_zeta_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mertens_zeta_low
