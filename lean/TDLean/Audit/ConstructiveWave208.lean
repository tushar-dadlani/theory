/-
  TDLean.Audit.ConstructiveWave208 -- axiom guards for: Constructive ladder --
  Euler-Maclaurin term identities

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMTermAlg

/-- info: 'TDLean.Constructive.Cx.emt_lhs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_lhs

/-- info: 'TDLean.Constructive.Cx.emt_rhs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_rhs

/-- info: 'TDLean.Constructive.Cx.emt_p0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_p0

/-- info: 'TDLean.Constructive.Cx.emt_p1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_p1

/-- info: 'TDLean.Constructive.Cx.emt_dist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_dist

/-- info: 'TDLean.Constructive.Cx.emt_ct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_ct

/-- info: 'TDLean.Constructive.Cx.emt_xp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_xp

/-- info: 'TDLean.Constructive.Cx.emt_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_w

/-- info: 'TDLean.Constructive.Cx.emt_w1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_w1

/-- info: 'TDLean.Constructive.Cx.emt_b1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_b1

/-- info: 'TDLean.Constructive.Cx.emt_b2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_b2

/-- info: 'TDLean.Constructive.Cx.emt_b3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_b3

/-- info: 'TDLean.Constructive.Cx.emt_b4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_b4

/-- info: 'TDLean.Constructive.Cx.emt_b5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_b5

/-- info: 'TDLean.Constructive.Cx.emt_s11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_s11

/-- info: 'TDLean.Constructive.Cx.emt_hn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emt_hn
