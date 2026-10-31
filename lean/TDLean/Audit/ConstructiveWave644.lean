/-
  TDLean.Audit.ConstructiveWave644 -- axiom guards for: the moment sandwich without a zero list (W644).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMomSand

/-! ### The moment sandwich without a zero list (W644)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wdiff_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wdiff_alg

/-- info: 'TDLean.Constructive.Cx.wdiff_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wdiff_bd

/-- info: 'TDLean.Constructive.Cx.re_close_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_close_lo

/-- info: 'TDLean.Constructive.Cx.re_close_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_close_hi

/-- info: 'TDLean.Constructive.Cx.q_sand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_sand

/-- info: 'TDLean.Constructive.Cx.q_geo1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_geo1

/-- info: 'TDLean.Constructive.Cx.q_geo2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_geo2

/-- info: 'TDLean.Constructive.Cx.q_geo3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_geo3

/-- info: 'TDLean.Constructive.Cx.near_tri' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_tri

/-- info: 'TDLean.Constructive.Cx.mom_sand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_sand
