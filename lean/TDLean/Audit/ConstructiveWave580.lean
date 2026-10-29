/-
  TDLean.Audit.ConstructiveWave580 -- axiom guards for: Constructive W580: iterating the division, n apart zeros give winding number at least n.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWindIter

/-! ### Constructive W580: iterating the division, n apart zeros give winding number at least n

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zero_of_mul_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_of_mul_apart

/-- info: 'TDLean.Constructive.Cx.bigSq_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bigSq_sub

/-- info: 'TDLean.Constructive.Cx.bigSq_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bigSq_in

/-- info: 'TDLean.Constructive.Cx.bigSq_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bigSq_bd

/-- info: 'TDLean.Constructive.Cx.hin_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hin_sq

/-- info: 'TDLean.Constructive.Cx.c2pi_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c2pi_succ

/-- info: 'TDLean.Constructive.Cx.wind_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind_ge

