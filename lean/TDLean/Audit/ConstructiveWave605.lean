/-
  TDLean.Audit.ConstructiveWave605 -- axiom guards for: The exact first moment of the zeros (W605).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMomentExact

/-! ### The exact first moment of the zeros (W605)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.c2pi_succ_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c2pi_succ_alg

/-- info: 'TDLean.Constructive.Cx.wind1_iter2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind1_iter2

/-- info: 'TDLean.Constructive.Cx.wind1_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind1_mod

/-- info: 'TDLean.Constructive.Cx.cancel_left_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cancel_left_alg

/-- info: 'TDLean.Constructive.Cx.db_bigSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db_bigSq

/-- info: 'TDLean.Constructive.Cx.wind1_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind1_exact

