/-
  TDLean.Audit.ConstructiveWave1387 -- axiom guards for: W1387: the explicit formula with the arithmetic right edge and explicit errors.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl19

/-! ### W1387: the explicit formula with the arithmetic right edge and explicit errors

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.edgeBot_bdH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edgeBot_bdH

/-- info: 'TDLean.Constructive.Cx.explc_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.explc_alg

/-- info: 'TDLean.Constructive.Cx.explc_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.explc_bd

/-- info: 'TDLean.Constructive.Cx.expl_arith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expl_arith

/-- info: 'TDLean.Constructive.Cx.expl_arithO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expl_arithO

