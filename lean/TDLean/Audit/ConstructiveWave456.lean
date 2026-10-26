/-
  TDLean.Audit.ConstructiveWave456 -- axiom guards for: W456 (Hardy G6c): the difference operator.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDelta

/-! ### W456 (Hardy G6c): the difference operator

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dltN_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltN_close

/-- info: 'TDLean.Constructive.Cx.dltN_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltN_bd

/-- info: 'TDLean.Constructive.Cx.dltN_eigen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltN_eigen

/-- info: 'TDLean.Constructive.Cx.dltN_wJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltN_wJ

/-- info: 'TDLean.Constructive.Cx.euler_kill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.euler_kill

/-- info: 'TDLean.Constructive.Cx.dltN_HJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltN_HJ

