/-
  TDLean.Audit.ConstructiveWave636 -- axiom guards for: Turing's bound in moment form, instantiated (W636).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringInst

/-! ### Turing's bound in moment form, instantiated (W636)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.q_neg_lt0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_neg_lt0

/-- info: 'TDLean.Constructive.Cx.q_neg_lt_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_neg_lt_self

/-- info: 'TDLean.Constructive.Cx.q_neg_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_neg_add

/-- info: 'TDLean.Constructive.Cx.rLow_bd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rLow_bd

/-- info: 'TDLean.Constructive.Cx.turing_moment_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_moment_inst
