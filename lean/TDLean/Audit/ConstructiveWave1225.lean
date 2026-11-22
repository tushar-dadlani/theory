/-
  TDLean.Audit.ConstructiveWave1225 -- axiom guards for: the outer factor is close to a constant; the scaled inner model approximates H_0 (dbo_outer, dbo_approx); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNOuter

/-! ### W1225

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbo_wu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbo_wu

/-- info: 'TDLean.Constructive.Cx.dbo_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbo_step

/-- info: 'TDLean.Constructive.Cx.dbo_q_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbo_q_mono

/-- info: 'TDLean.Constructive.Cx.dbo_outer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbo_outer

/-- info: 'TDLean.Constructive.Cx.dbo_zz_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbo_zz_norm

/-- info: 'TDLean.Constructive.Cx.dbo_P_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbo_P_bd

/-- info: 'TDLean.Constructive.Cx.dbo_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbo_alg

/-- info: 'TDLean.Constructive.Cx.dbo_len_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbo_len_le

/-- info: 'TDLean.Constructive.Cx.dbo_approx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbo_approx
