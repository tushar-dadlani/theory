/-
  TDLean.Audit.ConstructiveWave547 -- axiom guards for: W547: the counting inequality for sliding windows of an integral (Selberg C5).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCountMain

/-! ### W547: the counting inequality for sliding windows of an integral (Selberg C5)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.win_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.win_re

/-- info: 'TDLean.Constructive.Cx.cell_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cell_nonneg

/-- info: 'TDLean.Constructive.Cx.win_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.win_len

/-- info: 'TDLean.Constructive.Cx.len_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_le

/-- info: 'TDLean.Constructive.Cx.sum_a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_a

/-- info: 'TDLean.Constructive.Cx.sum_A' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_A

/-- info: 'TDLean.Constructive.Cx.sum_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_b

/-- info: 'TDLean.Constructive.Cx.count_ineq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.count_ineq

