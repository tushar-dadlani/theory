/-
  TDLean.Audit.ConstructiveWave226 -- axiom guards for: Constructive ladder --
  choosing a height away from finitely many roots

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPigeon

/-- info: 'TDLean.Constructive.Cx.filter_len_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.filter_len_le

/-- info: 'TDLean.Constructive.Cx.filter_len_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.filter_len_lt

/-- info: 'TDLean.Constructive.Cx.mem_filter_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mem_filter_of

/-- info: 'TDLean.Constructive.Cx.mem_of_mem_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mem_of_mem_filter

/-- info: 'TDLean.Constructive.Cx.exists_not_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exists_not_mem

/-- info: 'TDLean.Constructive.Cx.prodLin_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodLin_filter

/-- info: 'TDLean.Constructive.Cx.qround' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qround

/-- info: 'TDLean.Constructive.Cx.qround_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qround_far

/-- info: 'TDLean.Constructive.Cx.abs_seq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_seq_le

/-- info: 'TDLean.Constructive.Cx.height_pigeon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.height_pigeon
