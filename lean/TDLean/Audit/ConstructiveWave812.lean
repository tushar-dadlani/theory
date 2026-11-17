/-
  TDLean.Audit.ConstructiveWave812 -- axiom guards for: a finite pigeonhole and a candidate far from every near root of a Hurwitz model (pig_kill, hur_cand); follow-up 6e (d)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZCertPig

/-! ### W812

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.flt_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.flt_mem

/-- info: 'TDLean.Constructive.Cx.flt_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.flt_len

/-- info: 'TDLean.Constructive.Cx.flt_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.flt_lt

/-- info: 'TDLean.Constructive.Cx.pig_kill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pig_kill

/-- info: 'TDLean.Constructive.Cx.cs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cs

/-- info: 'TDLean.Constructive.Cx.cand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cand

/-- info: 'TDLean.Constructive.Cx.cNear' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cNear

/-- info: 'TDLean.Constructive.Cx.cn_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cn_bounds

/-- info: 'TDLean.Constructive.Cx.cs_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cs_gap

/-- info: 'TDLean.Constructive.Cx.cs_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cs_big

/-- info: 'TDLean.Constructive.Cx.cn_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cn_unique

/-- info: 'TDLean.Constructive.Cx.cn_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cn_far

/-- info: 'TDLean.Constructive.Cx.hur_cand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hur_cand
