/-
  TDLean.Audit.PureRealWave465 -- axiom guards for: PureReal H365 (CZCertPig308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CZCertPig308

/-! ### PureReal H365 (CZCertPig308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.cs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cs

/-- info: 'TDLean.PureReal.C.cand' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cand

/-- info: 'TDLean.PureReal.C.cNear' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cNear

/-- info: 'TDLean.PureReal.C.cn_bounds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cn_bounds

/-- info: 'TDLean.PureReal.C.cs_gap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cs_gap

/-- info: 'TDLean.PureReal.C.cs_big' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cs_big

/-- info: 'TDLean.PureReal.C.cn_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cn_unique

/-- info: 'TDLean.PureReal.C.zzp_re2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zzp_re2

/-- info: 'TDLean.PureReal.C.cn_far' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cn_far

/-- info: 'TDLean.PureReal.C.hur_cand' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hur_cand
