/-
  TDLean.Audit.ConstructiveWave233 -- axiom guards for: Constructive ladder --
  the combinatorics of averaging over heights

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxAvgNat

/-- info: 'TDLean.Constructive.Cx.fd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd

/-- info: 'TDLean.Constructive.Cx.prange' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prange

/-- info: 'TDLean.Constructive.Cx.prange_first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prange_first

/-- info: 'TDLean.Constructive.Cx.gHalf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHalf

/-- info: 'TDLean.Constructive.Cx.fd_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd_pos

/-- info: 'TDLean.Constructive.Cx.prange_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prange_ge

/-- info: 'TDLean.Constructive.Cx.gHalf_fact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHalf_fact

/-- info: 'TDLean.Constructive.Cx.lprod' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lprod

/-- info: 'TDLean.Constructive.Cx.lprod_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lprod_filter

/-- info: 'TDLean.Constructive.Cx.exists_pow_ge_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exists_pow_ge_prod

/-- info: 'TDLean.Constructive.Cx.lprod_le_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lprod_le_pow

/-- info: 'TDLean.Constructive.Cx.cprod' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cprod

/-- info: 'TDLean.Constructive.Cx.cprod_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cprod_cons

/-- info: 'TDLean.Constructive.Cx.lprod_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lprod_mul

/-- info: 'TDLean.Constructive.Cx.lprod_range' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lprod_range

/-- info: 'TDLean.Constructive.Cx.lprod_cprod_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lprod_cprod_ge

/-- info: 'TDLean.Constructive.Cx.inL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inL

/-- info: 'TDLean.Constructive.Cx.inL_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inL_false

/-- info: 'TDLean.Constructive.Cx.len_filter_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_filter_or

/-- info: 'TDLean.Constructive.Cx.filter_nil_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.filter_nil_of

/-- info: 'TDLean.Constructive.Cx.range_eq_filter_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.range_eq_filter_len

/-- info: 'TDLean.Constructive.Cx.excl_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.excl_len

/-- info: 'TDLean.Constructive.Cx.len_filter_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_filter_part

/-- info: 'TDLean.Constructive.Cx.nat_avg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nat_avg
