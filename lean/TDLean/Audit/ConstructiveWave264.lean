/-
  TDLean.Audit.ConstructiveWave264 -- axiom guards for: Constructive ladder --
  a large coefficient forces a large value nearby, found by search

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFdPoint

/-- info: 'TDLean.Constructive.Cx.two_mul_half' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_mul_half

/-- info: 'TDLean.Constructive.Cx.geom_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geom_tail

/-- info: 'TDLean.Constructive.Cx.pow_kη_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_kη_alg

/-- info: 'TDLean.Constructive.Cx.norm_kN_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_kN_le

/-- info: 'TDLean.Constructive.Cx.tail_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_term

/-- info: 'TDLean.Constructive.Cx.tail_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_sum

/-- info: 'TDLean.Constructive.Cx.split4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.split4_alg

/-- info: 'TDLean.Constructive.Cx.split_rep_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.split_rep_alg

/-- info: 'TDLean.Constructive.Cx.fd_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd_main

/-- info: 'TDLean.Constructive.Cx.fdIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdIdx

/-- info: 'TDLean.Constructive.Cx.inv_contra3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_contra3

/-- info: 'TDLean.Constructive.Cx.pow2_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow2_inv

/-- info: 'TDLean.Constructive.Cx.fd_search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd_search
