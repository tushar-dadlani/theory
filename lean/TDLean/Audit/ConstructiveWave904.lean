/-
  TDLean.Audit.ConstructiveWave904 -- axiom guards for: the geometric tail of the digamma closed form (wG_near, gR_in); Move 10, stage D

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiGTail

/-! ### W904

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qp7' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qp7

/-- info: 'TDLean.Constructive.Cx.qp7_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qp7_nn

/-- info: 'TDLean.Constructive.Cx.em2_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.em2_le

/-- info: 'TDLean.Constructive.Cx.e1_geo0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e1_geo0

/-- info: 'TDLean.Constructive.Cx.e1_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e1_eq

/-- info: 'TDLean.Constructive.Cx.e1_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e1_geo

/-- info: 'TDLean.Constructive.Cx.e21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e21

/-- info: 'TDLean.Constructive.Cx.wD_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wD_geo

/-- info: 'TDLean.Constructive.Cx.hq2_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hq2_anti

/-- info: 'TDLean.Constructive.Cx.gcT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gcT

/-- info: 'TDLean.Constructive.Cx.wf4_tb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf4_tb

/-- info: 'TDLean.Constructive.Cx.tsQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsQ

/-- info: 'TDLean.Constructive.Cx.tsQ_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsQ_eq

/-- info: 'TDLean.Constructive.Cx.tsQ_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsQ_le

/-- info: 'TDLean.Constructive.Cx.tail_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_norm

/-- info: 'TDLean.Constructive.Cx.dlim_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dlim_tail

/-- info: 'TDLean.Constructive.Cx.gk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gk

/-- info: 'TDLean.Constructive.Cx.gRs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gRs

/-- info: 'TDLean.Constructive.Cx.dsum_re4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_re4

/-- info: 'TDLean.Constructive.Cx.wG_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wG_near

/-- info: 'TDLean.Constructive.Cx.gy1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gy1

/-- info: 'TDLean.Constructive.Cx.gy2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gy2

/-- info: 'TDLean.Constructive.Cx.glo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.glo

/-- info: 'TDLean.Constructive.Cx.ghi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ghi

/-- info: 'TDLean.Constructive.Cx.gok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gok

/-- info: 'TDLean.Constructive.Cx.gchkA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gchkA

/-- info: 'TDLean.Constructive.Cx.e1_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e1_y

/-- info: 'TDLean.Constructive.Cx.e2_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e2_y

/-- info: 'TDLean.Constructive.Cx.gqA_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gqA_alg

/-- info: 'TDLean.Constructive.Cx.gok_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gok_spec

/-- info: 'TDLean.Constructive.Cx.tq_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tq_succ

/-- info: 'TDLean.Constructive.Cx.gR_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gR_in
