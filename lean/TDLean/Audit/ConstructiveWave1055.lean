/-
  TDLean.Audit.ConstructiveWave1055 -- axiom guards for: readings near the line give almost nonnegative Li weights (lr_W, lr_read); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiRead

/-! ### W1055

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lr_bin_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_bin_cast

/-- info: 'TDLean.Constructive.Cx.lr_binom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_binom

/-- info: 'TDLean.Constructive.Cx.lr_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_W

/-- info: 'TDLean.Constructive.Cx.lr_re2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_re2

/-- info: 'TDLean.Constructive.Cx.lr_nsq_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_nsq_alg

/-- info: 'TDLean.Constructive.Cx.lr_nsqK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_nsqK

/-- info: 'TDLean.Constructive.Cx.lr_qmc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_qmc

/-- info: 'TDLean.Constructive.Cx.lr_mulr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_mulr

/-- info: 'TDLean.Constructive.Cx.lr_bern0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_bern0

/-- info: 'TDLean.Constructive.Cx.lr_bern' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_bern

/-- info: 'TDLean.Constructive.Cx.lr_sq_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_sq_ge

/-- info: 'TDLean.Constructive.Cx.lrd_q1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lrd_q1

/-- info: 'TDLean.Constructive.Cx.lr_q2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_q2

/-- info: 'TDLean.Constructive.Cx.lr_hu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_hu

/-- info: 'TDLean.Constructive.Cx.lr_NK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_NK

/-- info: 'TDLean.Constructive.Cx.lr_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_fin

/-- info: 'TDLean.Constructive.Cx.lr_ht' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_ht

/-- info: 'TDLean.Constructive.Cx.lr_read' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lr_read
