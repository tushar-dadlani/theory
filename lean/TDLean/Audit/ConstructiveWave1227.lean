/-
  TDLean.Audit.ConstructiveWave1227 -- axiom guards for: DE BRUIJN (1950), Λ ≤ ½ in monotonicity form: |H_t|² is nondecreasing in (Im z)² for t ≥ ½ (dbn_mono, dbn_zero_seg); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNMono

/-! ### W1227

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbe_nsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbe_nsq

/-- info: 'TDLean.Constructive.Cx.dbe_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbe_final

/-- info: 'TDLean.Constructive.Cx.dbe_wbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbe_wbd

/-- info: 'TDLean.Constructive.Cx.dbe_qpw' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbe_qpw

/-- info: 'TDLean.Constructive.Cx.dbe_nat_pow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbe_nat_pow

/-- info: 'TDLean.Constructive.Cx.dbe_w_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbe_w_close

/-- info: 'TDLean.Constructive.Cx.dbe_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbe_shift

/-- info: 'TDLean.Constructive.Cx.dbe_q3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbe_q3

/-- info: 'TDLean.Constructive.Cx.dbe_point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbe_point

/-- info: 'TDLean.Constructive.Cx.dbe_strip_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbe_strip_q

/-- info: 'TDLean.Constructive.Cx.dbe_approx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbe_approx

/-- info: 'TDLean.Constructive.Cx.HMono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HMono

/-- info: 'TDLean.Constructive.Cx.dbn_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_mono

/-- info: 'TDLean.Constructive.Cx.dbn_zero_seg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_zero_seg
