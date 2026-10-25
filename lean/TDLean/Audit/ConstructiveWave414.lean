/-
  TDLean.Audit.ConstructiveWave414 -- axiom guards for: W414: 1/zeta << T^eps on the strip piece.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaEps

/-! ### W414: 1/zeta << T^eps on the strip piece

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.nsq_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nsq_conj

/-- info: 'TDLean.Constructive.Cx.nsq_conj_sub1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nsq_conj_sub1

/-- info: 'TDLean.Constructive.Cx.zeta1_conj_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta1_conj_eqv

/-- info: 'TDLean.Constructive.Cx.one_le_nsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_le_nsq

/-- info: 'TDLean.Constructive.Cx.mid_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mid_bound

/-- info: 'TDLean.Constructive.Cx.mq_mono_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_mono_mul

/-- info: 'TDLean.Constructive.Cx.sLo3_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sLo3_nonneg

/-- info: 'TDLean.Constructive.Cx.sLo_le_sLo3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sLo_le_sLo3

/-- info: 'TDLean.Constructive.Cx.zeta_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_eps

