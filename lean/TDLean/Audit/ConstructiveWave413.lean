/-
  TDLean.Audit.ConstructiveWave413 -- axiom guards for: W413: 1/zeta << T^eps above height 3.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThreeEps

/-! ### W413: 1/zeta << T^eps above height 3

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.absorb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.absorb

/-- info: 'TDLean.Constructive.Cx.gap_E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gap_E

/-- info: 'TDLean.Constructive.Cx.Y_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Y_pow

/-- info: 'TDLean.Constructive.Cx.kc_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kc_bits

/-- info: 'TDLean.Constructive.Cx.cTe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cTe

/-- info: 'TDLean.Constructive.Cx.t_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.t_log

/-- info: 'TDLean.Constructive.Cx.βT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.βT

/-- info: 'TDLean.Constructive.Cx.eps_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eps_bits

/-- info: 'TDLean.Constructive.Cx.exp_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_bits

/-- info: 'TDLean.Constructive.Cx.zeta_eps_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_eps_upper

