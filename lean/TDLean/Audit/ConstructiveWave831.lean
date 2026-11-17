/-
  TDLean.Audit.ConstructiveWave831 -- axiom guards for: monotonicity from a level σ: MonoFrom, monoFrom_nozero; Move 8

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQuasiMono

/-! ### W831

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.MonoFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.MonoFrom

/-- info: 'TDLean.Constructive.Cx.qm_half_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qm_half_le

/-- info: 'TDLean.Constructive.Cx.monoFrom_half_of_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoFrom_half_of_mono

/-- info: 'TDLean.Constructive.Cx.mono_zero_left_Q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_zero_left_Q

/-- info: 'TDLean.Constructive.Cx.mono_seg_Q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_seg_Q

/-- info: 'TDLean.Constructive.Cx.mono_chain_Q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_chain_Q

/-- info: 'TDLean.Constructive.Cx.monoFrom_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoFrom_nozero
