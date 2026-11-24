/-
  TDLean.Audit.ConstructiveWave1349 -- axiom guards for: W1349: Lambda(s,chi) is entire.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLMellin6

/-! ### W1349: Lambda(s,chi) is entire

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Hv_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hv_congr

/-- info: 'TDLean.Constructive.Cx.Hv_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hv_shift

/-- info: 'TDLean.Constructive.Cx.Hv_weight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hv_weight

/-- info: 'TDLean.Constructive.Cx.hvK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hvK

/-- info: 'TDLean.Constructive.Cx.Hv_wdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hv_wdecay

/-- info: 'TDLean.Constructive.Cx.Hv_d_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hv_d_bd

/-- info: 'TDLean.Constructive.Cx.Hv_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hv_rem

/-- info: 'TDLean.Constructive.Cx.HV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HV

/-- info: 'TDLean.Constructive.Cx.HV_bd0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HV_bd0

/-- info: 'TDLean.Constructive.Cx.hvP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hvP

/-- info: 'TDLean.Constructive.Cx.hvPd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hvPd

/-- info: 'TDLean.Constructive.Cx.hvP_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hvP_bound

/-- info: 'TDLean.Constructive.Cx.hvPd_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hvPd_bound

/-- info: 'TDLean.Constructive.Cx.hvP_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hvP_rem

/-- info: 'TDLean.Constructive.Cx.Ivω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ivω

/-- info: 'TDLean.Constructive.Cx.IvP_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvP_hasDeriv

/-- info: 'TDLean.Constructive.Cx.IvC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvC

/-- info: 'TDLean.Constructive.Cx.IvC'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvC'

/-- info: 'TDLean.Constructive.Cx.IvC_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvC_respects

/-- info: 'TDLean.Constructive.Cx.IvC_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvC_hasDeriv

/-- info: 'TDLean.Constructive.Cx.IvB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvB

/-- info: 'TDLean.Constructive.Cx.IvB'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvB'

/-- info: 'TDLean.Constructive.Cx.IvC_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvC_bd

/-- info: 'TDLean.Constructive.Cx.IvC'_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvC'_bd

/-- info: 'TDLean.Constructive.Cx.IvC_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvC_holo

/-- info: 'TDLean.Constructive.Cx.IvC_refl_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvC_refl_holo

/-- info: 'TDLean.Constructive.Cx.LamChi_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamChi_holo

