/-
  TDLean.Audit.ConstructiveWave729 -- axiom guards for: a Poisson circle away from the roots (W729).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRadPig

/-! ### W729

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.isqrt_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isqrt_zero

/-- info: 'TDLean.Constructive.Cx.vQ_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vQ_up

/-- info: 'TDLean.Constructive.Cx.vQ_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vQ_lo

/-- info: 'TDLean.Constructive.Cx.ns_le_vQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_le_vQ

/-- info: 'TDLean.Constructive.Cx.ns_ge_vQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_ge_vQ

/-- info: 'TDLean.Constructive.Cx.rad_pig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rad_pig

/-- info: 'TDLean.Constructive.Cx.inR_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inR_le

/-- info: 'TDLean.Constructive.Cx.inR_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inR_ge

/-- info: 'TDLean.Constructive.Cx.rcl_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rcl_prod

/-- info: 'TDLean.Constructive.Cx.mem_rLi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mem_rLi

/-- info: 'TDLean.Constructive.Cx.mem_rLo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mem_rLo

/-- info: 'TDLean.Constructive.Cx.mem_rLf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mem_rLf

/-- info: 'TDLean.Constructive.Cx.mem_blI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mem_blI

/-- info: 'TDLean.Constructive.Cx.mem_invL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mem_invL

/-- info: 'TDLean.Constructive.Cx.normSq_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_conj

/-- info: 'TDLean.Constructive.Cx.normSq_samp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_samp

/-- info: 'TDLean.Constructive.Cx.blI_samp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blI_samp

/-- info: 'TDLean.Constructive.Cx.invL_samp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invL_samp
