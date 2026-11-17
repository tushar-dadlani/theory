/-
  TDLean.Audit.ConstructiveWave862 -- axiom guards for: the prime sum on the right edge: ∫ tfW·(−ζ′/ζ) = Σ_{n≤7} π·Λ(n)·g(log n)/√n (prime_sum, wPrimeT); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilPrimeSum

/-! ### W862

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.e2_le8'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e2_le8'

/-- info: 'TDLean.Constructive.Cx.CW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CW

/-- info: 'TDLean.Constructive.Cx.tfW_rE_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tfW_rE_bd

/-- info: 'TDLean.Constructive.Cx.wpF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpF

/-- info: 'TDLean.Constructive.Cx.zh_rE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zh_rE

/-- info: 'TDLean.Constructive.Cx.wpF_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpF_lam

/-- info: 'TDLean.Constructive.Cx.wpF_tpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpF_tpb

/-- info: 'TDLean.Constructive.Cx.wpF_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpF_loc

/-- info: 'TDLean.Constructive.Cx.wpF_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpF_sum

/-- info: 'TDLean.Constructive.Cx.wPrimeT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPrimeT

/-- info: 'TDLean.Constructive.Cx.ofR_mulc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_mulc

/-- info: 'TDLean.Constructive.Cx.wP_val_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wP_val_gen

/-- info: 'TDLean.Constructive.Cx.wP_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wP_val

/-- info: 'TDLean.Constructive.Cx.gSpl_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gSpl_big

/-- info: 'TDLean.Constructive.Cx.dLim_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_fin

/-- info: 'TDLean.Constructive.Cx.prime_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prime_sum
