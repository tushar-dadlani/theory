/-
  TDLean.Audit.ConstructiveWave1345 -- axiom guards for: W1345: Half-line integrands at scale 1/N.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLMellin2

/-! ### W1345: Half-line integrands at scale 1/N

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.shexp_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shexp_alg

/-- info: 'TDLean.Constructive.Cx.shexp_alg0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shexp_alg0

/-- info: 'TDLean.Constructive.Cx.shexp_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shexp_lin

/-- info: 'TDLean.Constructive.Cx.shexp_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shexp_bound

/-- info: 'TDLean.Constructive.Cx.hT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hT

/-- info: 'TDLean.Constructive.Cx.hK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hK

/-- info: 'TDLean.Constructive.Cx.Lm_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lm_ge

/-- info: 'TDLean.Constructive.Cx.hT_rpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hT_rpb

/-- info: 'TDLean.Constructive.Cx.hTω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hTω

/-- info: 'TDLean.Constructive.Cx.hT_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hT_locuc

/-- info: 'TDLean.Constructive.Cx.Hv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hv

/-- info: 'TDLean.Constructive.Cx.Hv_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hv_locuc

/-- info: 'TDLean.Constructive.Cx.Hv_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hv_rdecay

/-- info: 'TDLean.Constructive.Cx.Iv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Iv

/-- info: 'TDLean.Constructive.Cx.Iv_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Iv_congr

