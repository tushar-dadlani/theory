/-
  TDLean.Audit.ConstructiveWave687 -- axiom guards for: the Jensen count at 13 bits per 10 roots, K₁ = 115,
  K₀ = 729 (W687).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringDec

/-! ### `Cx.jensen_blk`, `Cx.zB0_hB`, `Cx.zB0_le13`, `Cx.zKJ_spec115`, `Cx.turing_certify_dec0` (W687)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jensen_blk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jensen_blk

/-- info: 'TDLean.Constructive.Cx.zB0_hB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zB0_hB

/-- info: 'TDLean.Constructive.Cx.zB0_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zB0_le

/-- info: 'TDLean.Constructive.Cx.zB0_le13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zB0_le13

/-- info: 'TDLean.Constructive.Cx.kj_small115' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kj_small115

/-- info: 'TDLean.Constructive.Cx.zKJ_spec115' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKJ_spec115

/-- info: 'TDLean.Constructive.Cx.zeta_logint_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_at

/-- info: 'TDLean.Constructive.Cx.side_zlow_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_zlow_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_far_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_far_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_far0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_far0

/-- info: 'TDLean.Constructive.Cx.turing_certify_dec0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dec0
