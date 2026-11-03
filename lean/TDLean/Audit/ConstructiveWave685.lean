/-
  TDLean.Audit.ConstructiveWave685 -- axiom guards for: Turing's criterion at caller-chosen heights, K₁ = 133,
  K₀ = 849 explicit (W685).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringAt

/-! ### `Cx.zeta_logint_at` … `Cx.turing_certify_far_at`, `Cx.zHt_zero`, `Cx.turing_certify_far0` (W685)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta_logint_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_at

/-- info: 'TDLean.Constructive.Cx.side_zlow_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_zlow_at

/-- info: 'TDLean.Constructive.Cx.side_zlow_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_zlow_bd

/-- info: 'TDLean.Constructive.Cx.turing_moment_logT_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_moment_logT_at

/-- info: 'TDLean.Constructive.Cx.turing_moment_logT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_moment_logT

/-- info: 'TDLean.Constructive.Cx.turing_certify_logT_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_logT_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_dom_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dom_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_gam_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_gam_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_far_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_far_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_far

/-- info: 'TDLean.Constructive.Cx.yC_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.yC_zero

/-- info: 'TDLean.Constructive.Cx.zHt_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zHt_zero

/-- info: 'TDLean.Constructive.Cx.turing_certify_far0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_far0
