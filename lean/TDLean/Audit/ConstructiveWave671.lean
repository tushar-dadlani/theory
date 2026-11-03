/-
  TDLean.Audit.ConstructiveWave671 -- axiom guards for: L₁ with (49/16)^B ≤ 2^{⌈13B/8⌉}, λ₀ from e ≥ 2718/1000
  (2^{20} ≤ e^{14}), K_J = 513 (W671).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLogJ

/-! ### `Cx.pow49_le`, `Cx.exp1_ge`, `Cx.pow2_20_le`, `K_J = 513` (W671)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pow49_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow49_le

/-- info: 'TDLean.Constructive.Cx.exp1_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp1_ge

/-- info: 'TDLean.Constructive.Cx.exp7_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp7_ge

/-- info: 'TDLean.Constructive.Cx.pow2_20_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow2_20_le

/-- info: 'TDLean.Constructive.Cx.hP_ok20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hP_ok20

/-- info: 'TDLean.Constructive.Cx.zL_hN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zL_hN

/-- info: 'TDLean.Constructive.Cx.zjensen_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zjensen_pt

/-- info: 'TDLean.Constructive.Cx.zKJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKJ_spec

/-- info: 'TDLean.Constructive.Cx.zeta_logint_logJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_logJ
