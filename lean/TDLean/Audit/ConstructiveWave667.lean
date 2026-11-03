/-
  TDLean.Audit.ConstructiveWave667 -- axiom guards for: the disc geometry R₁ = 11/4, ρ = 7/4, θ = 5/6 of the Jensen route,
  K_J = 1553 + 9 lg lg c (W667).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLogJ

/-! ### `Cx.hB_okJ`, `Cx.hlam_okJ`, `Cx.hk_okJ`, `Cx.zetaE_bitsG3`, `K_J = 1553 + 9 lg lg c` (W667)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hB_okJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hB_okJ

/-- info: 'TDLean.Constructive.Cx.hlam_okJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hlam_okJ

/-- info: 'TDLean.Constructive.Cx.hk_okJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hk_okJ

/-- info: 'TDLean.Constructive.Cx.norm_R1ω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_R1ω

/-- info: 'TDLean.Constructive.Cx.zetaE_bitsG3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaE_bitsG3

/-- info: 'TDLean.Constructive.Cx.zmodel_up_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zmodel_up_s

/-- info: 'TDLean.Constructive.Cx.zjensen_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zjensen_pt

/-- info: 'TDLean.Constructive.Cx.zeta_int_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_int_lo

/-- info: 'TDLean.Constructive.Cx.zXs0_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zXs0_le

/-- info: 'TDLean.Constructive.Cx.zKJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKJ_spec

/-- info: 'TDLean.Constructive.Cx.zeta_logint_logJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_logJ
