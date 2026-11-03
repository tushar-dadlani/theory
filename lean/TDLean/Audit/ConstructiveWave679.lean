/-
  TDLean.Audit.ConstructiveWave679 -- axiom guards for: the Jensen samples bounded by the functional equation,
  lg X ≤ 4L + 23, and K₁ = 165, K₀ = 1311 (W679).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLogJ

/-! ### `Cx.zsamp_bd`, `Cx.zmodel_up_s`, `Cx.lg_zXs`, `Cx.zKJ_spec`, `Cx.zeta_logint_logJ` (W679)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zsamp_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsamp_bd

/-- info: 'TDLean.Constructive.Cx.zmodel_up_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zmodel_up_s

/-- info: 'TDLean.Constructive.Cx.zjensen_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zjensen_pt

/-- info: 'TDLean.Constructive.Cx.XL_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XL_le

/-- info: 'TDLean.Constructive.Cx.zXm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zXm_le

/-- info: 'TDLean.Constructive.Cx.lg_zXs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_zXs

/-- info: 'TDLean.Constructive.Cx.hk_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hk_small

/-- info: 'TDLean.Constructive.Cx.zKJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKJ_spec

/-- info: 'TDLean.Constructive.Cx.zeta_logint_logJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_logJ
