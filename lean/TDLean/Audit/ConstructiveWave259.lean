/-
  TDLean.Audit.ConstructiveWave259 -- axiom guards for: Constructive ladder --
  a sign change of Hardy's Z gives points of the critical line where zeta is arbitrarily small

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiIVT

/-- info: 'TDLean.Constructive.Cx.abs_half_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_half_le

/-- info: 'TDLean.Constructive.Cx.wLine_sub_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wLine_sub_le

/-- info: 'TDLean.Constructive.Cx.wLine_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wLine_ball

/-- info: 'TDLean.Constructive.Cx.RXi_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi_uc

/-- info: 'TDLean.Constructive.Cx.lowP_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowP_S

/-- info: 'TDLean.Constructive.Cx.RXi_HZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi_HZ

/-- info: 'TDLean.Constructive.Cx.inv_sq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_sq_le

/-- info: 'TDLean.Constructive.Cx.sq_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_small

/-- info: 'TDLean.Constructive.Cx.qK' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qK

/-- info: 'TDLean.Constructive.Cx.small_of_xi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.small_of_xi

/-- info: 'TDLean.Constructive.Cx.absQ_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.absQ_le

/-- info: 'TDLean.Constructive.Cx.RXi_nonpos_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi_nonpos_of

/-- info: 'TDLean.Constructive.Cx.RXi_nonneg_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi_nonneg_of

/-- info: 'TDLean.Constructive.Cx.zPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zPt

/-- info: 'TDLean.Constructive.Cx.zPt'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zPt'

/-- info: 'TDLean.Constructive.Cx.zeta_line_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_line_small

/-- info: 'TDLean.Constructive.Cx.zeta_line_small'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_line_small'
