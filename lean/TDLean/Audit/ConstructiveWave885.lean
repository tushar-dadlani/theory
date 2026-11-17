/-
  TDLean.Audit.ConstructiveWave885 -- axiom guards for: Euler s constant enclosed: Re eulerGamma within 3·10⁻¹⁶ (eulerGamma_in); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEulerVal

/-! ### W885

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.le_add_nonneg'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_add_nonneg'

/-- info: 'TDLean.Constructive.Cx.qfin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfin

/-- info: 'TDLean.Constructive.Cx.gAU' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gAU

/-- info: 'TDLean.Constructive.Cx.gBU' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gBU

/-- info: 'TDLean.Constructive.Cx.r0U' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.r0U

/-- info: 'TDLean.Constructive.Cx.gAU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gAU_eq

/-- info: 'TDLean.Constructive.Cx.eulPhiU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulPhiU

/-- info: 'TDLean.Constructive.Cx.eulPhiU_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulPhiU_step

/-- info: 'TDLean.Constructive.Cx.gAL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gAL

/-- info: 'TDLean.Constructive.Cx.gBL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gBL

/-- info: 'TDLean.Constructive.Cx.r0L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.r0L

/-- info: 'TDLean.Constructive.Cx.gAL_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gAL_eq

/-- info: 'TDLean.Constructive.Cx.eulPhiL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulPhiL

/-- info: 'TDLean.Constructive.Cx.eulPhiL_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulPhiL_step

/-- info: 'TDLean.Constructive.Cx.gN_le_PhiU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gN_le_PhiU

/-- info: 'TDLean.Constructive.Cx.eulPhiL_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulPhiL_small

/-- info: 'TDLean.Constructive.Cx.uQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uQ

/-- info: 'TDLean.Constructive.Cx.eulwQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulwQ

/-- info: 'TDLean.Constructive.Cx.xU' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xU

/-- info: 'TDLean.Constructive.Cx.xL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xL

/-- info: 'TDLean.Constructive.Cx.EUv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EUv

/-- info: 'TDLean.Constructive.Cx.ELv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ELv

/-- info: 'TDLean.Constructive.Cx.xU_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xU_nn

/-- info: 'TDLean.Constructive.Cx.xU_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xU_bd

/-- info: 'TDLean.Constructive.Cx.xL_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xL_nn

/-- info: 'TDLean.Constructive.Cx.xL_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xL_bd

/-- info: 'TDLean.Constructive.Cx.expU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expU

/-- info: 'TDLean.Constructive.Cx.expL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expL

/-- info: 'TDLean.Constructive.Cx.numU_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.numU_q

/-- info: 'TDLean.Constructive.Cx.numL_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.numL_q

/-- info: 'TDLean.Constructive.Cx.eulPhiU0_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulPhiU0_eq

/-- info: 'TDLean.Constructive.Cx.eulPhiL0_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulPhiL0_eq

/-- info: 'TDLean.Constructive.Cx.eulPhiU_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulPhiU_num

/-- info: 'TDLean.Constructive.Cx.eulPhiL_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulPhiL_num

/-- info: 'TDLean.Constructive.Cx.eulerGamma_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulerGamma_le

/-- info: 'TDLean.Constructive.Cx.eulerGamma_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulerGamma_ge

/-- info: 'TDLean.Constructive.Cx.eulerGamma_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eulerGamma_in
